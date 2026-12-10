import MemoryProofs.TensorReservoir
namespace MemoryProofs.ChannelExhaustion
open Filter MemoryProofs.OperationalLimit MemoryProofs.CutoffLimit
open scoped Topology
noncomputable section

/-- A scalar numerator or relative partition function at the two cutoffs and
in the continuum, with the order of exhaustion recorded in its type. -/
structure Limit where
  box : ℕ → ℕ → ℂ
  mesh : ℕ → ℂ
  continuum : ℂ
  first : ∀ m, Tendsto (box m) atTop (𝓝 (mesh m))
  second : Tendsto mesh atTop (𝓝 continuum)

open MemoryProofs.TensorReservoir MemoryProofs.NumberCutoff MemoryProofs.GridBath MeasureTheory Finset in
def contour {J A : Type*} [Fintype J] [DecidableEq J] (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    (β : ℝ) (d : A → ℂ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
    (sites : (n : ℕ) → Ω n → Fin n → A) (spin : (n : ℕ) → Ω n → (Fin n → J) → ℂ)
    (pin : J × A) (p : ℕ) (x : ℝ) (h : iterated μ β d ν sites spin pin p x) : Limit where
  box := fun m k => (∏ j, (1-boltz β m j)⁻¹/partition (boltz β m j) k)^(Fintype.card J) •
    ∑' n, rawOrder μ β d ν sites spin pin p m k x n
  mesh := fun m => ∑' n, ContourLimit.order ν sites spin (mesh μ β d m) pin p x n
  continuum := ∑' n, ContourLimit.order ν sites spin (kernel μ β d) pin p x n
  first := h.1
  second := h.2

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

/-- An operational reservoir channel constructed from its scalar contour entries.
The cutoff correction may depend on the frequency grid and disappear only in the
occupation limit. Every finite-channel assumption refers to positive box size. -/
theorem protocol (N : I → I → O → O → Limit) (Z : Limit) (target : Channel I O)
    {δ E : ℝ} (pos : 0<δ) (he : 0≤E) (lower : ∀ m k, δ≤(Z.box m (k+1)).re)
    (cost : ℕ → ℕ → ℝ) (costLim : ∀ m, Tendsto (cost m) atTop (𝓝 E))
    (chan : ∀ m k,
      let T := fun i j a b => (N i j a b).box m (k+1)/Z.box m (k+1)
      CP T ∧ TP T ∧ diamond (T-target)≤cost m (k+1)) :
    let finite := fun m k i j a b => (N i j a b).box m k/Z.box m k
    let medium := fun m i j a b => (N i j a b).mesh m/Z.mesh m
    let S := fun i j a b => (N i j a b).continuum/Z.continuum
    δ≤Z.continuum.re ∧ CP S ∧ TP S ∧ diamond (S-target)≤E ∧
      (∀ m, Tendsto (fun k => diamond (finite m (k+1)-medium m)) atTop (𝓝 0)) ∧
      Tendsto (fun m => diamond (medium m-S)) atTop (𝓝 0) := by
  have shift : Tendsto (fun k : ℕ => k+1) atTop atTop := tendsto_add_atTop_nat 1
  have zu (m : ℕ) := (Z.first m).comp shift
  have zm m : δ≤(Z.mesh m).re := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (zu m))
    (Eventually.of_forall (lower m))
  have z : δ≤Z.continuum.re := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp Z.second)
    (Eventually.of_forall zm)
  have ne (x : ℂ) (h : δ≤x.re) : x≠0 := fun e => by rw [e,Complex.zero_re] at h; linarith
  have first m := channel_limit (fun k i j a b => (N i j a b).box m (k+1)) (fun i j a b => (N i j a b).mesh m) target
    (fun k => Z.box m (k+1)) (Z.mesh m) (ne _ (zm m)) (fun i j a b => ((N i j a b).first m).comp shift)
    (zu m) (fun k => cost m (k+1)) E he ((costLim m).comp shift)
    (fun k => ⟨(chan m k).1,(chan m k).2.1⟩) (fun k => (chan m k).2.2)
  have finish := channel_limit (fun m i j a b => (N i j a b).mesh m) (fun i j a b => (N i j a b).continuum)
    target Z.mesh Z.continuum (ne _ z) (fun i j a b => (N i j a b).second) Z.second (fun _ => E) E he
    tendsto_const_nhds (fun m => ⟨(first m).1,(first m).2.1⟩) (fun m => (first m).2.2.2)
  exact ⟨z,finish.1,finish.2.1,finish.2.2.2,fun m => (first m).2.2.1,finish.2.2.1⟩

end
end MemoryProofs.ChannelExhaustion

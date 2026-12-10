import MemoryProofs.JointContour

namespace MemoryProofs.JointChannel
open Matrix Filter Finset MeasureTheory MemoryProofs.OperationalLimit MemoryProofs.Thermal
open scoped Topology BigOperators Matrix.L2OpNorm
noncomputable section
variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

/-- The cutoff index counts extra occupation levels above the vacuum.
The numerator is permitted to be any independently identified channel contour. -/
theorem normalized (N : ℕ × ℕ → Channel I O) (A target : Channel I O) (Z : ℕ × ℕ → ℂ) (z : ℂ)
    (lim : ∀ i j a b, Tendsto (fun p => N p i j a b) atTop (𝓝 (A i j a b)))
    (part : Tendsto Z atTop (𝓝 z)) {δ E : ℝ} (pos : 0<δ) (lower : ∀ p, δ≤(Z p).re) (he : 0≤E)
    (cost : ℕ × ℕ → ℝ) (rates : Tendsto cost atTop (𝓝 E))
    (finite : ∀ p, let T := fun i j a b => N p i j a b/Z p
      CP T ∧ TP T ∧ diamond (T-target)≤cost p) :
    let S := fun i j a b => A i j a b/z
    δ≤z.re ∧ CP S ∧ TP S ∧ diamond (S-target)≤E ∧
      Tendsto (fun p => diamond ((fun i j a b => N p i j a b/Z p)-S)) atTop (𝓝 0) := by
  have hz := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp part) (Eventually.of_forall lower)
  have ne : z≠0 := fun e => by rw [e,Complex.zero_re] at hz; linarith
  have run (u : ℕ → ℕ × ℕ) (h : Tendsto u atTop atTop) := CutoffLimit.channel_limit (N ∘ u) A target (Z ∘ u) z ne
    (fun i j a b => (lim i j a b).comp h) (part.comp h) (cost ∘ u) E he (rates.comp h)
    (fun i => ⟨(finite (u i)).1,(finite (u i)).2.1⟩) (fun i => (finite (u i)).2.2)
  have diag : Tendsto (fun i : ℕ => (i,i)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id
  have c := run _ diag
  refine ⟨hz,c.1,c.2.1,c.2.2.2,?_⟩
  exact tendsto_iff_seq_tendsto.mpr fun u h => (run u h).2.2.1

/-- With the physical Gibbs denominator the positivity and partition
convergence follow from the spin spectral floor and thermal mass. -/
theorem gibbs {S J : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype J] [DecidableEq J]
    (K : Mat S) (hk : K.IsHermitian) (B : J → Mat S) (hb : ∀ j, (B j)ᴴ=B j)
    (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] {β v δ g : ℝ} (hp : 0<β) (hv : 0≤v)
    (mass : ∀ j, (μ j).real Set.univ≤v) (support : ∀ j, ∀ᵐ ω ∂μ j, 0<ω)
    (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (field : ∀ j, ‖B j‖≤g) (j₀ : J)
    (N : ℕ × ℕ → Channel I O) (A target : Channel I O)
    (lim : ∀ i j a b, Tendsto (fun p => N p i j a b) atTop (𝓝 (A i j a b)))
    (cost : ℕ × ℕ → ℝ) {E : ℝ} (he : 0≤E) (rates : Tendsto cost atTop (𝓝 E))
    (finite : ∀ p : ℕ × ℕ, let T := fun i j a b => N p i j a b/GibbsExhaustion.relative K B μ β p.1 (p.2+1)
      CP T ∧ TP T ∧ diamond (T-target)≤cost p) :
    let z := GibbsExhaustion.series K B (GibbsQuadrature.continuum μ β) β
    let T := fun i j a b => A i j a b/z
    (∑ i, Real.exp (-β*hk.eigenvalues i))≤z.re ∧ CP T ∧ TP T ∧ diamond (T-target)≤E ∧
      Tendsto (fun p : ℕ × ℕ => diamond ((fun i j a b => N p i j a b/GibbsExhaustion.relative K B μ β p.1 (p.2+1))-T)) atTop (𝓝 0) := by
  have h := JointGibbs.partition K hk B μ hp hv mass support floor hg field j₀
  exact normalized N A target (fun p => GibbsExhaustion.relative K B μ β p.1 (p.2+1)) _ lim h.2
    (sum_pos (fun i _ => Real.exp_pos (-β*hk.eigenvalues i)) univ_nonempty)
    (fun p => GibbsExhaustion.finite_lower K B μ hk hb β p.1 p.2) he cost rates finite

end
end MemoryProofs.JointChannel

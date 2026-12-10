import MemoryProofs.JointGibbs

namespace MemoryProofs.JointContour
open Finset Filter MeasureTheory MemoryProofs.ContourLimit MemoryProofs.TensorReservoir
open MemoryProofs.PinnedWick MemoryProofs.WickLists MemoryProofs.SpectralQuadrature MemoryProofs.ReservoirSeries
open MemoryProofs.Modes MemoryProofs.ThermalSpectrum
open scoped BigOperators Topology
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J] (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (ν : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
variable (sites : (n : ℕ) → Ω n → Fin n → ℂ) (spin : (n : ℕ) → Ω n → (Fin n → J) → ℂ)

def sample (β : ℝ) (pin : J × ℂ) (p m k n : ℕ) (t : Ω n) :=
  ∑ w, spin n t w * normalizedTensor μ β id m k (slots sites pin p n t w)
def grade (β : ℝ) (pin : J × ℂ) (p m k : ℕ) (x : ℝ) (n : ℕ) :=
  ((x^n/(n.factorial:ℝ):ℝ):ℂ) * ∫ t, sample μ sites spin β pin p m k n t ∂ν n

/-- The sum is taken over normalized finite matrix traces at each box.
Complex times can coincide. Only the ordered pairs of an actual word enter. -/
theorem ordered {β v K x : ℝ} (hb : 0<β) (hv : 0≤v) (hK : 0≤K) (hx : 0≤x)
    (pos : ∀ j, ∀ᵐ ω ∂μ j, 0<ω) (hs : ∀ n t w, ‖spin n t w‖≤K) (pin : J × ℂ) (p : ℕ)
    (cap : ∀ m n t w j (i l : Fin (letters (slots sites pin p n t w) j).length), i<l →
      let u := times id (slots sites pin p n t w) j
      (quadrature (μ j) β (((u i).re:ℂ)-((u l).re:ℂ)) m).re≤v)
    (ok : ∀ n t w j (i l : Fin (letters (slots sites pin p n t w) j).length), i<l →
      let u := times id (slots sites pin p n t w) j
      JointWords.Admissible (μ j) β (u i-u l).re)
    (meas : ∀ m k n, AEStronglyMeasurable (sample μ sites spin β pin p m (k+1) n) (ν n)) :
    (∀ m k, Summable (fun n => ‖grade μ ν sites spin β pin p m (k+1) x n‖) ∧
      ‖∑' n, grade μ ν sites spin β pin p m (k+1) x n‖≤K*(shifted v (x*v) p*Real.exp ((Fintype.card J*v)*x^2/2))) ∧
    Tendsto (fun d : ℕ × ℕ => ∑' n, grade μ ν sites spin β pin p d.1 (d.2+1) x n) atTop
      (𝓝 (∑' n, order ν sites spin (kernel μ β id) pin p x n)) := by
  have bound m k n t : ‖sample μ sites spin β pin p m (k+1) n t‖≤K*mixed v v (Fintype.card J*v) p n := by
    unfold sample; apply (norm_sum_le _ _).trans
    rw [← PinnedWick.label_sum J pin.1 v,mul_sum]
    apply sum_le_sum; intro w _
    rw [norm_mul]
    exact mul_le_mul (hs ..) (JointBank.normalized_bound μ hb hv m (Nat.succ_pos k) pin p n _ (cap m n t w)) (norm_nonneg _) hK
  have g := (pinned_sum v v (Fintype.card J*v) x p).mul_left K
  have graded m k n : ‖grade μ ν sites spin β pin p m (k+1) x n‖≤K*(x^n/(n.factorial:ℝ)*mixed v v (Fintype.card J*v) p n) := by
    have b := norm_integral_le_of_norm_le_const (μ := ν n) (ae_of_all _ (bound m k n))
    simp only [measureReal_univ_eq_one,mul_one] at b
    rw [grade,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left b (by positivity)
  constructor
  · intro m k
    have s := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (graded m k) g.summable
    exact ⟨s,(norm_tsum_le_tsum_norm s).trans ((s.tsum_le_tsum (graded m k) g.summable).trans_eq g.tsum_eq)⟩
  · apply JointGibbs.net (fun m k => ∑' n, grade μ ν sites spin β pin p m (k+1) x n)
    intro m k hm hk
    apply tendsto_tsum_of_dominated_convergence g.summable
    · intro n; apply tendsto_const_nhds.mul
      apply tendsto_integral_of_dominated_convergence _ (fun i => meas (m i) (k i) n) (integrable_const _)
        (fun i => ae_of_all _ (bound (m i) (k i) n))
      apply ae_of_all; intro t
      unfold sample integrand; apply tendsto_finset_sum; intro w _
      apply tendsto_const_nhds.mul
      have h := JointBank.physical μ hb pos (slots sites pin p n t w) (ok n t w) m (fun i => k i+1) hm ((tendsto_add_atTop_nat 1).comp hk)
      rwa [slots,listWord,eval_pinned] at h
    · exact Eventually.of_forall (fun i n => graded (m i) (k i) n)

/-- On a forward KMS contour, including a real-time contour, the thermal
mass suffices even for the endpoint pairs and any finite number of pins. -/
theorem forward {β v K x : ℝ} (hb : 0<β) (hv : 0≤v) (hK : 0≤K) (hx : 0≤x)
    (pos : ∀ j, ∀ᵐ ω ∂μ j, 0<ω) (mass : ∀ j, (μ j).real Set.univ≤v)
    (hs : ∀ n t w, ‖spin n t w‖≤K) (pin : J × ℂ) (p : ℕ)
    (strip : ∀ n t w j (i l : Fin (letters (slots sites pin p n t w) j).length), i<l →
      let u := times id (slots sites pin p n t w) j
      0≤(u i-u l).re ∧ (u i-u l).re≤β)
    (meas : ∀ m k n, AEStronglyMeasurable (sample μ sites spin β pin p m (k+1) n) (ν n)) :
    Tendsto (fun d : ℕ × ℕ => ∑' n, grade μ ν sites spin β pin p d.1 (d.2+1) x n) atTop
      (𝓝 (∑' n, order ν sites spin (kernel μ β id) pin p x n)) := by
  apply (ordered μ ν sites spin hb hv hK hx pos hs pin p _ _ meas).2
  · intro m n t w j i l h
    have s := strip n t w j i l h
    exact (Complex.re_le_norm _).trans ((mesh_forward_bound (μ j) β _ (by simpa using s.1) (by simpa using s.2) m).trans (mass j))
  · intro n t w j i l h; exact Or.inl (strip n t w j i l h)

/-- Reverse pairs of width D use the exponential moment of each actual
spectral measure. The imaginary parts of the complex times are unrestricted. -/
theorem reverse {β D v K x : ℝ} (hb : 0<β) (hd : 0≤D) (hv : 0≤v) (hK : 0≤K) (hx : 0≤x)
    (pos : ∀ j, ∀ᵐ ω ∂μ j, 0<ω) (int : ∀ j, Integrable (fun ω => Real.exp (D*ω)) (μ j))
    (mass : ∀ j, (∫ ω, Real.exp (D*ω) ∂μ j)≤v)
    (hs : ∀ n t w, ‖spin n t w‖≤K) (pin : J × ℂ) (p : ℕ)
    (strip : ∀ n t w j (i l : Fin (letters (slots sites pin p n t w) j).length), i<l →
      let u := times id (slots sites pin p n t w) j
      (-D)≤(u i-u l).re ∧ (u i-u l).re≤D)
    (meas : ∀ m k n, AEStronglyMeasurable (sample μ sites spin β pin p m (k+1) n) (ν n)) :
    Tendsto (fun d : ℕ × ℕ => ∑' n, grade μ ν sites spin β pin p d.1 (d.2+1) x n) atTop
      (𝓝 (∑' n, order ν sites spin (kernel μ β id) pin p x n)) := by
  apply (ordered μ ν sites spin hb hv hK hx pos hs pin p _ _ meas).2
  · intro m n t w j i l h
    have s := strip n t w j i l h
    exact (Complex.re_le_norm _).trans ((mesh_reverse_bound (μ j) β D _ hd (by simpa using s.1)
      (by simpa using s.2) (pos j) (int j) m).trans (mass j))
  · intro n t w j i l h
    have s := strip n t w j i l h
    exact Or.inr ⟨D,hd,s.1,s.2,int j⟩

end
end MemoryProofs.JointContour

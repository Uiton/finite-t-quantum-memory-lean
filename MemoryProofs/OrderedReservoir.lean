import MemoryProofs.ReservoirSeries
namespace MemoryProofs.OrderedReservoir
open MeasureTheory Filter Finset MemoryProofs.NumberCore MemoryProofs.NumberCutoff MemoryProofs.Modes
open MemoryProofs.ThermalSpectrum MemoryProofs.SpectralQuadrature MemoryProofs.GridBath
open MemoryProofs.ReservoirSeries MemoryProofs.PinnedWick
open scoped Topology BigOperators
noncomputable section

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable (ν : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
variable (spin : (n : ℕ) → Ω n → ℂ)

def term (x : ℝ) (bath : (n : ℕ) → Ω n → ℂ) (n : ℕ) :=
  ((x^n/(n.factorial:ℝ):ℝ):ℂ) * ∫ t, spin n t*bath n t ∂ν n

omit [∀ n, IsProbabilityMeasure (ν n)] in
theorem term_scale (x c : ℝ) (bath : (n : ℕ) → Ω n → ℂ) (n : ℕ) :
    term ν spin x (fun k t => c • bath k t) n=c • term ν spin x bath n := by
  simp only [term,Complex.real_smul]
  simp_rw [mul_left_comm (spin n _) (c:ℂ),integral_const_mul]
  ring

/-- Pass through integrations and through every perturbative order, including
p additional fields. The integrands at finite cutoff can be non-Gaussian. -/
theorem series_limit {p : ℕ} {K v x : ℝ} (hp : 0≤x) (hk : 0≤K) (hs : ∀ n t, ‖spin n t‖≤K)
    (a : ℕ → (n : ℕ) → Ω n → ℂ) (b : (n : ℕ) → Ω n → ℂ)
    (lim : ∀ n t, Tendsto (fun k => a k n t) atTop (𝓝 (b n t)))
    (bound : ∀ k n t, ‖a k n t‖≤Wick.moment v (p+n))
    (meas : ∀ k n, AEStronglyMeasurable (fun t => spin n t*a k n t) (ν n)) :
    Tendsto (fun k => ∑' n, term ν spin x (a k) n) atTop (𝓝 (∑' n, term ν spin x b n)) := by
  have sum := (pinned_sum v v v x p).mul_left K
  simp_rw [mixed_one] at sum
  have B k n t : ‖spin n t*a k n t‖≤K*Wick.moment v (p+n) := by
    rw [norm_mul]; exact mul_le_mul (hs ..) (bound ..) (norm_nonneg _) hk
  apply tendsto_tsum_of_dominated_convergence sum.summable
  · intro n; apply tendsto_const_nhds.mul
    apply tendsto_integral_of_dominated_convergence (fun _ => K*Wick.moment v (p+n))
      (fun k => meas k n) (integrable_const _) (fun k => ae_of_all _ (B k n))
      (ae_of_all _ fun t => (lim n t).const_mul _)
  · apply Eventually.of_forall; intro k n
    have bnd := norm_integral_le_of_norm_le_const (μ := ν n) (ae_of_all _ (B k n))
    simp only [measureReal_univ_eq_one,mul_one] at bnd
    unfold term; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left bnd (by positivity)

variable (μ : Measure ℝ) [IsFiniteMeasure μ] (β : ℝ) {p : ℕ}
variable (w : (n : ℕ) → Ω n → Fin (p+n) → ℂ)
def rawBath (m k n : ℕ) (t : Ω n) := sumRaw (boltz β m) (source μ β m) k (p+n) (w n t)
def meshBath (m n : ℕ) (t : Ω n) := Wick.word (fun a b => quadrature μ β (a-b) m) (p+n) (w n t)
def bath (n : ℕ) (t : Ω n) := Wick.word (fun a b => covariance μ β (a-b)) (p+n) (w n t)
def fullCutoff (x : ℝ) (m k : ℕ) := ∑' n, term ν spin x
  (fun n t => traceWord μ β m k (p+n) (w n t)) n

/-- End-to-end iterated limit of the complete contour of a physical oscillator
grid. Truncated number operators need not obey Wick's rule. The majorant uses
the absolute-coefficient grid, which removes only real-time phases. -/
theorem all_orders (hβ : 0<β) {K v x : ℝ} (hv : 0≤v) (hx : 0≤x) (hk : 0≤K) (hs : ∀ n t, ‖spin n t‖≤K)
    (pairBound : ∀ m n t (i j : Fin (p+n)), i<j →
      (quadrature μ β (((w n t i).re:ℂ)-((w n t j).re:ℂ)) m).re≤v)
    (pairLimit : ∀ n t (i j : Fin (p+n)), i<j →
      Tendsto (quadrature μ β (w n t i-w n t j)) atTop (𝓝 (covariance μ β (w n t i-w n t j))))
    (rawMeas : ∀ m k n, AEStronglyMeasurable (fun t => spin n t*rawBath μ β w m k n t) (ν n))
    (meshMeas : ∀ m n, AEStronglyMeasurable (fun t => spin n t*meshBath μ β w m n t) (ν n)) :
    (∀ m, Tendsto (fullCutoff ν spin μ β w x m) atTop (𝓝 (∑' n, term ν spin x (meshBath μ β w m) n))) ∧
    Tendsto (fun m => ∑' n, term ν spin x (meshBath μ β w m) n) atTop (𝓝 (∑' n, term ν spin x (bath μ β w) n)) := by
  have rpos m (j : ModesAt m) : 0<boltz β m j := Real.exp_pos _
  have rlt m (j : ModesAt m) : boltz β m j<1 := Real.exp_lt_one_iff.mpr (by have f := freq_pos m j; nlinarith)
  have rawLim m n t : Tendsto (fun k => rawBath μ β w m k n t) atTop (𝓝 (meshBath μ β w m n t)) :=
    raw_grid_limit μ β hβ m (p+n) (w n t)
  have bb m k n t : ‖rawBath μ β w m k n t‖≤Wick.moment v (p+n) := by
    apply (sum_raw_bound (boltz β m) (rpos m) (rlt m) (source μ β m) k _ _).trans
    apply word_bound _ (fun _ _ => sum_nonneg (fun j _ => abs_pair_nonneg (rpos m j).le (rlt m j).le ..)) hv
    intro i j ord; rw [abs_grid μ β hβ]; exact pairBound m n t i j ord
  constructor
  · intro m
    have h := series_limit ν spin hx hk hs _ _ (rawLim m) (bb m) (rawMeas m)
    have z := CutoffLimit.partition_ratio (boltz β m) (rpos m) (rlt m) 1
    simp only [pow_one] at z
    have bound := z.smul h
    rw [one_smul] at bound
    apply bound.congr'; apply Eventually.of_forall; intro k
    dsimp only; rw [fullCutoff,← tsum_const_smul'']
    apply tsum_congr; intro n
    rw [← term_scale]; apply congrArg (fun a => term ν spin x a n)
    funext l t; exact raw_grid_relation μ β hβ m k (p+l) (w l t)
  · apply series_limit ν spin (p := p) (v := v) hx hk hs _ _ _ _ meshMeas
    · intro n t; exact Wick.ordered_tendsto _ _ (p+n) (w n t) (pairLimit n t)
    · intro m n t; exact le_of_tendsto (rawLim m n t).norm (Eventually.of_forall fun k => bb m k n t)

omit [∀ n, MeasurableSpace (Ω n)] in
theorem forward_pairs (support : ∀ᵐ ω ∂μ, 0<ω) (n : ℕ) (t : Ω n) {i j : Fin (p+n)}
    (strip : 0≤(w n t i-w n t j).re ∧ (w n t i-w n t j).re≤β) :
    (∀ m, (quadrature μ β (((w n t i).re:ℂ)-((w n t j).re:ℂ)) m).re≤μ.real Set.univ) ∧
    Tendsto (quadrature μ β (w n t i-w n t j)) atTop (𝓝 (covariance μ β (w n t i-w n t j))) := by
  refine ⟨fun m => (Complex.re_le_norm _).trans (mesh_forward_bound μ β _ ?_ ?_ m),
    quadrature_forward μ β _ strip.1 strip.2 support⟩
  · simpa using strip.1
  · simpa using strip.2

omit [∀ n, MeasurableSpace (Ω n)] [IsFiniteMeasure μ] in
theorem reverse_pairs (support : ∀ᵐ ω ∂μ, 0<ω) (D : ℝ) (hd : 0≤D)
    (int : Integrable (fun ω => Real.exp (D*ω)) μ) (n : ℕ) (t : Ω n) {i j : Fin (p+n)}
    (strip : -D≤(w n t i-w n t j).re ∧ (w n t i-w n t j).re≤D) :
    (∀ m, (quadrature μ β (((w n t i).re:ℂ)-((w n t j).re:ℂ)) m).re≤∫ ω, Real.exp (D*ω) ∂μ) ∧
    Tendsto (quadrature μ β (w n t i-w n t j)) atTop (𝓝 (covariance μ β (w n t i-w n t j))) := by
  refine ⟨fun m => (Complex.re_le_norm _).trans (mesh_reverse_bound μ β D _ hd ?_ ?_ support int m),
    quadrature_reverse μ β D _ hd strip.1 strip.2 support int⟩
  · simpa using strip.1
  · simpa using strip.2

end
end MemoryProofs.OrderedReservoir

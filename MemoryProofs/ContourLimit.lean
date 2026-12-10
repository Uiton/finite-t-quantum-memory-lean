import MemoryProofs.PinnedWick
import MemoryProofs.SpectralQuadrature

namespace MemoryProofs.ContourLimit
open MemoryProofs.Wick MemoryProofs.PinnedWick MeasureTheory Filter Finset
open scoped Topology BigOperators
noncomputable section
variable {J A : Type*} [Fintype J] [DecidableEq J]

/-- A separate covariance kernel for each independent reservoir. -/
def independent (C : J → A → A → ℂ) (a b : J × A) :=
  if a.1=b.1 then C a.1 a.2 b.2 else 0

def integrand (C : J → A → A → ℂ) (pin : J × A) (p n : ℕ) (sites : Fin n → A)
    (spin : (Fin n → J) → ℂ) := ∑ w, spin w *
      pinned (independent C) pin p n (fun i => (w i,sites i))

theorem word_bound (C : J → A → A → ℂ) (v K : ℝ) (hK : 0≤K)
    (bath : ∀ j a b, ‖C j a b‖ ≤ v) (pin : J × A) (p n : ℕ) (sites : Fin n → A)
    (spin : (Fin n → J) → ℂ) (hs : ∀ w, ‖spin w‖ ≤ K) :
    ‖integrand C pin p n sites spin‖ ≤ K*mixed v v (Fintype.card J*v) p n := by
  have pair (a b : J × A) : ‖independent C a b‖ ≤ equalLabel v a.1 b.1 := by
    by_cases h : a.1=b.1
    · simpa [independent,equalLabel,h] using bath b.1 a.2 b.2
    · simp [independent,equalLabel,h]
  unfold integrand
  apply (norm_sum_le _ _).trans
  rw [← PinnedWick.label_sum J pin.1 v,mul_sum]
  apply sum_le_sum; intro w _
  rw [norm_mul]
  exact mul_le_mul (hs w) (PinnedWick.majorize (independent C) Prod.fst v pair pin p n _) (norm_nonneg _) hK

theorem integrand_tendsto (C : ℕ → J → A → A → ℂ) (D : J → A → A → ℂ)
    (lim : ∀ j a b, Tendsto (fun k => C k j a b) atTop (𝓝 (D j a b)))
    (pin : J × A) (p n : ℕ) (sites : Fin n → A) (spin : (Fin n → J) → ℂ) :
    Tendsto (fun k => integrand (C k) pin p n sites spin) atTop (𝓝 (integrand D pin p n sites spin)) := by
  have pair (a b : J × A) : Tendsto (fun k => independent (C k) a b) atTop (𝓝 (independent D a b)) := by
    by_cases h : a.1=b.1 <;> simp [independent,h,lim]
  exact tendsto_finset_sum _ (fun _ _ => tendsto_const_nhds.mul (pinned_tendsto _ _ pair pin p n _))

/- νₙ is the probability law for the ordered insertion positions. Lⁿ/n! is
the integration volume, with all coupling and length factors included in x. -/
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable (ν : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
variable (sites : (n : ℕ) → Ω n → Fin n → A)
variable (spin : (n : ℕ) → Ω n → (Fin n → J) → ℂ)

def order (C : J → A → A → ℂ) (pin : J × A) (p : ℕ) (x : ℝ) (n : ℕ) : ℂ :=
  ((x^n/(Nat.factorial n:ℝ):ℝ):ℂ) * ∫ t, integrand C pin p n (sites n t) (spin n t) ∂ν n

theorem order_bound (C : J → A → A → ℂ) {v K x : ℝ} (hx : 0≤x) (hK : 0≤K)
    (bath : ∀ j a b, ‖C j a b‖ ≤ v) (hs : ∀ n t w, ‖spin n t w‖ ≤ K)
    (pin : J × A) (p n : ℕ) : ‖order ν sites spin C pin p x n‖ ≤
      K*(x^n/(Nat.factorial n:ℝ)*mixed v v (Fintype.card J*v) p n) := by
  have eb := norm_integral_le_of_norm_le_const (μ := ν n) (ae_of_all _ (fun t =>
    word_bound C v K hK bath pin p n (sites n t) (spin n t) (hs n t)))
  simp only [measureReal_univ_eq_one,mul_one] at eb
  unfold order
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left eb (show 0≤x^n/(Nat.factorial n:ℝ) by positivity)

/-- Absolute majorant for the entire contour, including coincident pinned fields. -/
theorem contour_bound (C : J → A → A → ℂ) {v K x : ℝ} (hx : 0≤x) (hK : 0≤K)
    (bath : ∀ j a b, ‖C j a b‖ ≤ v) (hs : ∀ n t w, ‖spin n t w‖ ≤ K)
    (pin : J × A) (p : ℕ) :
    Summable (fun n => ‖order ν sites spin C pin p x n‖) ∧
    ‖∑' n, order ν sites spin C pin p x n‖ ≤ K*(shifted v (x*v) p * Real.exp ((Fintype.card J*v)*x^2/2)) := by
  have hs' := (pinned_sum v v (Fintype.card J*v) x p).mul_left K
  have hb := order_bound ν sites spin C hx hK bath hs pin p
  have sum := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hs'.summable
  exact ⟨sum,(norm_tsum_le_tsum_norm sum).trans (hs'.tsum_eq ▸ sum.tsum_le_tsum hb hs'.summable)⟩

/-- Pointwise covariance convergence and one uniform covariance majorant imply
convergence of the complete pinned contour. This is a fixed-volume, fixed-time limit. -/
theorem contour_tendsto (C : ℕ → J → A → A → ℂ) (D : J → A → A → ℂ)
    (lim : ∀ j a b, Tendsto (fun k => C k j a b) atTop (𝓝 (D j a b)))
    {v K x : ℝ} (hx : 0≤x) (hK : 0≤K) (bath : ∀ k j a b, ‖C k j a b‖≤v)
    (hs : ∀ n t w, ‖spin n t w‖ ≤ K) (pin : J × A) (p : ℕ)
    (meas : ∀ k n, AEStronglyMeasurable (fun t => integrand (C k) pin p n (sites n t) (spin n t)) (ν n)) :
    Tendsto (fun k => ∑' n, order ν sites spin (C k) pin p x n) atTop
      (𝓝 (∑' n, order ν sites spin D pin p x n)) := by
  apply tendsto_tsum_of_dominated_convergence ((pinned_sum v v (Fintype.card J*v) x p).mul_left K).summable
  · intro n; apply tendsto_const_nhds.mul
    apply tendsto_integral_of_dominated_convergence (fun _ => K*mixed v v (Fintype.card J*v) p n)
      (fun k => meas k n) (integrable_const _)
    · intro k; exact ae_of_all _ (fun t => word_bound _ v K hK (bath k) pin p n _ _ (hs n t))
    · exact ae_of_all _ (fun t => integrand_tendsto C D lim pin p n (sites n t) (spin n t))
  · exact Eventually.of_forall (fun k n => order_bound ν sites spin _ hx hK (bath k) hs pin p n)

open MemoryProofs.ThermalSpectrum MemoryProofs.SpectralQuadrature
/-- Positive-frequency thermal quadratures instantiated on a reverse contour.
The mass-weighted exponential moment is the only ultraviolet input. -/
theorem reverse_continuum (spectral : J → Measure ℝ) (β D : ℝ) (hd : 0≤D)
    (dz : A → A → ℂ) (width : ∀ a b, -D≤(dz a b).re ∧ (dz a b).re≤D)
    (support : ∀ j, ∀ᵐ w ∂spectral j, 0<w)
    (integ : ∀ j, Integrable (fun w => Real.exp (D*w)) (spectral j)) {v K x : ℝ}
    (mass : ∀ j, (∫ w, Real.exp (D*w) ∂spectral j)≤v)
    (hx : 0≤x) (hK : 0≤K) (hs : ∀ n t w, ‖spin n t w‖ ≤ K) (pin : J × A) (p : ℕ)
    (meas : ∀ k n, AEStronglyMeasurable (fun t => integrand
       (fun j a b => quadrature (spectral j) β (dz a b) k) pin p n (sites n t) (spin n t)) (ν n)) :
    Tendsto (fun k => ∑' n, order ν sites spin (fun j a b => quadrature (spectral j) β (dz a b) k) pin p x n)
      atTop (𝓝 (∑' n, order ν sites spin (fun j a b => covariance (spectral j) β (dz a b)) pin p x n)) := by
  apply contour_tendsto ν sites spin (v := v) _ _ (fun j a b => quadrature_reverse _ _ _ _ hd
    (width a b).1 (width a b).2 (support j) (integ j)) hx hK _ hs pin p meas
  exact fun k j a b => (mesh_reverse_bound _ _ _ _ hd (width a b).1 (width a b).2 (support j) (integ j) k).trans (mass j)

theorem forward_continuum (spectral : J → Measure ℝ) [∀ j, IsFiniteMeasure (spectral j)]
    (β : ℝ) (dz : A → A → ℂ) (strip : ∀ a b, 0≤(dz a b).re ∧ (dz a b).re≤β)
    (support : ∀ j, ∀ᵐ w ∂spectral j, 0<w) {v K x : ℝ} (mass : ∀ j, (spectral j).real Set.univ≤v)
    (hx : 0≤x) (hK : 0≤K) (hs : ∀ n t w, ‖spin n t w‖ ≤ K) (pin : J × A) (p : ℕ)
    (meas : ∀ k n, AEStronglyMeasurable (fun t => integrand
       (fun j a b => quadrature (spectral j) β (dz a b) k) pin p n (sites n t) (spin n t)) (ν n)) :
    Tendsto (fun k => ∑' n, order ν sites spin (fun j a b => quadrature (spectral j) β (dz a b) k) pin p x n)
      atTop (𝓝 (∑' n, order ν sites spin (fun j a b => covariance (spectral j) β (dz a b)) pin p x n)) := by
  apply contour_tendsto ν sites spin (v := v) _ _ (fun j a b => quadrature_forward _ _ _ (strip a b).1 (strip a b).2
    (support j)) hx hK _ hs pin p meas
  exact fun k j a b => (mesh_forward_bound _ _ _ (strip a b).1 (strip a b).2 k).trans (mass j)

end
end MemoryProofs.ContourLimit

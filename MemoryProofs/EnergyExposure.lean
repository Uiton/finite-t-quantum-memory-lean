import MemoryProofs.MovingExposure
import MemoryProofs.SmoothCSS

namespace MemoryProofs.EnergyExposure
open Matrix Set MeasureTheory Thermal CompressionReturn CSSComponentCompression CSSComponentLeakage
open FrozenNorm SmoothBoundary
open scoped Classical Matrix.L2OpNorm Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {J R : Type*} [Fintype J] [Fintype R]

def tilt (energy : J → ℝ) (θ : ℝ) : Mat J :=
  Matrix.diagonal (fun i => (Real.exp (θ*energy i):ℂ))

/-- The diagonal exponential moment bounds the actual boundary
amplitude in rectangular operator norm, with no dimension factor. -/
theorem tilted_amplitude (q : J → Prop) (energy : J → ℝ) {θ E : ℝ} (hθ : 0≤θ)
    (shell : ∀ i,q i → E≤energy i) (Y : Matrix J R ℂ) :
    ‖selector q*Y‖≤Real.exp (-(θ*E))*‖tilt energy θ*Y‖ := by
  let D : Mat J := Matrix.diagonal (fun i => if q i then (Real.exp (-(θ*energy i)):ℂ) else 0)
  have factor : D*tilt energy θ=selector q := by
    unfold D tilt selector
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi : q i
    · simp only [hi,if_true,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,
        Complex.ofReal_one]
    · simp [hi]
  have normD : ‖D‖≤Real.exp (-(θ*E)) := by
    unfold D
    apply Diagonal.diag_norm_le _ (Real.exp_nonneg _)
    intro i
    by_cases hi : q i
    · simp only [hi,if_true,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (shell i hi) hθ))
    · simp [hi,Real.exp_nonneg]
  rw [← factor,Matrix.mul_assoc]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right normD (norm_nonneg _))

theorem tilted_occupation {a b : ℝ} (hab : a≤b) (q : J → Prop) (energy : J → ℝ)
    {θ E : ℝ} (hθ : 0≤θ) (shell : ∀ i,q i → E≤energy i)
    (Y : ℝ → Matrix J R ℂ) (w : ℝ → ℝ) (cY : ContinuousOn Y (Icc a b))
    (cw : ContinuousOn w (Icc a b)) (pos : ∀ t∈Icc a b,0<w t) :
    (∫ t in a..b,(‖selector q*Y t‖/w t)^2)≤
      (Real.exp (-(θ*E)))^2*(∫ t in a..b,(‖tilt energy θ*Y t‖/w t)^2) := by
  let c := Real.exp (-(θ*E))
  let p t := ‖selector q*Y t‖/w t
  let m t := ‖tilt energy θ*Y t‖/w t
  have cp : ContinuousOn p (Icc a b) :=
    (mul_continuousOn continuousOn_const cY).norm.div cw (fun t ht => (pos t ht).ne')
  have cm : ContinuousOn m (Icc a b) :=
    (mul_continuousOn continuousOn_const cY).norm.div cw (fun t ht => (pos t ht).ne')
  have int {f : ℝ → ℝ} (cf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
    (show ContinuousOn f (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable
  calc
    _ ≤ ∫ t in a..b,c^2*(m t)^2 := by
      apply intervalIntegral.integral_mono_on hab (int (cp.pow 2))
        (int (continuousOn_const.mul (cm.pow 2)))
      intro t ht
      have bound := div_le_div_of_nonneg_right (tilted_amplitude q energy hθ shell (Y t)) (pos t ht).le
      have nonneg : 0≤p t := div_nonneg (norm_nonneg _) (pos t ht).le
      have e : p t≤c*m t := by
        change ‖selector q*Y t‖/w t≤c*(‖tilt energy θ*Y t‖/w t)
        simpa only [mul_div_assoc] using bound
      simpa only [mul_pow] using pow_le_pow_left₀ nonneg e 2
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- The energy moment is tested on the same full trajectory and at
one fixed boundary. It controls all read times in the interval. -/
theorem moment_window [DecidableEq J] {a b : ℝ} (hab : a≤b) (A : ℝ → Mat J)
    (P : Mat J) (q : J → Prop) (energy : J → ℝ) (Y : ℝ → Matrix J R ℂ)
    (w : ℝ → ℝ) (C M : ℝ) {θ E : ℝ} (hθ : 0≤θ) (shell : ∀ i,q i → E≤energy i)
    (hP : Pᴴ=P) (pp : P*P=P)
    (cA : ContinuousOn A (Icc a b)) (cY : ContinuousOn Y (Icc a b))
    (cw : ContinuousOn w (Icc a b)) (pos : ∀ t∈Icc a b,0<w t)
    (herm : ∀ t∈Ico a b,(A t)ᴴ=A t)
    (factor : ∀ t∈Ico a b,P*A t*(1-P)=P*A t*selector q) (flow : RightTrajectory A Y a b)
    (hC : (∫ t in a..b,(‖P*A t*selector q‖*w t)^2)≤C)
    (hM : (∫ t in a..b,(‖tilt energy θ*Y t‖/w t)^2)≤M) :
    ∀ t∈Icc a b,‖P*Y t‖≤‖P*Y a‖+Real.sqrt (C*((Real.exp (-(θ*E)))^2*M)) ∧
      (P*Y a=0 → ‖P*Y t‖^2≤C*((Real.exp (-(θ*E)))^2*M)) := by
  let B := selector q
  let O := (Real.exp (-(θ*E)))^2*M
  have hc : ContinuousOn (fun t => (‖P*A t*B‖*w t)^2) (Icc a b) :=
    ((((continuousOn_const.mul cA).mul continuousOn_const).norm).mul cw).pow 2
  have ho : ContinuousOn (fun t => (‖B*Y t‖/w t)^2) (Icc a b) :=
    ((mul_continuousOn continuousOn_const cY).norm.div cw (fun t ht => (pos t ht).ne')).pow 2
  have int {f : ℝ → ℝ} (cf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
    (show ContinuousOn f (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable
  have hO := (tilted_occupation hab q energy hθ shell Y w cY cw pos).trans
    (mul_le_mul_of_nonneg_left hM (sq_nonneg _))
  refine MovingExposure.fixed_window A P B Y w C O (Ioc a b) hP pp (selector_square q)
    (Subset.refl _) cA cY cw (fun t ht => (pos t ht).ne') herm factor flow (int hc).1 (int ho).1 ?_ ?_
  · rwa [← intervalIntegral.integral_of_le hab]
  · rwa [← intervalIntegral.integral_of_le hab]

end
end MemoryProofs.EnergyExposure

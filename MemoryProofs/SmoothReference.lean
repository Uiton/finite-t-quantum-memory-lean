import MemoryProofs.SmoothBoundary
import MemoryProofs.CompressionReference

namespace MemoryProofs.SmoothReference
open Matrix Set MeasureTheory Thermal CompressionReference SmoothBoundary
open scoped Classical Matrix.L2OpNorm Kronecker Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {J L : Type*} [Fintype J] [Fintype L] [DecidableEq L]

theorem lift_continuous : Continuous (lift (J:=J) (L:=L)) := by
  apply (show LipschitzWith 1 (lift (J:=J) (L:=L)) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro A D
  simp only [dist_eq_norm,NNReal.coe_one,one_mul,← lift_sub]
  exact lift_norm_le (A-D)

theorem lift_factor (A P B : Mat J) (factor : P*A*(1-P)=P*A*B) :
    lift (L:=L) P*lift A*(1-lift P)=lift P*lift A*lift B := by
  have complement : (1-lift (L:=L) P : Mat (J×L))=lift (1-P) := by rw [lift_sub,lift_one]
  calc
    _ = lift (L:=L) (P*A*(1-P)) := by rw [complement,lift_mul (P*A),lift_mul P]
    _ = lift (L:=L) (P*A*B) := congrArg (lift (L:=L)) factor
    _ = _ := by rw [lift_mul (P*A),lift_mul P]

theorem lift_coupling (A P B : Mat J) :
    ‖lift (L:=L) P*lift A*lift B‖≤‖P*A*B‖ := by
  rw [← lift_mul P A,← lift_mul (P*A) B]
  exact lift_norm_le (P*A*B)

variable {R : Type*} [Fintype R]

/-- The enlarged trajectory may contain entanglement with a finite
spectator. Both bounds retain the coupling of the system alone. -/
theorem spectator_smooth {a b : ℝ} (hab : a≤b)
    (A : ℝ → Mat J) (P B : Mat J) (Y : ℝ → Matrix (J×L) R ℂ)
    (hP : Pᴴ=P) (pp : P*P=P) (bb : B*B=B)
    (cA : ContinuousOn A (Icc a b)) (cY : ContinuousOn Y (Icc a b))
    (herm : ∀ t∈Ico a b,(A t)ᴴ=A t)
    (factor : ∀ t∈Ico a b,P*A t*(1-P)=P*A t*B)
    (flow : RightTrajectory (fun t => lift (L:=L) (A t)) Y a b) :
    (‖lift P*Y b‖≤‖lift P*Y a‖+∫ t in a..b,‖P*A t*B‖*‖lift B*Y t‖) ∧
    (lift (L:=L) P*Y a=(0 : Matrix (J×L) R ℂ) →
      ‖lift P*Y b‖^2≤(∫ t in a..b,‖P*A t*B‖^2)*(∫ t in a..b,‖lift B*Y t‖^2)) := by
  let H (t : ℝ) := lift (L:=L) (A t)
  let Q := lift (L:=L) P
  let D := lift (L:=L) B
  have hermH (t : ℝ) (ht : t∈Ico a b) : (H t)ᴴ=H t := by
    change (lift (L:=L) (A t))ᴴ=lift (A t)
    rw [lift_adjoint,herm t ht]
  have hQ : Qᴴ=Q := by unfold Q; rw [lift_adjoint,hP]
  have qq : Q*Q=Q := by unfold Q; rw [← lift_mul,pp]
  have dd : D*D=D := by unfold D; rw [← lift_mul,bb]
  have cH : ContinuousOn H (Icc a b) := lift_continuous.comp_continuousOn cA
  have split (t : ℝ) (ht : t∈Ico a b) : Q*H t*(1-Q)=Q*H t*D :=
    lift_factor (A t) P B (factor t ht)
  have S := smooth_bound hab H Q D Y hQ qq dd cH cY hermH split flow
  have ci {f : ℝ → ℝ} (cf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
    (show ContinuousOn f (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable
  have c (t : ℝ) : ‖Q*H t*D‖≤‖P*A t*B‖ := lift_coupling (A t) P B
  have left : ContinuousOn (fun t => ‖Q*H t*D‖) (Icc a b) :=
    ((continuousOn_const.mul cH).mul continuousOn_const).norm
  have right : ContinuousOn (fun t => ‖P*A t*B‖) (Icc a b) :=
    ((continuousOn_const.mul cA).mul continuousOn_const).norm
  have mass : ContinuousOn (fun t => ‖D*Y t‖) (Icc a b) :=
    (FrozenNorm.mul_continuousOn continuousOn_const cY).norm
  constructor
  · refine S.growth.trans (add_le_add_left ?_ _)
    exact intervalIntegral.integral_mono_on hab (ci (left.mul mass)) (ci (right.mul mass))
      (fun t _ => mul_le_mul_of_nonneg_right (c t) (norm_nonneg _))
  · intro z
    apply (S.squared z).trans
    refine mul_le_mul_of_nonneg_right ?_ (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _))
    exact intervalIntegral.integral_mono_on hab (ci (left.pow 2)) (ci (right.pow 2))
      (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (c t) 2)

end
end MemoryProofs.SmoothReference

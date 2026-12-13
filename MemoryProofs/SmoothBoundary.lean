import MemoryProofs.FrozenNorm
import Mathlib.Algebra.QuadraticDiscriminant

namespace MemoryProofs.SmoothBoundary
open Matrix MeasureTheory Thermal FrozenNorm CompressionDuhamel Set
open scoped Classical Matrix.L2OpNorm Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000

/-- The real interval Cauchy–Schwarz bound follows from the
nonnegative quadratic obtained by integrating (r f - h)^2. -/
theorem integral_cauchy {a b : ℝ} (hab : a≤b) (f h : ℝ → ℝ)
    (cf : ContinuousOn f (Icc a b)) (ch : ContinuousOn h (Icc a b)) :
    (∫ t in a..b,f t*h t)^2≤(∫ t in a..b,(f t)^2)*(∫ t in a..b,(h t)^2) := by
  let ff := ∫ t in a..b,(f t)^2
  let hh := ∫ t in a..b,(h t)^2
  let fh := ∫ t in a..b,f t*h t
  have int {w : ℝ → ℝ} (cw : ContinuousOn w (Icc a b)) : IntervalIntegrable w volume a b :=
    (show ContinuousOn w (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable
  have q (r : ℝ) : 0≤ff*(r*r)+(-2*fh)*r+hh := by
    have pos : 0≤∫ t in a..b,(r*f t-h t)^2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have expr : (fun t => (r*f t-h t)^2)=
        (fun t => (r*r)*(f t)^2+(-2*r)*(f t*h t)+(h t)^2) := by
      funext t
      ring
    rw [expr,intervalIntegral.integral_add
      (int ((continuousOn_const.mul (cf.pow 2)).add (continuousOn_const.mul (cf.mul ch))))
      (int (ch.pow 2))] at pos
    rw [intervalIntegral.integral_add (int (continuousOn_const.mul (cf.pow 2)))
      (int (continuousOn_const.mul (cf.mul ch))),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at pos
    change 0≤(r*r)*ff+(-2*r)*fh+hh at pos
    linarith only [pos,show (r*r)*ff+(-2*r)*fh+hh=ff*(r*r)+(-2*fh)*r+hh by ring]
  have d : discrim ff (-2*fh) hh≤0 := discrim_le_zero q
  change (-2*fh)^2-4*ff*hh≤0 at d
  change fh^2≤ff*hh
  nlinarith only [d]

variable {J R : Type*} [Fintype J] [Fintype R]
local instance : NormedAlgebra ℝ (Mat J) := NormedAlgebra.restrictScalars ℝ ℂ (Mat J)
local instance : NormedSpace ℝ (Matrix J R ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix J R ℂ)
local notation "g" => DrivenContour.Chip.negI

/-- A prescribed full trajectory solves the right Schrödinger
equation on the active interval. -/
def RightTrajectory (A : ℝ → Mat J) (X : ℝ → Matrix J R ℂ) (a b : ℝ) : Prop :=
  ∀ t∈Ico a b,HasDerivWithinAt X ((g • A t)*X t) (Ici t) t

omit [Fintype R] in
theorem split_entrance [DecidableEq J] (A P B : Mat J) (pp : P*P=P) (bb : B*B=B)
    (factor : P*A*(1-P)=P*A*B) (Z : Matrix J R ℂ) :
    P*((g • A)*Z)=(g • (P*A*P))*(P*Z)+(g • (P*A*B))*(B*Z) := by
  have lp : (P*A*P)*P=P*A*P := by rw [Matrix.mul_assoc (P*A) P P,pp]
  have lb : (P*A*B)*B=P*A*B := by rw [Matrix.mul_assoc (P*A) B B,bb]
  have full : P*A*P+P*A*B=P*A := by
    rw [← factor,← Matrix.mul_add]
    have h : P+(1-P)=1 := by abel
    rw [h,Matrix.mul_one]
  have low : (P*A*P)*(P*Z)=(P*A*P)*Z := by rw [← Matrix.mul_assoc (P*A*P) P Z,lp]
  have high : (P*A*B)*(B*Z)=(P*A*B)*Z := by rw [← Matrix.mul_assoc (P*A*B) B Z,lb]
  calc
    _ = g • ((P*A)*Z) := by simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
    _ = g • (((P*A*P)+(P*A*B))*Z) := by rw [full]
    _ = _ := by simp only [Matrix.add_mul,smul_add,Matrix.smul_mul,low,high]

structure SmoothBound (A : ℝ → Mat J) (P B : Mat J)
    (X : ℝ → Matrix J R ℂ) (a b : ℝ) : Prop where
  growth : ‖P*X b‖≤‖P*X a‖+∫ t in a..b, ‖P*A t*B‖*‖B*X t‖
  squared : P*X a=0 →
    ‖P*X b‖^2≤(∫ t in a..b,‖P*A t*B‖^2)*(∫ t in a..b,‖B*X t‖^2)

theorem smooth_bound [DecidableEq J] {a b : ℝ} (hab : a≤b) (A : ℝ → Mat J) (P B : Mat J)
    (X : ℝ → Matrix J R ℂ) (hP : Pᴴ=P) (pp : P*P=P) (bb : B*B=B)
    (cA : ContinuousOn A (Icc a b)) (cX : ContinuousOn X (Icc a b))
    (herm : ∀ t∈Ico a b,(A t)ᴴ=A t)
    (factor : ∀ t∈Ico a b,P*A t*(1-P)=P*A t*B)
    (flow : RightTrajectory A X a b) :
    SmoothBound A P B X a b := by
  let H (t : ℝ) := P*A t*P
  let G (t : ℝ) := P*X t
  let E (t : ℝ) := (g • (P*A t*B))*(B*X t)
  let f (t : ℝ) := ‖P*A t*B‖
  let h (t : ℝ) := ‖B*X t‖
  have cf : ContinuousOn f (Icc a b) := ((continuousOn_const.mul cA).mul continuousOn_const).norm
  have ch : ContinuousOn h (Icc a b) := (mul_continuousOn continuousOn_const cX).norm
  have cG : ContinuousOn G (Icc a b) := mul_continuousOn continuousOn_const cX
  have hH (t : ℝ) (ht : t∈Ico a b) : (H t)ᴴ=H t :=
    compressed_hermitian (A t) P (herm t ht) hP
  have dG (t : ℝ) (ht : t∈Ico a b) :
      HasDerivWithinAt G ((g • H t)*G t+E t) (Ici t) t := by
    have d := (rectangularMul P).hasFDerivAt.comp_hasDerivWithinAt t (flow t ht)
    change HasDerivWithinAt G (P*((g • A t)*X t)) (Ici t) t at d
    rw [split_entrance (A t) P B pp bb (factor t ht) (X t)] at d
    exact d
  have cap (t : ℝ) : ‖E t‖≤f t*h t := by
    have n : ‖g • (P*A t*B)‖=‖P*A t*B‖ := by simp [DrivenContour.Chip.negI,norm_smul]
    simpa only [E,f,h,n] using Matrix.l2_opNorm_mul (g • (P*A t*B)) (B*X t)
  have growth := driven_endpoint hab H G E (fun t => f t*h t) cG (cf.mul ch) hH dG
    (fun t _ => cap t)
  refine ⟨growth,?_⟩
  intro z
  change ‖P*X b‖≤‖P*X a‖+∫ t in a..b,f t*h t at growth
  rw [z,norm_zero,zero_add] at growth
  exact (pow_le_pow_left₀ (norm_nonneg _) growth 2).trans (integral_cauchy hab f h cf ch)

end
end MemoryProofs.SmoothBoundary

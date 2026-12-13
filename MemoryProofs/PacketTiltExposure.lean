import MemoryProofs.GJExposure
import MemoryProofs.SmoothSchedule
import MemoryProofs.PacketTilt

namespace MemoryProofs.PacketTiltExposure
open Matrix Set MeasureTheory Thermal EnergyExposure FrozenNorm SmoothBoundary SpinWords
open scoped Classical Matrix.L2OpNorm Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000

variable {J R : Type*} [Fintype J] [Fintype R]
local instance : NormedAlgebra ℝ (Mat J) := NormedAlgebra.restrictScalars ℝ ℂ (Mat J)
local instance : NormedSpace ℝ (Matrix J R ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix J R ℂ)
local notation "g" => DrivenContour.Chip.negI

omit [Fintype J] [Fintype R] in
theorem tilt_eq_heat (e : J → ℝ) (θ : ℝ) : tilt e θ=SpinWords.heat e (-θ) := by
  simp [tilt,SpinWords.heat,Diagonal.realDiag]

omit [Fintype R] in
theorem reciprocal (e : J → ℝ) (θ : ℝ) : tilt e θ*tilt e (-θ)=1 := by
  unfold tilt
  rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  rw [← Complex.ofReal_mul,← Real.exp_add]
  simp [neg_mul]

omit [Fintype R] in
theorem tilted_generator_defect (e : J → ℝ) (θ : ℝ) (A : Mat J) :
    ‖tilt e θ*(g • A)*tilt e (-θ)-g • A‖=‖rotate e θ A-A‖ := by
  have eq : tilt e θ*(g • A)*tilt e (-θ)-g • A=g • (rotate e θ A-A) := by
    rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
    simp only [tilt_eq_heat,rotate,neg_neg]
  rw [eq,norm_smul]
  simp [DrivenContour.Chip.negI]

/-- The packet tilt comparison controls the entire rectangular column
of the actual right flow, including correlations at its entrance. -/
theorem rectangular_moment {a b : ℝ} (hab : a≤b)
    (A : ℝ → Mat J) (F : PacketHamiltonianVolterra.Flow A)
    (e : J → ℝ) (θ d : ℝ) (Y₀ : Matrix J R ℂ)
    (herm : ∀ t∈Ico a b,(A t)ᴴ=A t)
    (defect : ∀ t∈Ico a b,‖rotate e θ (A t)-A t‖≤d) :
    ‖tilt e θ*(F.U b*Y₀)‖≤Real.exp (d*(b-a))*‖tilt e θ*(F.U a*Y₀)‖ := by
  let S := tilt e θ
  let T := tilt e (-θ)
  let Q := S*F.U b*(F.U a)ᴴ*T
  have ST : S*T=1 := reciprocal e θ
  have TS : T*S=1 := mul_eq_one_comm.mp ST
  have U : ∀ t,(F.U t)ᴴ*F.U t=1 := fun t => mul_eq_one_comm.mp (F.unitary_U t)
  have skew (t : ℝ) (ht : t∈Ico a b) : (g • A t)ᴴ= -(g • A t) := by
    have sg : star g= -g := by simp [DrivenContour.Chip.negI,Complex.star_def]
    rw [Matrix.conjTranspose_smul,herm t ht,sg,neg_smul]
  have budget (t : ℝ) (ht : t∈Ico a b) : ‖S*(g • A t)*T-g • A t‖≤d :=
    (tilted_generator_defect e θ (A t)).le.trans (defect t ht)
  have bound : ‖Q‖≤Real.exp (d*(b-a)) :=
    PacketTilt.propagator F.U (fun t => g • A t) S T ST hab U F.continuous_U.continuousOn
      (fun t _ => F.equation t) skew budget
  have action : Q*(S*(F.U a*Y₀))=S*(F.U b*Y₀) := by
    unfold Q
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc T S,TS,Matrix.one_mul,
      ← Matrix.mul_assoc (F.U a)ᴴ (F.U a),U,Matrix.one_mul]
  rw [← action]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

omit [Fintype R] in
/-- On a clean entrance the diagonal tilt is the identity exactly. -/
theorem tilt_clean (e : J → ℝ) (θ : ℝ) (Y : Matrix J R ℂ)
    (clean : ∀ i j,Y i j≠0 → e i=0) : tilt e θ*Y=Y := by
  ext i j
  rw [tilt,Matrix.diagonal_mul]
  by_cases h : Y i j=0
  · simp [h]
  · simp [clean i j h]

/-- A continuous envelope for the boundary forcing suffices even if
the given generator jumps between packet stages. -/
theorem envelope_growth {a b : ℝ} (hab : a≤b)
    (A : ℝ → Mat J) (P B : Mat J) (Y : ℝ → Matrix J R ℂ) (f : ℝ → ℝ)
    (hP : Pᴴ=P) (pp : P*P=P) (bb : B*B=B)
    (cY : ContinuousOn Y (Icc a b)) (cf : ContinuousOn f (Icc a b))
    (herm : ∀ t∈Ico a b,(A t)ᴴ=A t)
    (factor : ∀ t∈Ico a b,P*A t*(1-P)=P*A t*B)
    (trajectory : RightTrajectory A Y a b)
    (envelope : ∀ t∈Ico a b,‖P*A t*B‖*‖B*Y t‖≤f t) :
    ‖P*Y b‖≤‖P*Y a‖+∫ t in a..b,f t := by
  let H t := P*A t*P
  let V t := P*Y t
  let L t := (g • (P*A t*B))*(B*Y t)
  have hH (t : ℝ) (ht : t∈Ico a b) : (H t)ᴴ=H t :=
    CompressionDuhamel.compressed_hermitian _ _ (herm t ht) hP
  have dV (t : ℝ) (ht : t∈Ico a b) :
      HasDerivWithinAt V ((g • H t)*V t+L t) (Ici t) t := by
    have d := (rectangularMul P).hasFDerivAt.comp_hasDerivWithinAt t (trajectory t ht)
    change HasDerivWithinAt V (P*((g • A t)*Y t)) (Ici t) t at d
    rw [split_entrance _ P B pp bb (factor t ht) (Y t)] at d
    exact d
  have cap (t : ℝ) (ht : t∈Ico a b) : ‖L t‖≤f t := by
    have n : ‖g • (P*A t*B)‖=‖P*A t*B‖ := by simp [DrivenContour.Chip.negI,norm_smul]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [n]
    exact envelope t ht
  exact driven_endpoint hab H V L f (mul_continuousOn continuousOn_const cY) cf hH dV cap

/-- A single bound on the genuine tilted generator and on the incoming
coupling gives leakage on all prefixes of a supplied unitary flow.
There is no reset at a change of generator. -/
theorem defect_window {a b : ℝ}
    (A : ℝ → Mat J) (F : PacketHamiltonianVolterra.Flow A)
    (P : Mat J) (q : J → Prop) (e : J → ℝ) (θ E d c : ℝ) (Y₀ : Matrix J R ℂ)
    (hθ : 0≤θ) (hd : 0≤d) (hc : 0≤c) (hP : Pᴴ=P) (pp : P*P=P)
    (shell : ∀ i,q i → E≤e i)
    (herm : ∀ t∈Ico a b,(A t)ᴴ=A t)
    (factor : ∀ t∈Ico a b,P*A t*(1-P)=P*A t*CSSComponentCompression.selector q)
    (defect : ∀ t∈Ico a b,‖rotate e θ (A t)-A t‖≤d)
    (coupling : ∀ t∈Ico a b,‖P*A t*CSSComponentCompression.selector q‖≤c) :
    let Y t := F.U t*Y₀
    let k := c*Real.exp (d*(b-a)-θ*E)*‖tilt e θ*Y a‖
    ∀ t∈Icc a b, ‖P*Y t‖≤‖P*Y a‖+(t-a)*k ∧ (P*Y a=0 → ‖P*Y t‖^2≤((t-a)*k)^2) := by
  intro Y k t ht
  let B := CSSComponentCompression.selector q
  have inc : Ico a t ⊆ Ico a b := Ico_subset_Ico le_rfl ht.2
  have cY : Continuous Y := (SwapTransport.rightColumn Y₀).continuous.comp F.continuous_U
  have env (s : ℝ) (hs : s∈Ico a t) : ‖P*A s*B‖*‖B*Y s‖≤k := by
    have sub : Ico a s ⊆ Ico a b := Ico_subset_Ico le_rfl (hs.2.le.trans ht.2)
    have moment := rectangular_moment hs.1 A F e θ d Y₀
      (fun r hr => herm r (sub hr)) (fun r hr => defect r (sub hr))
    have exp_le : Real.exp (d*(s-a))≤Real.exp (d*(b-a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (hs.2.le.trans ht.2) a) hd)
    have high := (tilted_amplitude q e hθ shell (Y s)).trans
      (mul_le_mul_of_nonneg_left (moment.trans
        (mul_le_mul_of_nonneg_right exp_le (norm_nonneg _))) (Real.exp_nonneg _))
    refine (mul_le_mul (coupling s (inc hs)) high (norm_nonneg _) hc).trans_eq ?_
    unfold k
    rw [Real.exp_sub,Real.exp_neg]
    ring
  have growth := envelope_growth ht.1 A P B Y (fun _ => k) hP pp
    (CSSComponentCompression.selector_square q) cY.continuousOn continuousOn_const
    (fun s hs => herm s (inc hs)) (fun s hs => factor s (inc hs))
    (SmoothSchedule.flow_column A F Y₀ a t) env
  rw [intervalIntegral.integral_const,smul_eq_mul] at growth
  refine ⟨growth,?_⟩
  intro h
  rw [h,norm_zero,zero_add] at growth
  exact pow_le_pow_left₀ (norm_nonneg _) growth 2

end
end MemoryProofs.PacketTiltExposure

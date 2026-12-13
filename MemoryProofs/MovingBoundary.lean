import MemoryProofs.SmoothBoundary

namespace MemoryProofs.MovingBoundary
open Matrix MeasureTheory Thermal SmoothBoundary FrozenNorm Set Filter
open scoped Classical Matrix.L2OpNorm Interval Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {J R : Type*} [Fintype J] [Fintype R]
local instance : NormedAlgebra ℝ (Mat J) := NormedAlgebra.restrictScalars ℝ ℂ (Mat J)
local instance : NormedSpace ℝ (Matrix J R ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix J R ℂ)
local notation "g" => DrivenContour.Chip.negI

omit [Fintype R] in
theorem projection_derivative {a b u : ℝ} (hu : u∈Ico a b) (P : ℝ → Mat J) (D : Mat J)
    (idem : ∀ t∈Icc a b,P t*P t=P t) (adj : ∀ t∈Icc a b,(P t)ᴴ=P t)
    (d : HasDerivWithinAt P D (Ici u) u) :
    D*P u+P u*D=D ∧ Dᴴ=D := by
  have ev : ∀ᶠ t in 𝓝[Ici u] u,t∈Icc a b := Icc_mem_nhdsGE_of_mem hu
  have same : P =ᶠ[𝓝[Ici u] u] (fun t => P t*P t) :=
    ev.mono (fun t ht => (idem t ht).symm)
  have adjSame : P =ᶠ[𝓝[Ici u] u] (fun t => (P t)ᴴ) :=
    ev.mono (fun t ht => (adj t ht).symm)
  have prod := (d.mul d).congr_of_eventuallyEq_of_mem same left_mem_Ici
  have starD := ContourIntegrals.adjoint.hasFDerivAt.comp_hasDerivWithinAt u d
  change HasDerivWithinAt (fun t => (P t)ᴴ) Dᴴ (Ici u) u at starD
  have adjDeriv := starD.congr_of_eventuallyEq_of_mem adjSame left_mem_Ici
  have unique := uniqueDiffOn_Ici u u left_mem_Ici
  exact ⟨unique.eq_deriv _ prod d,unique.eq_deriv _ adjDeriv d⟩

def rotation (A P D : Mat J) : Mat J := D*P-P*D+g • (P*A*P)
def incoming (A P D : Mat J) : Mat J := (D+g • (P*A))*(1-P)

omit [Fintype R] in
theorem rotation_skew (A P D : Mat J) (hA : Aᴴ=A) (hP : Pᴴ=P) (hD : Dᴴ=D) :
    (rotation A P D)ᴴ= -rotation A P D := by
  have cg : star g= -g := by simp [DrivenContour.Chip.negI,Complex.star_def]
  unfold rotation
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul,hA,hP,hD,cg,neg_smul,Matrix.mul_assoc]
  abel

omit [Fintype R] in
theorem rotation_plus_incoming (A P D : Mat J)
    (pp : P*P=P) (tan : D*P+P*D=D) :
    rotation A P D*P+incoming A P D=D+g • (P*A) := by
  have z : P*D*P=0 := by
    have e := congrArg (fun M : Mat J => M*P) tan
    change (D*P+P*D)*P=D*P at e
    rw [Matrix.add_mul,Matrix.mul_assoc D P P,pp] at e
    exact add_eq_left.mp e
  have low : (P*A*P)*P=P*A*P := by rw [Matrix.mul_assoc (P*A) P P,pp]
  unfold rotation incoming
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul]
  rw [Matrix.mul_assoc D P P,pp,z,low]
  abel

omit [Fintype R] in
theorem entering_equation (A P D B : Mat J) (pp : P*P=P) (bb : B*B=B)
    (tan : D*P+P*D=D) (factor : incoming A P D=incoming A P D*B) (Y : Matrix J R ℂ) :
    P*((g • A)*Y)+D*Y=
      rotation A P D*(P*Y)+(incoming A P D*B)*(B*Y) := by
  have coupling : (incoming A P D*B)*(B*Y)=(incoming A P D)*Y := by
    rw [← Matrix.mul_assoc (incoming A P D*B) B Y,
      Matrix.mul_assoc (incoming A P D) B B,bb,← factor]
  rw [coupling,← Matrix.mul_assoc (rotation A P D) P Y,← Matrix.add_mul,
    rotation_plus_incoming A P D pp tan,Matrix.add_mul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,add_comm]

omit [Fintype R] in
theorem imaginary_hermitian (K : Mat J) (hK : Kᴴ= -K) : (Complex.I • K)ᴴ=Complex.I • K := by
  have i : star Complex.I= -Complex.I := by simp [Complex.star_def]
  rw [Matrix.conjTranspose_smul,hK,i,smul_neg,neg_smul,neg_neg]

omit [Fintype J] [Fintype R] in
theorem generator_sign (K : Mat J) : g • (Complex.I • K)=K := by
  simp [DrivenContour.Chip.negI,smul_smul,Complex.I_mul_I]

/-- The moving target pays the full entrance, including the
derivative of the projection. The fixed selector B must factor
that full block on the active interval. -/
theorem moving_bound {a b : ℝ} (hab : a≤b) (A P D : ℝ → Mat J) (B : Mat J)
    (Y : ℝ → Matrix J R ℂ) (bb : B*B=B)
    (cA : ContinuousOn A (Icc a b)) (cP : ContinuousOn P (Icc a b))
    (cD : ContinuousOn D (Icc a b)) (cY : ContinuousOn Y (Icc a b))
    (hA : ∀ t∈Ico a b,(A t)ᴴ=A t)
    (hP : ∀ t∈Icc a b,(P t)ᴴ=P t) (pp : ∀ t∈Icc a b,P t*P t=P t)
    (dP : ∀ t∈Ico a b,HasDerivWithinAt P (D t) (Ici t) t)
    (factor : ∀ t∈Ico a b,incoming (A t) (P t) (D t)=incoming (A t) (P t) (D t)*B)
    (flow : RightTrajectory A Y a b) :
    (‖P b*Y b‖≤‖P a*Y a‖+
      ∫ t in a..b,‖incoming (A t) (P t) (D t)*B‖*‖B*Y t‖) ∧
    (P a*Y a=0 → ‖P b*Y b‖^2≤
      (∫ t in a..b,‖incoming (A t) (P t) (D t)*B‖^2)*(∫ t in a..b,‖B*Y t‖^2)) := by
  let K t := rotation (A t) (P t) (D t)
  let H t := Complex.I • K t
  let G t := P t*Y t
  let L t := incoming (A t) (P t) (D t)
  let E t := (L t*B)*(B*Y t)
  let f t := ‖L t*B‖
  let h t := ‖B*Y t‖
  have cG : ContinuousOn G (Icc a b) := mul_continuousOn cP cY
  have cL : ContinuousOn L (Icc a b) := by
    unfold L incoming
    exact (cD.add (continuousOn_const.smul (cP.mul cA))).mul (continuousOn_const.sub cP)
  have cf : ContinuousOn f (Icc a b) := (cL.mul continuousOn_const).norm
  have ch : ContinuousOn h (Icc a b) := (mul_continuousOn continuousOn_const cY).norm
  have hd (t : ℝ) (ht : t∈Ico a b) : D t*P t+P t*D t=D t ∧ (D t)ᴴ=D t :=
    projection_derivative ht P (D t) pp hP (dP t ht)
  have hH (t : ℝ) (ht : t∈Ico a b) : (H t)ᴴ=H t :=
    imaginary_hermitian (K t) (rotation_skew (A t) (P t) (D t)
      (hA t ht) (hP t (Ico_subset_Icc_self ht)) (hd t ht).2)
  have dG (t : ℝ) (ht : t∈Ico a b) :
      HasDerivWithinAt G ((g • H t)*G t+E t) (Ici t) t := by
    have d := rectangularMul.hasDerivWithinAt_of_bilinear (dP t ht) (flow t ht)
    change HasDerivWithinAt G (P t*((g • A t)*Y t)+D t*Y t) (Ici t) t at d
    rw [entering_equation (A t) (P t) (D t) B (pp t (Ico_subset_Icc_self ht)) bb
      (hd t ht).1 (factor t ht) (Y t)] at d
    have sign : g • H t=K t := generator_sign (K t)
    rw [sign]
    exact d
  have growth := driven_endpoint hab H G E (fun t => f t*h t) cG (cf.mul ch) hH dG
    (fun t _ => Matrix.l2_opNorm_mul (L t*B) (B*Y t))
  refine ⟨growth,?_⟩
  intro z
  change ‖P b*Y b‖≤‖P a*Y a‖+∫ t in a..b,f t*h t at growth
  rw [z,norm_zero,zero_add] at growth
  exact (pow_le_pow_left₀ (norm_nonneg _) growth 2).trans (integral_cauchy hab f h cf ch)

end
end MemoryProofs.MovingBoundary

import MemoryProofs.CSSBoundaryTilt
import MemoryProofs.PacketExactExposure

namespace MemoryProofs.PacketExactExposure
open Matrix Finset Set Thermal SpinWords
open scoped Classical Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {J : Type*} [Fintype J]

theorem diagonal_defect (e : J → ℝ) (θ : ℝ) (v : J → ℂ) :
    rotate e θ (Matrix.diagonal v)=Matrix.diagonal v := by
  have comm : Commute (EnergyExposure.tilt e (-θ)) (Matrix.diagonal v) := by
    change EnergyExposure.tilt e (-θ)*Matrix.diagonal v=
      Matrix.diagonal v*EnergyExposure.tilt e (-θ)
    simp only [EnergyExposure.tilt,Matrix.diagonal_mul_diagonal,mul_comm]
  unfold rotate
  rw [← PacketTiltExposure.tilt_eq_heat e θ,← show EnergyExposure.tilt e (-θ)=heat e θ by
    rw [PacketTiltExposure.tilt_eq_heat,neg_neg]]
  change EnergyExposure.tilt e θ*Matrix.diagonal v*EnergyExposure.tilt e (-θ)=_
  rw [Matrix.mul_assoc,← comm.eq,← Matrix.mul_assoc,PacketTiltExposure.reciprocal,Matrix.one_mul]

/-- The unbounded commuting diagonal is removed before the defect is
estimated. The weighted mass charges only the finite local terms. -/
theorem stage_defect {T : Type*} (terms : Finset T) (D : T → Mat J) (v : J → ℂ)
    (e : J → ℝ) (q : T → ℝ) {θ m : ℝ} (hθ : 0≤θ)
    (hq : ∀ j∈terms,0≤q j) (small : ∀ j∈terms,(2*θ)*q j≤1)
    (localD : ∀ j∈terms,ContourSpinCost.Local e (q j) (D j))
    (mass : ∑ j ∈ terms,q j*‖D j‖≤m) :
    let G := Matrix.diagonal v+∑ j ∈ terms,D j
    ‖rotate e θ G-G‖≤3*θ*m := by
  intro G
  have eq : rotate e θ G-G=∑ j ∈ terms,(rotate e θ (D j)-D j) := by
    change rotate e θ (Matrix.diagonal v+∑ j ∈ terms,D j)-
      (Matrix.diagonal v+∑ j ∈ terms,D j)=_
    have add : rotate e θ (Matrix.diagonal v+∑ j ∈ terms,D j)=
        rotate e θ (Matrix.diagonal v)+∑ j ∈ terms,rotate e θ (D j) := by
      simp only [rotate,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul]
    rw [add,diagonal_defect,add_sub_add_left_eq_sub,sum_sub_distrib]
  rw [eq]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ j ∈ terms,(3/2)*((2*θ)*q j)*‖D j‖ := by
      apply sum_le_sum
      intro j hj
      have v := PacketTilt.local_defect e (D j) (by positivity : 0≤2*θ)
        (hq j hj) (small j hj) (localD j hj)
      rwa [show (2*θ)/2=θ by ring] at v
    _ = 3*θ*(∑ j ∈ terms,q j*‖D j‖) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ 3*θ*m := mul_le_mul_of_nonneg_left mass (by positivity)

/-- Diagonal energy cannot contribute to the target entrance. The
sum of term norms is a sufficient open-system coupling budget. -/
theorem stage_coupling {T : Type*} (p q : J → Prop) (disjoint : ∀ i,p i → ¬q i)
    (terms : Finset T) (D : T → Mat J) (v : J → ℂ) :
    ‖CSSComponentCompression.selector p*(Matrix.diagonal v+∑ j ∈ terms,D j)*
      CSSComponentCompression.selector q‖≤∑ j ∈ terms,‖D j‖ := by
  let P := CSSComponentCompression.selector p
  let B := CSSComponentCompression.selector q
  have z : P*Matrix.diagonal v*B=0 := by
    ext i j
    rw [CSSComponentCompression.select_entry,Matrix.zero_apply]
    split
    · rename_i h
      by_cases e : i=j
      · subst j
        exact False.elim (disjoint i h.1 h.2)
      · exact Matrix.diagonal_apply_ne _ e
    · rfl
  have mul_eq : P*(Matrix.diagonal v+∑ j ∈ terms,D j)*B=P*(∑ j ∈ terms,D j)*B := by
    rw [Matrix.mul_add,Matrix.add_mul,z,zero_add]
  change ‖P*(Matrix.diagonal v+∑ j ∈ terms,D j)*B‖≤_
  rw [mul_eq]
  have s : ‖P*(∑ j ∈ terms,D j)‖≤‖∑ j ∈ terms,D j‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (CSSComponentLeakage.selector_norm p))
  have ns : ‖∑ j ∈ terms,D j‖≤∑ j ∈ terms,‖D j‖ := norm_sum_le _ _
  have outer : ‖P*(∑ j ∈ terms,D j)*B‖≤‖P*(∑ j ∈ terms,D j)‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (CSSComponentLeakage.selector_norm q))
  exact outer.trans (s.trans ns)

end
end MemoryProofs.PacketExactExposure

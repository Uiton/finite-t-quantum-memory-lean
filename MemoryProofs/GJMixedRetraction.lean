import MemoryProofs.GJMixedLocal
import MemoryProofs.GJLocalFlagDegree
import MemoryProofs.GJTensorRetraction

namespace MemoryProofs.GJMixedRetraction
open NumberField Matrix
open GJBase GJFaces GJFaceGeometry GJMixedTensor GJAnchoredFibers GJAnchoredFaces
open GJAnchorFrames GJMixedLocal GJMixedActual GJCoefficients
open GJAnchorTensor (FactorStep upperFT)
open CSSFlagContraction CSSFlagGeometry GJCubical GJTensorRetraction
open CSSMatrixDegree
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 140000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (a : Table A ev n) (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ)

local notation "S" => StalkIndex A ev mode tw
local notation "F" => Coeff d

abbrev Retained := ∀ i, (localData A ev a mode tw i).retained

local instance localRetainedFinite (i : Fin 4) : Fintype ((localData A ev a mode tw i).retained) :=
  (localData A ev a mode tw i).finite

local instance localRetainedDecide (i : Fin 4) : DecidableEq ((localData A ev a mode tw i).retained) :=
  (localData A ev a mode tw i).decidable

def normal :=
  finite (fun i : Fin 4 => (localData A ev a mode tw i).retract)

theorem normal_d : (normal A ev a mode tw).d=axesSum A ev a mode tw := by
  rw [normal,finite_d]
  have e : (fun i : Fin 4 => (localData A ev a mode tw i).retract.d)=axisDiff A ev a mode tw :=
    funext fun i => (localData A ev a mode tw i).correct
  rw [e]
  rfl

theorem normal_graded : Graded (normal A ev a mode tw) (fun x => ∑ i, localGrade A ev a mode tw i (x i)) :=
  finite_graded _ _ (fun i => (localData A ev a mode tw i).graded)

variable [Fintype (Table A ev n)]
attribute [local instance] GJAnchorTensor.upperFT GJMixedTensor.tensorFiberFT

def pulled :=
  permute (normal A ev a mode tw) (chart A ev a hn mode tw) (Equiv.refl _)

theorem pulled_d :
    (pulled A ev a hn mode tw).d =
      (axesSum A ev a mode tw).submatrix (chart A ev a hn mode tw) (chart A ev a hn mode tw) := by
  change (normal A ev a mode tw).d.submatrix _ _=_
  rw [normal_d]

def onFiber :=
  basisChange (pulled A ev a hn mode tw) (matrixOf A ev a hn mode tw true) (matrixOf A ev a hn mode tw false)
    (matrix_inverse A ev a hn mode tw).1

theorem onFiber_d :
    (onFiber A ev a hn mode tw).d=anchored A ev S a (GJMixedActual.boundary A ev mode tw) := by
  let U := matrixOf A ev a hn mode tw true
  let V := matrixOf A ev a hn mode tw false
  let D := anchored A ev S a (GJMixedActual.boundary A ev mode tw)
  have h : U * D * V=(pulled A ev a hn mode tw).d :=
    (conjugation_eq A ev a hn mode tw).trans (pulled_d A ev a hn mode tw).symm
  have vu : V*U=1 := (matrix_inverse A ev a hn mode tw).2
  change V * (pulled A ev a hn mode tw).d * U=D
  rw [← h,← Matrix.mul_assoc V (U*D) V,← Matrix.mul_assoc V U D,vu,
    Matrix.one_mul,Matrix.mul_assoc D V U,vu,Matrix.mul_one]

def gradeOnFiber (x : Fiber A ev S a) : ℕ :=
  ∑ i, localGrade A ev a mode tw i (chart A ev a hn mode tw x i)

omit [Fintype (Table A ev n)] in
theorem grade_eq_of_upper (x y : Fiber A ev S a) (h : x.1=y.1) :
    gradeOnFiber A ev a hn mode tw x=gradeOnFiber A ev a hn mode tw y := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [localGrade,chart_apply,h]

omit [Fintype (Table A ev n)] in
theorem matrix_support (inv : Bool) (x y : Fiber A ev S a)
    (nz : matrixOf A ev a hn mode tw inv x y≠0) : x.1=y.1 := by
  by_contra ne
  apply nz
  exact blockDiagonal'_apply_ne _ _ _ ne

theorem onFiber_graded : Graded (onFiber A ev a hn mode tw) (gradeOnFiber A ev a hn mode tw) := by
  have gp : Graded (pulled A ev a hn mode tw) (gradeOnFiber A ev a hn mode tw) :=
    permute_graded _ _ _ _ (normal_graded A ev a mode tw)
  constructor
  · intro x y ne
    change (matrixOf A ev a hn mode tw false * (pulled A ev a hn mode tw).h * matrixOf A ev a hn mode tw true) x y≠0 at ne
    obtain ⟨z,u,v⟩ := CSSMatrixDegree.HasDegree.nonzero_factor _ _ _ _ ne
    obtain ⟨t,h₁,h₂⟩ := CSSMatrixDegree.HasDegree.nonzero_factor _ _ _ _ u
    rw [grade_eq_of_upper A ev a hn mode tw x t (matrix_support A ev a hn mode tw false x t h₁),
      ← grade_eq_of_upper A ev a hn mode tw z y (matrix_support A ev a hn mode tw true z y v)]
    exact gp.hom _ _ h₂
  · intro x y ne
    change (matrixOf A ev a hn mode tw false * (pulled A ev a hn mode tw).i) x y≠0 at ne
    obtain ⟨z,h,k⟩ := CSSMatrixDegree.HasDegree.nonzero_factor _ _ _ _ ne
    rw [grade_eq_of_upper A ev a hn mode tw x z (matrix_support A ev a hn mode tw false x z h)]
    exact gp.base _ _ k

omit [Fintype (Table A ev n)] in
theorem grade_formula (x : Fiber A ev S a) :
    gradeOnFiber A ev a hn mode tw x=4-rank A ev x.1.val := by
  have H : (∑ i : Fin 4, localGrade A ev a mode tw i (chart A ev a hn mode tw x i)) +
      rank A ev x.1.val=4 := by
    unfold rank directions
    rw [Finset.card_filter,← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin 4, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [chart_apply]
        simp only [localGrade,part_shape A ev a hn x.1 i]
        by_cases h : shape A ev x.1.val i=none <;> simp [h]
      _ = 4 := by simp
  unfold gradeOnFiber
  omega

omit [Fintype (Table A ev n)] in
theorem axis_exact (i : Fin 4) :
    Exact (localData A ev a mode tw i).retract (fun x => (localGrade A ev a mode tw i x : ℤ)) := by
  have grade_bound (x : At A ev a mode tw i) : localGrade A ev a mode tw i x ≤ 1 := by
    unfold localGrade
    split <;> decide
  let C := (localData A ev a mode tw i).retract
  have gg := (localData A ev a mode tw i).graded
  refine ⟨?_,?_,?_⟩
  · intro x y nz
    change C.d x y≠0 at nz
    have e : C.d=axisDiff A ev a mode tw i := (localData A ev a mode tw i).correct
    rw [e] at nz
    have hg : GJAnchorTensor.FactorStep A ev a x.1 y.1 := by
      by_contra ne
      exact nz ((axis_value A ev a mode tw x y).trans (if_neg ne))
    have u : localGrade A ev a mode tw i x=1 := if_neg hg.1
    have v : localGrade A ev a mode tw i y=0 := if_pos hg.2
    simp [u,v]
  · intro x y nz
    have lt := gg.hom x y nz
    have x1 := grade_bound x
    have y1 := grade_bound y
    change (localGrade A ev a mode tw i x : ℤ)=(localGrade A ev a mode tw i y : ℤ)+(-1)
    omega
  · intro x y nz
    have e := gg.base x y nz
    simp [e]

omit [Fintype (Table A ev n)] in
theorem normal_exact :
    Exact (normal A ev a mode tw) (fun x => ((∑ i, localGrade A ev a mode tw i (x i) : ℕ) : ℤ)) := by
  simpa only [Nat.cast_sum] using GJLocalFlagDegree.finite_exact (fun i => (localData A ev a mode tw i).retract)
    (fun i x => (localGrade A ev a mode tw i x : ℤ)) (axis_exact A ev a mode tw)



theorem anchored_exact :
    Exact (onFiber A ev a hn mode tw) (fun x => (gradeOnFiber A ev a hn mode tw x : ℤ)) := by
  have E : Exact (pulled A ev a hn mode tw) (fun x => (gradeOnFiber A ev a hn mode tw x : ℤ)) :=
    GJLocalFlagDegree.permute_exact (GJMixedTensor.chart A ev a hn mode tw) (Equiv.refl _) (normal_exact A ev a mode tw)
  have frame (inv : Bool) :
      HasDegree (matrixOf A ev a hn mode tw inv) (fun x => (gradeOnFiber A ev a hn mode tw x : ℤ))
        (fun x => (gradeOnFiber A ev a hn mode tw x : ℤ)) 0 := by
    intro x y nz
    have e := grade_eq_of_upper A ev a hn mode tw x y (matrix_support A ev a hn mode tw inv x y nz)
    simp [e]
  exact GJLocalFlagDegree.basisChange_exact (matrix_inverse A ev a hn mode tw).1 E (frame true) (frame false)


end
end MemoryProofs.GJMixedRetraction

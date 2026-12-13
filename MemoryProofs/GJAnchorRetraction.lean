import MemoryProofs.GJAnchorLocalRetraction
import MemoryProofs.GJTensorRetraction

namespace MemoryProofs.GJAnchorRetraction
open NumberField Matrix
open GJBase GJFaces GJFaceGeometry GJAnchorTensor GJAnchoredFibers GJAnchoredFaces
open GJAnchorFrames GJAnchorLocalRetraction GJVerticalMatrix GJCoefficients
open CSSFlagContraction CSSFlagGeometry GJCubical GJTensorRetraction
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 140000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (a : Table A ev n) (hn : 1 ≤ n) (tw : Fin 4 → ℕ)

local notation "S" => StalkIndex A ev tw
local notation "F" => Coeff d

abbrev Retained := ∀ i, (localData A ev a tw i).retained

local instance localRetainedFinite (i : Fin 4) : Fintype ((localData A ev a tw i).retained) :=
  (localData A ev a tw i).finite

local instance localRetainedDecide (i : Fin 4) : DecidableEq ((localData A ev a tw i).retained) :=
  (localData A ev a tw i).decidable

def normal :=
  finite (fun i : Fin 4 => (localData A ev a tw i).retract)

theorem normal_d : (normal A ev a tw).d=axesSum A ev a tw := by
  rw [normal,finite_d]
  have e : (fun i : Fin 4 => (localData A ev a tw i).retract.d)=axisDiff A ev a tw :=
    funext fun i => (localData A ev a tw i).correct
  rw [e]
  rfl

theorem normal_graded : Graded (normal A ev a tw) (fun x => ∑ i, localGrade A ev a tw i (x i)) :=
  finite_graded _ _ (fun i => (localData A ev a tw i).graded)

variable [Fintype (Table A ev n)]
attribute [local instance] GJAnchorTensor.upperFT GJAnchorTensor.tensorFiberFT

def pulled :=
  permute (normal A ev a tw) (chart A ev a hn tw) (Equiv.refl _)

theorem pulled_d :
    (pulled A ev a hn tw).d =
      (axesSum A ev a tw).submatrix (chart A ev a hn tw) (chart A ev a hn tw) := by
  change (normal A ev a tw).d.submatrix _ _=_
  rw [normal_d]

def onFiber :=
  basisChange (pulled A ev a hn tw) (matrixOf A ev a hn tw true) (matrixOf A ev a hn tw false)
    (matrix_inverse A ev a hn tw).1

theorem onFiber_d :
    (onFiber A ev a hn tw).d=anchored A ev S a (GJVerticalMatrix.boundary A ev tw) := by
  let U := matrixOf A ev a hn tw true
  let V := matrixOf A ev a hn tw false
  let D := anchored A ev S a (GJVerticalMatrix.boundary A ev tw)
  have h : U * D * V=(pulled A ev a hn tw).d :=
    (conjugation_eq A ev a hn tw).trans (pulled_d A ev a hn tw).symm
  have vu : V*U=1 := (matrix_inverse A ev a hn tw).2
  change V * (pulled A ev a hn tw).d * U=D
  rw [← h,← Matrix.mul_assoc V (U*D) V,← Matrix.mul_assoc V U D,vu,
    Matrix.one_mul,Matrix.mul_assoc D V U,vu,Matrix.mul_one]

def gradeOnFiber (x : Fiber A ev S a) : ℕ :=
  ∑ i, localGrade A ev a tw i (chart A ev a hn tw x i)

omit [Fintype (Table A ev n)] in
theorem grade_eq_of_upper (x y : Fiber A ev S a) (h : x.1=y.1) :
    gradeOnFiber A ev a hn tw x=gradeOnFiber A ev a hn tw y := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [localGrade,chart_apply,h]

omit [Fintype (Table A ev n)] in
theorem matrix_support (inv : Bool) (x y : Fiber A ev S a)
    (nz : matrixOf A ev a hn tw inv x y≠0) : x.1=y.1 := by
  by_contra ne
  apply nz
  exact blockDiagonal'_apply_ne _ _ _ ne

theorem factorNonzero {X Y Z R : Type*} [Fintype Y] [Semiring R]
    (M : Matrix X Y R) (N : Matrix Y Z R) (x : X) (z : Z) (nz : (M*N) x z≠0) :
    ∃ y, M x y≠0 ∧ N y z≠0 := by
  by_contra h
  apply nz
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases e : M x y=0
  · rw [e,zero_mul]
  · have e' : N y z=0 := by
      by_contra h'
      exact h ⟨y,e,h'⟩
    rw [e',mul_zero]

theorem onFiber_graded : Graded (onFiber A ev a hn tw) (gradeOnFiber A ev a hn tw) := by
  have gp : Graded (pulled A ev a hn tw) (gradeOnFiber A ev a hn tw) :=
    permute_graded _ _ _ _ (normal_graded A ev a tw)
  constructor
  · intro x y ne
    change (matrixOf A ev a hn tw false * (pulled A ev a hn tw).h * matrixOf A ev a hn tw true) x y≠0 at ne
    obtain ⟨z,u,v⟩ := factorNonzero _ _ _ _ ne
    obtain ⟨t,h₁,h₂⟩ := factorNonzero _ _ _ _ u
    rw [grade_eq_of_upper A ev a hn tw x t (matrix_support A ev a hn tw false x t h₁),
      ← grade_eq_of_upper A ev a hn tw z y (matrix_support A ev a hn tw true z y v)]
    exact gp.hom _ _ h₂
  · intro x y ne
    change (matrixOf A ev a hn tw false * (pulled A ev a hn tw).i) x y≠0 at ne
    obtain ⟨z,h,k⟩ := factorNonzero _ _ _ _ ne
    rw [grade_eq_of_upper A ev a hn tw x z (matrix_support A ev a hn tw false x z h)]
    exact gp.base _ _ k

omit [Fintype (Table A ev n)] in
theorem grade_formula (x : Fiber A ev S a) :
    gradeOnFiber A ev a hn tw x=4-rank A ev x.1.val := by
  have H : (∑ i : Fin 4, localGrade A ev a tw i (chart A ev a hn tw x i)) +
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

end
end MemoryProofs.GJAnchorRetraction

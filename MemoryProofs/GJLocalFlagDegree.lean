import MemoryProofs.CSSMatrixDegree
import MemoryProofs.GJDualAxis

namespace MemoryProofs.GJLocalFlagDegree
open Matrix NumberField CSSFlagContraction CSSFlagGeometry CSSMatrixDegree
open GJCubical GJTensorRetraction
open scoped BigOperators Classical Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 150000

section Operations
variable {F X Y U V : Type*} [Field F] [CharP F 2]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]

omit [CharP F 2] in
theorem permute_exact {C : Data F X Y} (e : U ≃ X) (f : V ≃ Y) {r : X → ℤ}
    (h : Exact C r) : Exact (permute C e f) (r ∘ e) :=
  ⟨h.d.submatrix e e,h.h.submatrix e e,h.i.submatrix e f⟩

omit [CharP F 2] in
theorem basisChange_exact {C : Data F X Y} {r : X → ℤ} {U V : Matrix X X F}
    (uv : U*V=1) (h : Exact C r)
    (u : HasDegree U r r 0) (v : HasDegree V r r 0) :
    Exact (basisChange C U V uv) r :=
  ⟨v.mul h.d |>.mul u,v.mul h.h |>.mul u,v.mul h.i⟩

theorem finite_exact {m : ℕ} {P Q : Fin m → Type*}
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (C : ∀ i, Data F (P i) (Q i)) (r : ∀ i, P i → ℤ) (h : ∀ i, Exact (C i) (r i)) :
    Exact (finite C) (fun x => ∑ i, r i (x i)) := by
  induction m with
  | zero =>
    have h0 := permute_exact (Equiv.ofUnique (∀ i, P i) (Fin 1))
      (Equiv.ofUnique (∀ i, Q i) (Fin 1)) (Exact.coefficients (R:=F) (X:=Fin 1))
    exact (show ((fun _ : Fin 1 => (0:ℤ)) ∘ Equiv.ofUnique (∀ i, P i) (Fin 1)) =
      (fun x => ∑ i, r i (x i)) by funext x; simp) ▸ h0
  | succ m ih =>
    have hT := (h 0).tensor (ih (fun i => C i.succ) (fun i => r i.succ) (fun i => h i.succ))
    have H := permute_exact (Fin.consEquiv P).symm (Fin.consEquiv Q).symm hT
    have eq : (fun x : P 0 × (∀ i : Fin m, P i.succ) =>
      r 0 x.1 + ∑ i, r i.succ (x.2 i)) ∘ (Fin.consEquiv P).symm =
      (fun x => ∑ i, r i (x i)) := by
      funext x
      simp [Fin.sum_univ_succ,Fin.tail]
    exact eq ▸ H

end Operations

section Cubes
variable (F : Type*) [Field F] [CharP F 2]

theorem cell_exact : Exact (cellInterval F) (fun x => (edgeGrade x : ℤ)) := by
  have H : Exact (CSSFlagContraction.interval F) (fun x => (intervalRank x : ℤ)) := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [CSSFlagContraction.interval,intervalRank]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [CSSFlagContraction.interval,intervalRank]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [CSSFlagContraction.interval,intervalRank]
  have e : ((fun x => (intervalRank x : ℤ)) ∘ intervalIndex) =
      (fun x => (edgeGrade x : ℤ)) := by
    funext x
    cases x with | none => rfl | some b => cases b <;> rfl
  exact e ▸ permute_exact intervalIndex (Equiv.refl _) H

theorem cube_exact (m : ℕ) : Exact (contract F m) (fun x => (dGrade x : ℤ)) := by
  induction m with
  | zero =>
    have h := permute_exact (Equiv.ofUnique (Cube 0) (Fin 1)) (Equiv.refl _)
      (Exact.coefficients (R:=F) (X:=Fin 1))
    exact (show ((fun _ : Fin 1 => (0:ℤ)) ∘ Equiv.ofUnique (Cube 0) (Fin 1)) =
      (fun x => (dGrade x : ℤ)) by funext x; simp [dGrade]) ▸ h
  | succ m ih =>
    have h := permute_exact (tailEquiv m) unitPair ((cell_exact F).tensor ih)
    have e : (fun x : Option Bool × Cube m => (edgeGrade x.1 : ℤ) + (dGrade x.2 : ℤ)) ∘
        tailEquiv m = (fun x => (dGrade x : ℤ)) := by
      funext x
      simp [tailEquiv,dGrade,Fin.sum_univ_succ,Fin.tail]
    exact e ▸ h

theorem arbitrary_exact (J : Type*) [Fintype J] [DecidableEq J] :
    Exact (arbitrary F J) (fun x => ((∑ i, edgeGrade (x i) : ℕ) : ℤ)) := by
  have h := permute_exact (chart J) (Equiv.refl _) (cube_exact F (Fintype.card J))
  have eq : ((fun x => (dGrade x : ℤ)) ∘ chart J) =
      (fun x => ((∑ i, edgeGrade (x i) : ℕ) : ℤ)) := by
    funext x
    exact congrArg Int.ofNat ((Fintype.equivFin J).symm.sum_comp (fun i => edgeGrade (x i)))
  exact eq ▸ h

end Cubes

section Horizontal
open GJBase GJFaces GJFaceGeometry GJFaceFlags GJHorizontalFiber
variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (a : Table A ev n) (F : Type*) [Field F] [CharP F 2]

theorem horizontal_local (S : Type*) [Fintype S] :
    Exact (atFace A ev a F S) (fun x => (rank A ev (subface A ev a x.1).val : ℤ)) := by
  have E := (arbitrary_exact F (Free A ev a)).tensor (Exact.coefficients (R:=F) (X:=S))
  have e : (fun x : Coordinates A ev a S => ((∑ i, edgeGrade (x.1 i) : ℕ) : ℤ) + 0) =
      (fun x => (rank A ev (subface A ev a x.1).val : ℤ)) := by
    funext x
    rw [add_zero,GJFlagRetraction.rank_chart]
  exact e ▸ E


attribute [local instance] GJFlagRetraction.coordsFintype GJFlagRetraction.coordsDecidableEq
  GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq

variable (S : Table A ev n → Type*) [Fintype (Table A ev n)] [∀ q, Fintype (S q)]

theorem horizontal_global_h (x y : GJFlagRetraction.Coords A ev (n:=n) S)
    (nz : (GJFlagRetraction.contraction A ev S F).h x y≠0) :
    (rank A ev x.1 : ℤ)-GJFlagRetraction.lowerRank A ev S x =
      (rank A ev y.1 : ℤ)-GJFlagRetraction.lowerRank A ev S y+1 := by
  rcases x with ⟨q,x⟩
  rcases y with ⟨r,y⟩
  change blockDiagonal' (fun q : Table A ev n => (atFace A ev q F (S q)).h) ⟨q,x⟩ ⟨r,y⟩≠0 at nz
  by_cases e : q=r
  · subst r
    rw [blockDiagonal'_apply_eq] at nz
    have h := (horizontal_local A ev q F (S q)).h x y nz
    change (rank A ev (subface A ev q x.1).val : ℤ)=
      (rank A ev (subface A ev q y.1).val : ℤ)+(-1) at h
    change (rank A ev q : ℤ)-rank A ev (subface A ev q x.1).val =
      (rank A ev q : ℤ)-rank A ev (subface A ev q y.1).val+1
    omega
  · exact (nz (blockDiagonal'_apply_ne _ _ _ e)).elim

end Horizontal

section Quotient
open GJBase GJFaces GJFaceGeometry GJFaceFlags GJHorizontalFiber
open GJAnchorRetraction GJAnchorTensor GJAnchorLocalRetraction GJCoefficients GJAnchoredFibers
variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (a : Table A ev n) (tw : Fin 4 → ℕ)
local notation "F" => Coeff d
local notation "g" => localGrade A ev a tw

attribute [local instance] GJAnchorRetraction.localRetainedFinite GJAnchorRetraction.localRetainedDecide

theorem axis_exact (i : Fin 4) :
    Exact (localData A ev a tw i).retract (fun x => (g i x : ℤ)) := by
  have grade_bound (x : At A ev a tw i) : g i x ≤ 1 := by
    unfold localGrade
    split <;> decide
  let C := (localData A ev a tw i).retract
  have gg := (localData A ev a tw i).graded
  refine ⟨?_,?_,?_⟩
  · intro x y nz
    change C.d x y≠0 at nz
    have e : C.d=axisDiff A ev a tw i := (localData A ev a tw i).correct
    rw [e] at nz
    obtain ⟨u,v⟩ := GJDualAxis.output_grade A ev a tw i x y nz
    simp [u,v]
  · intro x y nz
    have lt := gg.hom x y nz
    have x1 := grade_bound x
    have y1 := grade_bound y
    change (g i x : ℤ)=(g i y : ℤ)+(-1)
    omega
  · intro x y nz
    have e := gg.base x y nz
    simp [e]

attribute [local instance] GJAnchorTensor.upperFT GJAnchorTensor.tensorFiberFT

theorem normal_exact :
    Exact (normal A ev a tw) (fun x => ((∑ i, g i (x i) : ℕ) : ℤ)) := by
  simpa only [Nat.cast_sum] using finite_exact (fun i => (localData A ev a tw i).retract)
    (fun i x => (g i x : ℤ)) (axis_exact A ev a tw)

variable (hn : 1 ≤ n) [Fintype (Table A ev n)]

theorem anchored_exact :
    Exact (onFiber A ev a hn tw) (fun x => (gradeOnFiber A ev a hn tw x : ℤ)) := by
  have E : Exact (pulled A ev a hn tw) (fun x => (gradeOnFiber A ev a hn tw x : ℤ)) :=
    permute_exact (GJAnchorTensor.chart A ev a hn tw) (Equiv.refl _) (normal_exact A ev a tw)
  have frame (inv : Bool) :
      HasDegree (matrixOf A ev a hn tw inv) (fun x => (gradeOnFiber A ev a hn tw x : ℤ))
        (fun x => (gradeOnFiber A ev a hn tw x : ℤ)) 0 := by
    intro x y nz
    have e := grade_eq_of_upper A ev a hn tw x y (matrix_support A ev a hn tw inv x y nz)
    simp [e]
  exact basisChange_exact (matrix_inverse A ev a hn tw).1 E (frame true) (frame false)

end Quotient
end
end MemoryProofs.GJLocalFlagDegree

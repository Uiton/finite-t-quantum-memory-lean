import MemoryProofs.GJMixedTensor
import MemoryProofs.GJAnchorLocalRetraction

namespace MemoryProofs.GJMixedLocal
open Matrix NumberField
open GJBase GJFaces GJFaceGeometry GJAnchoredFaces GJAnchoredBlocks GJRows GJCoefficients
open GJStalk GJMixedTensor GJAnchorFrames GJCubical CSSFlagContraction CSSFlagGeometry
open GJComplement
open GJAnchorLocalRetraction (shape_vertex shape_edge chosen_edge)
open GJAnchorTensor (FactorStep)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

universe u
variable {K : Type u} {I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ} (a : Table A ev n)
  (mode : I → Bool) (tw : I → ℕ) (i : I)

local notation "P" => GJActual.places A ev
local notation "X" => At A ev a mode tw i

def localGrade (f : X) : ℕ := if factorShape A ev i f.1.val=none then 0 else 1

section Pinned
variable (b : Bool) (hb : shape A ev a i=some b)
local notation "M" => basis (F:=fieldAt A i) (tw i) (some b) (mode i)
local notation "N" => Edges A ev a i b

attribute [local instance] GJAnchoredBlocks.neighborFinite

def fromVertex (x : M) : X :=
  ⟨_,cast (congrArg ((fun s => basis (F:=fieldAt A i) (tw i) s (mode i))) (shape_vertex A ev a i b hb).symm) x⟩

def fromEdge (w : N) : X :=
  ⟨_,cast (congrArg ((fun s => basis (F:=fieldAt A i) (tw i) s (mode i))) (shape_edge A ev a i b hb w).symm) ()⟩

def fromStandard : M ⊕ N ≃ X := by
  let e := Equiv.ofBijective (pinnedFactors A ev a i b hb) (pinned_bijective A ev a i b hb)
  let D := fun s : Option N => match s with | none => M | some _ => Unit
  let T := fun f : Factor A ev a i => (fun s => basis (F:=fieldAt A i) (tw i) s (mode i)) (factorShape A ev i f.val)
  let p : M ⊕ N ≃ Sigma D :=
    { toFun := fun x => match x with | .inl j => ⟨none,j⟩ | .inr w => ⟨some w,()⟩
      invFun := fun x => match x with | ⟨none,j⟩ => .inl j | ⟨some w,_⟩ => .inr w
      left_inv := by intro x; cases x <;> rfl
      right_inv := by rintro ⟨w,j⟩; cases w <;> rfl }
  let E (s : Option N) : D s ≃ T (e s) :=
    match s with
    | none => Equiv.cast (congrArg ((fun s => basis (F:=fieldAt A i) (tw i) s (mode i))) (shape_vertex A ev a i b hb).symm)
    | some w => Equiv.cast (congrArg ((fun s => basis (F:=fieldAt A i) (tw i) s (mode i))) (shape_edge A ev a i b hb w).symm)
  exact p.trans (Equiv.sigmaCongr e E)

theorem fromStandard_vertex (x : M) : fromStandard A ev a mode tw i b hb (.inl x) =
    fromVertex A ev a mode tw i b hb x := rfl

theorem fromStandard_edge (x : N) : fromStandard A ev a mode tw i b hb (.inr x) =
    fromEdge A ev a mode tw i b hb x := rfl

theorem vertex_grade (x : M) : localGrade A ev a mode tw i (fromVertex A ev a mode tw i b hb x)=1 := by
  unfold localGrade
  change (if factorShape A ev i (pinnedFactors A ev a i b hb none).val=none then 0 else 1)=1
  rw [shape_vertex]
  rfl

theorem edge_grade (x : N) : localGrade A ev a mode tw i (fromEdge A ev a mode tw i b hb x)=0 := by
  unfold localGrade
  change (if factorShape A ev i (pinnedFactors A ev a i b hb (some x)).val=none then 0 else 1)=0
  rw [shape_edge]
  rfl

theorem axis_matrix :
    (axisDiff A ev a mode tw i).submatrix (fromStandard A ev a mode tw i b hb) (fromStandard A ev a mode tw i b hb) =
      (GJMixedBlocks.contractionAt A ev tw a i b (mode i)).d := by
  rw [GJMixedBlocks.contractionAt_d]
  ext x y
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [Matrix.submatrix_apply,fromStandard_vertex,fromStandard_vertex,axis_value,if_neg]
      · rfl
      · intro H
        exact H.1 H.2
    | inr w =>
      rw [Matrix.submatrix_apply,fromStandard_vertex,fromStandard_edge,axis_value,if_pos]
      · unfold fromVertex fromEdge
        rw [← entry_cast A ev a mode tw _ _ (some b) none (shape_vertex A ev a i b hb) (shape_edge A ev a i b hb w) x ()]
        rw [normalized_vertex A ev a i _ b (shape_vertex A ev a i b hb),
          normalized_edge A ev a i _ b hb (shape_edge A ev a i b hb w),chosen_edge A ev a i b hb]
        rfl
      · exact ⟨fun h => Option.noConfusion ((shape_vertex A ev a i b hb).symm.trans h),
          shape_edge A ev a i b hb w⟩
  | inr w =>
    cases y with
    | inl y =>
      rw [Matrix.submatrix_apply,fromStandard_edge,fromStandard_vertex,axis_value,if_neg]
      · rfl
      · intro H
        exact H.1 (shape_edge A ev a i b hb w)
    | inr y =>
      rw [Matrix.submatrix_apply,fromStandard_edge,fromStandard_edge,axis_value,if_neg]
      · rfl
      · intro H
        exact H.1 (shape_edge A ev a i b hb w)

end Pinned

attribute [local instance] GJAnchoredBlocks.neighborFinite

/-- Each anchored direction carries its actual graded contraction.
An edge in the anchor itself contributes an unchanged scalar factor. -/

structure LocalData where
  retained : Type u
  finite : Fintype retained
  decidable : DecidableEq retained
  retract : @CSSFlagContraction.Data (Coeff d) (At A ev a mode tw i) retained _
    (atFinite A ev a mode tw i) (inferInstance : DecidableEq (At A ev a mode tw i)) finite decidable
  correct : retract.d=axisDiff A ev a mode tw i
  graded : @CSSFlagGeometry.Graded (Coeff d) (At A ev a mode tw i) retained _
    (atFinite A ev a mode tw i) (inferInstance : DecidableEq (At A ev a mode tw i)) finite decidable retract (localGrade A ev a mode tw i)

def localData : LocalData A ev a mode tw i := by
  by_cases hs : shape A ev a i=none
  · have h : Subsingleton (At A ev a mode tw i) := by
      refine ⟨?_⟩
      rintro ⟨f,u⟩ ⟨g,v⟩
      have eq : f=g := Subtype.ext ((fixed_edge A ev a i hs f).trans (fixed_edge A ev a i hs g).symm)
      subst g
      have z : factorShape A ev i f.val=none :=
        (congrArg (factorShape A ev i) (fixed_edge A ev a i hs f)).trans (factorShape_frame A ev i _ _)
      have S : Subsingleton (basis (F:=fieldAt A i) (tw i) (factorShape A ev i f.val) (mode i)) :=
        z.symm ▸ (inferInstance : Subsingleton Unit)
      exact congrArg (Sigma.mk f) (S.elim u v)
    have z : axisDiff A ev a mode tw i=0 := by
      ext x y
      rw [h.elim x y,axis_value]
      exact if_neg (fun p => p.1 p.2)
    have g : localGrade A ev a mode tw i=fun _ => 0 := by
      funext x
      have H := fixed_edge A ev a i hs x.1
      unfold localGrade
      rw [H,factorShape_frame]
      rfl
    refine ⟨At A ev a mode tw i,inferInstance,inferInstance,coefficients _ _,z.symm,?_⟩
    rw [g]
    exact coefficient_graded
  · let b := (Option.ne_none_iff_exists'.mp hs).choose
    have h : shape A ev a i=some b := (Option.ne_none_iff_exists'.mp hs).choose_spec
    let C := GJMixedBlocks.contractionAt A ev tw a i b (mode i)
    let e := fromStandard A ev a mode tw i b h
    let Ret := ULift.{u} (CSSAnchorSplit.KernelIndex (GJMixedBlocks.encoderAt A ev tw a i b (mode i))ᵀ ⊕ Empty)
    let x : Data (Coeff d) X Ret := permute C e.symm Equiv.ulift
    refine ⟨Ret,inferInstance,inferInstance,x,?_,?_⟩
    · change C.d.submatrix e.symm e.symm=_
      rw [← axis_matrix A ev a mode tw i b h]
      ext u v
      change axisDiff A ev a mode tw i (e (e.symm u)) (e (e.symm v))= _
      rw [e.apply_symm_apply,e.apply_symm_apply]
    · have hC := CSSFlagGeometry.vertical_grading (GJMixedBlocks.encoderAt A ev tw a i b (mode i))
        (GJMixedBlocks.encoderAt_injective A ev tw a i b (mode i))
      have h' := permute_graded C e.symm Equiv.ulift _ hC
      have eq : (Sum.elim (fun _ => 1) (fun _ => 0)) ∘ e.symm=localGrade A ev a mode tw i := by
        funext t
        obtain ⟨t,rfl⟩ := e.surjective t
        rw [Function.comp_apply,e.symm_apply_apply]
        cases t with
        | inl j => exact (vertex_grade A ev a mode tw i b h j).symm
        | inr w => exact (edge_grade A ev a mode tw i b h w).symm
      exact eq ▸ h'

end
end MemoryProofs.GJMixedLocal

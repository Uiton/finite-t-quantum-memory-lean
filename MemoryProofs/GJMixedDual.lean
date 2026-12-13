import MemoryProofs.GJMixedTransfer
import MemoryProofs.GJDualStalk

namespace MemoryProofs.GJMixedDual
open Matrix NumberField GJFaces GJFaceGeometry GJCoefficients GJAnchoredFibers CSSFlagGeometry
open GJMixedActual GJMixedRetraction GJMixedVertical GJMixedTransfer
open GJDualStalk (block_left block_right)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

section Quotient
variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

local notation "S" => StalkIndex A ev (n:=n) mode tw
local notation "F" => Coeff d
local notation "Q" => Table A ev n
local notation "X" => Fiber A ev S
local notation "B" => fun a : Q => Retained A ev a mode tw

attribute [local instance] GJAnchorTensor.upperFT GJMixedTensor.tensorFiberFT
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide

def star (a : Q) : Matrix (X a) (X a) F :=
  anchored A ev S a (GJMixedActual.boundary A ev mode tw)

def topGrade {a : Q} (x : X a) : ℕ := 4 - rank A ev x.1.val

/-- Intrinsic dual Tanner stalk on the actual star, in top-chamber
coordinates of the quotient. -/
def stalk (a : Q) : Submodule F (X a → F) :=
  CSSTopKernel.stalk (star A ev mode tw a) (topGrade A ev mode tw)

theorem graded_at (a : Q) :
    Graded (onFiber A ev a hn mode tw) (topGrade A ev mode tw) := by
  have g : gradeOnFiber A ev a hn mode tw=topGrade A ev mode tw :=
    funext (grade_formula A ev a hn mode tw)
  rw [← g]
  exact onFiber_graded A ev a hn mode tw

/-- The retained tensor basis identifies with the top kernel itself. -/
def basisAt (a : Q) : (Retained A ev a mode tw → F) ≃ₗ[F] stalk A ev mode tw a :=
  show (Retained A ev a mode tw → F) ≃ₗ[F]
      CSSTopKernel.stalk (anchored A ev S a (GJMixedActual.boundary A ev mode tw)) (topGrade A ev mode tw) from
    (onFiber_d A ev a hn mode tw) ▸ CSSTopKernel.coordinates (onFiber A ev a hn mode tw)
      (topGrade A ev mode tw) (graded_at A ev hn mode tw a)

def restrictFlag (b a : Q) : Matrix (X b) (X a) F :=
  (H A ev (n:=n) mode tw).submatrix (Sigma.mk b) (Sigma.mk a)

omit [Fintype (Table A ev n)] in
theorem restrict_entry (b a : Q) (x : X b) (y : X a) :
    restrictFlag A ev mode tw b a x y =
      if Step A ev a b ∧ forget A ev S x = forget A ev S y then 1 else 0 := by
  unfold restrictFlag H
  rw [Matrix.submatrix_apply,Matrix.submatrix_apply,GJHorizontal.horizontal_entry]
  by_cases h : Step A ev a b ∧ forget A ev S x = forget A ev S y
  · have t : Step A ev ((byAnchor A ev S).symm ⟨a,y⟩).val.1
        ((byAnchor A ev S).symm ⟨b,x⟩).val.1 ∧
        ((byAnchor A ev S).symm ⟨b,x⟩).val.2 = ((byAnchor A ev S).symm ⟨a,y⟩).val.2 := h
    rw [if_pos h,if_pos t]
  · have t : ¬ (Step A ev ((byAnchor A ev S).symm ⟨a,y⟩).val.1
        ((byAnchor A ev S).symm ⟨b,x⟩).val.1 ∧
        ((byAnchor A ev S).symm ⟨b,x⟩).val.2 = ((byAnchor A ev S).symm ⟨a,y⟩).val.2) := h
    rw [if_neg h,if_neg t]

omit [Fintype (Table A ev n)] in
theorem restrict_grade (b a : Q) (x : X b) (y : X a) (ne : restrictFlag A ev mode tw b a x y≠0) :
    topGrade A ev mode tw x=topGrade A ev mode tw y := by
  exact (horizontal_grade A ev mode tw ⟨b,x⟩ ⟨a,y⟩ ne).1

omit [Fintype (Table A ev n)] in
theorem restrict_nonincident (b a : Q) (h : ¬ Step A ev a b) :
    restrictFlag A ev mode tw b a = 0 := by
  ext x y
  rw [restrict_entry A ev mode tw,if_neg (fun e => h e.1),Matrix.zero_apply]

include hn in
theorem restriction_comm (b a : Q) :
    star A ev mode tw b * restrictFlag A ev mode tw b a = restrictFlag A ev mode tw b a * star A ev mode tw a := by
  have e := (horizontal_equations A ev hn mode tw).2
  change blockDiagonal' (fun a : Q => (onFiber A ev a hn mode tw).d) * H A ev mode tw =
    H A ev mode tw * blockDiagonal' (fun a : Q => (onFiber A ev a hn mode tw).d) at e
  have r := congrArg (fun M : Matrix (Space A ev (n:=n) mode tw) (Space A ev (n:=n) mode tw) F =>
    M.submatrix (Sigma.mk b) (Sigma.mk a)) e
  dsimp only at r
  rw [block_left,block_right,onFiber_d A ev b hn mode tw,onFiber_d A ev a hn mode tw] at r
  exact r

/-- Restriction on chamber labels, with the same descended weighted
boundary imposed on the source and the target. -/
def restriction (b a : Q) : stalk A ev mode tw a →ₗ[F] stalk A ev mode tw b :=
  CSSTopKernel.restrict (topGrade A ev mode tw) (star A ev mode tw a) (star A ev mode tw b)
    (topGrade A ev mode tw) (restrictFlag A ev mode tw b a) (restriction_comm A ev hn mode tw b a)
    (fun x y h g => (restrict_grade A ev mode tw b a x y h).trans g)

theorem restriction_apply (b a : Q) (v : stalk A ev mode tw a) :
    (restriction A ev hn mode tw b a v).val =
      restrictFlag A ev mode tw b a *ᵥ v.val := rfl

theorem b_block (b a : Q) :
    (dualMatrix A ev hn mode tw).submatrix (Sigma.mk b) (Sigma.mk a) =
      (onFiber A ev b hn mode tw).p * restrictFlag A ev mode tw b a * (onFiber A ev a hn mode tw).i := by
  change (blockDiagonal' (fun q : Q => (onFiber A ev q hn mode tw).p) *
    H A ev mode tw * blockDiagonal' (fun q : Q => (onFiber A ev q hn mode tw).i)).submatrix
      (Sigma.mk b) (Sigma.mk a) = _
  rw [block_right,block_left]
  rfl

theorem b_block_nonincident (b a : Q) (h : ¬ Step A ev a b) :
    (dualMatrix A ev hn mode tw).submatrix (Sigma.mk b) (Sigma.mk a) = 0 := by
  rw [b_block A ev hn mode tw,restrict_nonincident A ev mode tw b a h,Matrix.mul_zero,Matrix.zero_mul]


theorem basisAt_apply (a : Q) (v : Retained A ev a mode tw → F) :
    (basisAt A ev hn mode tw a v).val = (onFiber A ev a hn mode tw).i *ᵥ v :=
  CSSTopKernel.transported_apply _ _ _ _ (onFiber_d A ev a hn mode tw) v

theorem basisAt_symm (a : Q) (v : stalk A ev mode tw a) :
    (basisAt A ev hn mode tw a).symm v = (onFiber A ev a hn mode tw).p *ᵥ v.val :=
  CSSTopKernel.transported_symm _ _ _ _ (onFiber_d A ev a hn mode tw) v

omit [Fintype (Table A ev n)] in
theorem forget_injective (a : Q) : Function.Injective (forget A ev S (a:=a)) := by
  intro x y h
  apply (fiberSubtype A ev S a).injective
  exact Subtype.ext h

/-- For a codimension-one lower incidence, the dual restriction keeps
exactly the upper chamber labels incident to the target face. The
values remain in the common quotient frame. -/
theorem restriction_at_incidence (b a : Q) (e : Step A ev a b)
    (v : stalk A ev mode tw a) (x : X b) :
    (restriction A ev hn mode tw b a v).val x =
      v.val ⟨⟨x.1.val,below_trans A ev (step_below A ev e) x.1.property⟩,x.2⟩ := by
  let y : X a := ⟨⟨x.1.val,below_trans A ev (step_below A ev e) x.1.property⟩,x.2⟩
  rw [restriction_apply]
  change ∑ z, restrictFlag A ev mode tw b a x z*v.val z = v.val y
  rw [Finset.sum_eq_single y]
  · rw [restrict_entry A ev mode tw,if_pos ⟨e,rfl⟩,one_mul]
  · intro z _ hz
    rw [restrict_entry A ev mode tw,if_neg,zero_mul]
    intro w
    exact hz (forget_injective A ev mode tw a w.2.symm)
  · simp

theorem restriction_zero (b a : Q) (e : ¬ Step A ev a b)
    (v : stalk A ev mode tw a) : restriction A ev hn mode tw b a v = 0 := by
  apply Subtype.ext
  rw [restriction_apply,restrict_nonincident A ev mode tw b a e,zero_mulVec]
  rfl

theorem restriction_matrix (b a : Q) (v : Retained A ev a mode tw → F) :
    (basisAt A ev hn mode tw b).symm
      (restriction A ev hn mode tw b a (basisAt A ev hn mode tw a v)) =
      ((dualMatrix A ev hn mode tw).submatrix (Sigma.mk b) (Sigma.mk a)) *ᵥ v := by
  rw [basisAt_symm,restriction_apply,basisAt_apply,b_block,
    mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

/-- One simultaneous system of retained coordinates for the full
direct sum of the dual sheaf stalks. -/
def basisGlobal : (Base A ev (n:=n) mode tw → F) ≃ₗ[F] (∀ a : Q, stalk A ev mode tw a) where
  toFun v a := basisAt A ev hn mode tw a (fun x => v ⟨a,x⟩)
  invFun v x := (basisAt A ev hn mode tw x.1).symm (v x.1) x.2
  left_inv := by
    intro v
    funext x
    exact congrFun ((basisAt A ev hn mode tw x.1).symm_apply_apply _) x.2
  right_inv := by
    intro v
    funext a
    change basisAt A ev hn mode tw a ((basisAt A ev hn mode tw a).symm (v a))=v a
    exact (basisAt A ev hn mode tw a).apply_symm_apply _
  map_add' := by
    intro v w
    funext a
    exact map_add (basisAt A ev hn mode tw a) _ _
  map_smul' := by
    intro c v
    funext a
    exact map_smul (basisAt A ev hn mode tw a) _ _

/-- The dual-sheaf coboundary sums local restrictions over lower
codimension-one incidences. -/
def coboundary : (∀ a : Q, stalk A ev mode tw a) →ₗ[F] (∀ a : Q, stalk A ev mode tw a) where
  toFun v b := ∑ a, restriction A ev hn mode tw b a (v a)
  map_add' := by
    intro v w
    funext b
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    funext b
    simp only [RingHom.id_apply,Pi.smul_apply,map_smul,Finset.smul_sum]

theorem global_intertwines (v : Base A ev (n:=n) mode tw → F) :
    basisGlobal A ev hn mode tw (dualMatrix A ev hn mode tw *ᵥ v) =
      coboundary A ev hn mode tw (basisGlobal A ev hn mode tw v) := by
  funext b
  apply (basisAt A ev hn mode tw b).symm.injective
  change (basisAt A ev hn mode tw b).symm
    (basisAt A ev hn mode tw b (fun j => (dualMatrix A ev hn mode tw *ᵥ v) ⟨b,j⟩)) =
    (basisAt A ev hn mode tw b).symm
      (∑ a, restriction A ev hn mode tw b a (basisAt A ev hn mode tw a (fun j => v ⟨a,j⟩)))
  rw [LinearEquiv.symm_apply_apply,map_sum]
  funext j
  simp only [Finset.sum_apply,restriction_matrix,Matrix.mulVec, dotProduct,
    Fintype.sum_sigma,Matrix.submatrix_apply]

/-- Conjugacy as linear maps on the intrinsic chamber-coordinate
stalks. Both factors of the change of basis are constructed above. -/
theorem conjugacy :
    ((basisGlobal A ev hn mode tw).toLinearMap.comp (Matrix.toLin' (dualMatrix A ev hn mode tw))).comp
      (basisGlobal A ev hn mode tw).symm.toLinearMap = coboundary A ev hn mode tw := by
  apply LinearMap.ext
  intro v
  change basisGlobal A ev hn mode tw (dualMatrix A ev hn mode tw *ᵥ (basisGlobal A ev hn mode tw).symm v) = _
  rw [global_intertwines,(basisGlobal A ev hn mode tw).apply_symm_apply]

def chainDegree (a : Q) : ℕ := 4 - rank A ev a

theorem b_reverses_degree (b a : Q) (x : Retained A ev b mode tw) (y : Retained A ev a mode tw)
    (nz : dualMatrix A ev hn mode tw ⟨b,x⟩ ⟨a,y⟩ ≠ 0) :
    chainDegree A ev b + 1 = chainDegree A ev a := by
  have e : Step A ev a b := by
    by_contra ne
    exact nz (congrFun (congrFun (b_block_nonincident A ev hn mode tw b a ne) x) y)
  have h := rank_step A ev e
  have r : rank A ev b ≤ 4 := rank_bound A ev b
  unfold chainDegree
  omega



section CoordinateMatrices

variable {J : Type*} [Fintype J]

/-- Matrix conjugacy after choosing coordinates on the intrinsic
direct sum of the dual stalks. -/
theorem matrix_conjugacy (E : (∀ a : Q, stalk A ev mode tw a) ≃ₗ[F] (J → F)) :
    let T := (basisGlobal A ev hn mode tw).trans E
    LinearMap.toMatrix' T.toLinearMap * dualMatrix A ev hn mode tw *
      LinearMap.toMatrix' T.symm.toLinearMap =
      LinearMap.toMatrix' ((E.toLinearMap.comp (coboundary A ev hn mode tw)).comp E.symm.toLinearMap) := by
  intro T
  calc
    _ = LinearMap.toMatrix' ((T.toLinearMap.comp (Matrix.toLin' (dualMatrix A ev hn mode tw))).comp
          T.symm.toLinearMap) := by
      rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin']
    _ = _ := by
      apply congrArg LinearMap.toMatrix'
      apply LinearMap.ext
      intro v
      change E (basisGlobal A ev hn mode tw
        (dualMatrix A ev hn mode tw *ᵥ (basisGlobal A ev hn mode tw).symm (E.symm v))) =
        E (coboundary A ev hn mode tw (E.symm v))
      rw [global_intertwines,(basisGlobal A ev hn mode tw).apply_symm_apply]

end CoordinateMatrices

end Quotient
end
end MemoryProofs.GJMixedDual

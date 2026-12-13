import MemoryProofs.GJAnchoredBlocks
import MemoryProofs.GJHorizontalMaps

namespace MemoryProofs.GJAnchoredFibers
open Matrix NumberField
open GJBase GJActual GJFaces GJFaceGeometry GJHorizontal GJAnchoredFaces GJVerticalMatrix
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 140000

universe u w v
variable {K : Type u} {I : Type w} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (S : Table A ev n → Type v)

def Fiber (a : Table A ev n) : Type (max u w v) :=
  @Sigma (Upper A ev a) (fun q : Upper A ev a => S q.val)

def byAnchor : Flag A ev (n:=n) S ≃ (Σ a : Table A ev n, Fiber A ev S a) where
  toFun x := ⟨x.val.1,⟨⟨x.val.2.1,x.property⟩,x.val.2.2⟩⟩
  invFun x := ⟨(x.1,⟨x.2.1.val,x.2.2⟩),x.2.1.property⟩
  left_inv := by rintro ⟨⟨p,q,x⟩,hp⟩; rfl
  right_inv := by rintro ⟨p,⟨q,hq⟩,x⟩; rfl

def forget {a : Table A ev n} (x : Fiber A ev S a) : Sigma S :=
  ⟨x.1.val,x.2⟩

variable {F : Type*} [Field F]

def anchored (a : Table A ev n) (D : Matrix (Sigma S) (Sigma S) F) :
    Matrix (Fiber A ev S a) (Fiber A ev S a) F :=
  D.submatrix (forget A ev S) (forget A ev S)

theorem blockDiagonal_vertical (D : Matrix (Sigma S) (Sigma S) F) :
    (vertical A ev F D).submatrix (byAnchor A ev S).symm (byAnchor A ev S).symm =
      blockDiagonal' (fun a => anchored A ev S a D) := by
  ext x y
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  by_cases e : a=b
  · subst b
    rw [blockDiagonal'_apply_eq]
    change (if a=a then D (forget A ev S x) (forget A ev S y) else 0) = _
    rw [if_pos rfl]
    rfl
  · rw [blockDiagonal'_apply_ne _ _ _ e]
    exact if_neg e

def isOver (a : Table A ev n) (q : Sigma S) : Prop := Below A ev a q.1

def fiberSubtype (a : Table A ev n) : Fiber A ev S a ≃ {z : Sigma S // isOver A ev S a z} where
  toFun x := ⟨forget A ev S x,x.1.property⟩
  invFun x := ⟨⟨x.val.1,x.property⟩,x.val.2⟩
  left_inv := by rintro ⟨⟨q,h⟩,x⟩; rfl
  right_inv := by rintro ⟨⟨q,x⟩,h⟩; rfl

variable [Fintype (Table A ev n)] [∀ q, Fintype (S q)]

local instance fiberFinite (a : Table A ev n) : Fintype (Fiber A ev S a) :=
  Fintype.ofEquiv _ (fiberSubtype A ev S a).symm

theorem anchored_square (a : Table A ev n) (D : Matrix (Sigma S) (Sigma S) F)
    (d2 : D*D=0) (good : ∀ x y, D x y≠0 → Step A ev x.1 y.1) :
    anchored A ev S a D * anchored A ev S a D=0 := by
  let R := isOver A ev S a
  have h := CSSFlagGeometry.restrict_mul R D D
    (fun i j lo nz => below_trans A ev lo (step_below A ev (good i j nz)))
  have g : CSSFlagGeometry.restrictTo R D * CSSFlagGeometry.restrictTo R D=0 := by
    rw [h,d2]
    rfl
  let e := fiberSubtype A ev S a
  change (CSSFlagGeometry.restrictTo R D).submatrix e e *
      (CSSFlagGeometry.restrictTo R D).submatrix e e=0
  rw [submatrix_mul_equiv,g]
  rfl

section Actual

open GJRows GJTree GJCoefficients GJStalkBlocks
variable (tw : I → ℕ)

def actualFiber (hn : 1 ≤ n) (a : Table A ev n) :
    Fiber A ev (StalkIndex A ev tw) a ≃
      (∀ i, Choices (fieldAt A i) (tw i) (shape A ev a i)) := by
  let e := (anchorChart A ev (n:=n) hn a)
  let e' := Equiv.ofBijective (factorAt A ev a) (factorAt_bijective A ev a)
  let T (i : I) (f : Factor A ev a i) :=
    BasisIndex (F:=fieldAt A i) (tw i) (factorShape A ev i f.val)
  let P := fun q : Upper A ev a => StalkIndex A ev tw q.val
  change (Σ q : Upper A ev a, P q) ≃ _
  refine (Equiv.sigmaCongrLeft (β:=P) e).symm.trans ?_
  have transport (s : Lifted A ev a) : P (e s) ≃ ∀ i, T i ((e' s) i) :=
    Equiv.piCongrRight (fun i => Equiv.cast (congrArg (BasisIndex (F:=fieldAt A i) (tw i))
      (factor_triangle A ev a s i).symm))
  refine (Equiv.sigmaCongrRight transport).trans ?_
  let D := fun g : (∀ i, Factor A ev a i) => ∀ i, T i (g i)
  refine (Equiv.sigmaCongrLeft (β:=D) e').trans ?_
  let perm : (Σ g : (∀ i, Factor A ev a i), D g) ≃ (∀ i, Σ f : Factor A ev a i, T i f) :=
    { toFun := fun g i => ⟨g.1 i,g.2 i⟩
      invFun := fun p => ⟨fun i => (p i).1,fun i => (p i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact perm.trans (Equiv.piCongrRight (fun i => chartIndex A ev a i (t:=tw i)))

omit [Fintype (Table A ev n)] in
theorem actual_fiber_card (hn : 1 ≤ n) (a : Table A ev n) :
    Nat.card (Fiber A ev (StalkIndex A ev tw) a)=
      ∏ i, match shape A ev a i with
        | none => 1
        | some b => GJStalk.degree (Fintype.card (fieldAt A i)) (tw i) b+1+(2^d i+1) := by
  rw [Nat.card_congr (actualFiber A ev tw hn a),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  cases hs : shape A ev a i with
  | none =>
    change Nat.card PUnit=1
    exact Nat.card_unique
  | some b =>
    change Nat.card (GJStalk.Index (fieldAt A i) (tw i) b ⊕ Option (fieldAt A i))=_
    rw [Nat.card_eq_fintype_card, Fintype.card_sum,Fintype.card_fin,Fintype.card_option,residue_card]

end Actual

section ActualDifferential

open GJCoefficients
variable (tw : I → ℕ)

omit [Fintype (Table A ev n)] in
theorem actual_blocks [DecidableEq I] :
    let S := StalkIndex A ev (n:=n) tw
    let e := byAnchor A ev S
    (vertical A ev (Coeff d) (GJVerticalMatrix.boundary A ev (n:=n) tw)).submatrix e.symm e.symm =
      blockDiagonal' (fun a => anchored A ev S a (GJVerticalMatrix.boundary A ev tw)) :=
  blockDiagonal_vertical A ev _ (GJVerticalMatrix.boundary A ev tw)

theorem actual_fiber_square [DecidableEq I] (hn : 1 ≤ n) (a : Table A ev n) :
    let D := GJVerticalMatrix.boundary A ev (n:=n) tw
    let S := StalkIndex A ev (n:=n) tw
    anchored A ev S a D * anchored A ev S a D=0 :=
  anchored_square A ev _ a _ (boundary_square A ev tw hn) (boundary_support A ev tw)

end ActualDifferential

section Entries

open GJCoefficients GJAnchoredBlocks
variable [DecidableEq I] (tw : I → ℕ)

omit [DecidableEq I] [Fintype (Table A ev n)] in
theorem actual_entry (hn : 1 ≤ n) (a : Table A ev n)
    (p q : Fiber A ev (StalkIndex A ev tw) a) :
    anchored A ev (StalkIndex A ev tw) a (GJVerticalMatrix.boundary A ev tw) p q =
      if Step A ev p.1.val q.1.val then (pulledBlock A ev tw a p.1 q.1)ᵀ p.2 q.2 else 0 := by
  change GJVerticalMatrix.coboundary A ev tw ⟨q.1.val,q.2⟩ ⟨p.1.val,p.2⟩=_
  unfold GJVerticalMatrix.coboundary
  by_cases h : Step A ev p.1.val q.1.val
  · simp only [dif_pos h,if_pos h,Matrix.transpose_apply]
    rw [restriction_at_anchor A ev hn tw a p.1 q.1 (step_below A ev h)]
  · rw [dif_neg h,if_neg h]

end Entries

end
end MemoryProofs.GJAnchoredFibers

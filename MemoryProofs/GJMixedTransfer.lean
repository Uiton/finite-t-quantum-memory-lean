import MemoryProofs.GJMixedVertical

namespace MemoryProofs.GJMixedTransfer
open NumberField Matrix
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 155000

section Quotient

open GJFaces GJHorizontal GJMixedActual GJAnchoredFibers GJCoefficients
open GJComplement
attribute [local instance] GJFlagRetraction.coordsFintype GJFlagRetraction.coordsDecidableEq
  GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJAnchorTensor.upperFT GJMixedTensor.tensorFiberFT
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ)
variable [Fintype (Table A ev n)]

local notation "S" => StalkIndex A ev (n:=n) mode tw
local notation "F" => Coeff d
local notation "α" => GJFlagRetraction.Coords A ev S
local notation "β" => GJMixedVertical.Space A ev (n:=n) mode tw

local instance localIndexNonempty (q : Table A ev n) (i : Fin 4) :
    Nonempty (LocalIndex A ev mode tw q i) := by
  unfold LocalIndex basis
  cases GJFaceGeometry.shape A ev q i
  · exact ⟨()⟩
  · exact ⟨0⟩

local instance coordsNonempty : Nonempty α := by
  obtain ⟨q⟩ := GJVerticalMatrix.has_face A ev n
  exact ⟨⟨q,fun _ => none,fun i => Classical.choice (localIndexNonempty A ev mode tw q i)⟩⟩

theorem horizontal_induced (hn : 1 ≤ n) :
    let x := GJFlagRetraction.contraction A ev S F
    let V := GJFlagRetraction.verticalChart A ev S F (boundary A ev mode tw)
    let b := x.p*V*x.i
    let W := ∑ j ∈ Finset.range (Fintype.card (Fin 4)+1), (V*x.h)^j
    let D := x.d+V
    b*b=0 ∧ (x.p*W)*x.i=1 ∧ D*x.i=x.i*b ∧ (x.p*W)*D=b*(x.p*W) ∧
      D*(x.h*W)+(x.h*W)*D=1+x.i*(x.p*W) :=
  GJFlagRetraction.induced A ev S F _ (boundary_square A ev mode tw hn)
    (boundary_support A ev mode tw)

def physical :
    Matrix (GJFlagRetraction.Retained A ev S) (GJFlagRetraction.Retained A ev S) F :=
  (boundary A ev mode tw).submatrix
    (GJHorizontalMaps.retainedEquiv A ev S) (GJHorizontalMaps.retainedEquiv A ev S)

theorem physical_boundary :
    let x := GJFlagRetraction.contraction A ev S F
    let V := GJFlagRetraction.verticalChart A ev S F (boundary A ev mode tw)
    x.p*V*x.i=physical A ev (n:=n) mode tw :=
  GJHorizontalMaps.induced_eq A ev S _ (boundary_support A ev mode tw)

include hn in
theorem physical_square :
    physical A ev (n:=n) mode tw * physical A ev mode tw=0 := by
  unfold physical
  rw [Matrix.submatrix_mul_equiv,boundary_square A ev mode tw hn]
  rfl

def dualMatrix : Matrix (GJMixedVertical.Base A ev (n:=n) mode tw)
    (GJMixedVertical.Base A ev (n:=n) mode tw) F :=
  let y := GJMixedVertical.vContract A ev hn mode tw
  y.p * GJMixedVertical.H A ev mode tw * y.i

/-- The two contractions are based on different charts of the same flags. -/
def toUpper : β ≃ α :=
  (byAnchor A ev S).symm.trans (GJFlagRetraction.flags A ev S).symm

omit [Fintype (Table A ev n)] in
theorem toUpper_flag (x : β) :
    GJFlagRetraction.flags A ev S (toUpper A ev mode tw x) = (byAnchor A ev S).symm x :=
  (GJFlagRetraction.flags A ev S).apply_symm_apply _

theorem same_total :
    let x := GJFlagRetraction.contraction A ev S F
    let V := GJFlagRetraction.verticalChart A ev S F (boundary A ev mode tw)
    let y := GJMixedVertical.vContract A ev hn mode tw
    let H := GJMixedVertical.H A ev (n:=n) mode tw
    (x.d+V).submatrix (toUpper A ev mode tw) (toUpper A ev mode tw) = y.d+H := by
  dsimp only
  rw [GJFlagRetraction.differential A ev S F,GJMixedVertical.vContract_d A ev hn mode tw]
  apply Matrix.ext
  intro a b
  simp only [submatrix_add,add_apply,submatrix_apply,GJMixedVertical.H,
    GJMixedVertical.QBoundary,GJFlagRetraction.verticalChart,toUpper_flag]
  exact add_comm _ _

/-- Transfer on the two retained bases via the actual flag differential. -/
theorem dual_square : dualMatrix A ev hn mode tw * dualMatrix A ev hn mode tw=0 := by
  let e := toUpper A ev (n:=n) mode tw
  letI : Nonempty β := Nonempty.map e.symm (inferInstance : Nonempty α)
  exact (GJMixedVertical.induced A ev hn mode tw).1

theorem actual_pair :
    let x := GJFlagRetraction.contraction A ev S F
    let V := GJFlagRetraction.verticalChart A ev S F (boundary A ev mode tw)
    let y := GJMixedVertical.vContract A ev hn mode tw
    let H := GJMixedVertical.H A ev (n:=n) mode tw
    let X := ∑ j ∈ Finset.range 5, (V*x.h)^j
    let Y := ∑ j ∈ Finset.range 5, (H*y.h)^j
    let a := x.p*V*x.i
    let b := y.p*H*y.i
    let e := toUpper A ev mode tw
    let ea := Equiv.refl (GJFlagRetraction.Retained A ev S)
    let iA := x.i.submatrix e ea
    let pA := (x.p*X).submatrix ea e
    let hA := (x.h*X).submatrix e e
    let pB := y.p*Y
    let f := pB*iA
    let g := pA*y.i
    let h := pA*(y.h*Y)*iA
    let k := pB*hA*y.i
    b*f=f*a ∧ a*g=g*b ∧ a*h+h*a=1+g*f ∧ b*k+k*b=1+f*g := by
  intro x V y H X Y a b e ea iA pA hA pB f g h k
  let D := y.d+H
  have T : (x.d+V).submatrix e e = D := same_total A ev hn mode tw
  letI : Nonempty β := Nonempty.map e.symm (inferInstance : Nonempty α)
  obtain ⟨_,rB,uB,lB,hB⟩ := GJMixedVertical.induced A ev hn mode tw
  obtain ⟨_,rA,uA,lA,hA'⟩ := horizontal_induced A ev mode tw hn
  simp only [Fintype.card_fin] at rA lA hA'
  exact GJFlagTransfer.transfer_reindexed D a b y.i pB (y.h*Y) e (x.d+V) T x.i (x.p*X) (x.h*X)
    rA lA.symm uA hA' rB lB.symm uB hB

end Quotient
end
end MemoryProofs.GJMixedTransfer

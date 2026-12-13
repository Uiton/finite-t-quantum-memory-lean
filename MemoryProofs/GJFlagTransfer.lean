import MemoryProofs.GJVerticalRetraction

namespace MemoryProofs.GJFlagTransfer
open NumberField Matrix
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

section Pair

variable {M A B : Type*} [Fintype M] [Fintype A] [Fintype B]
  [DecidableEq M] [DecidableEq A] [DecidableEq B]
  {F : Type*} [Field F]
  (D : Matrix M M F) (dA : Matrix A A F) (dB : Matrix B B F)
  (iA : Matrix M A F) (pA : Matrix A M F) (hA : Matrix M M F)
  (iB : Matrix M B F) (pB : Matrix B M F) (hB : Matrix M M F)

theorem transfer_pair
    (rA : pA*iA=1) (lA : dA*pA=pA*D) (uA : D*iA=iA*dA)
    (hA' : D*hA+hA*D=1+iA*pA)
    (rB : pB*iB=1) (lB : dB*pB=pB*D) (uB : D*iB=iB*dB)
    (hB' : D*hB+hB*D=1+iB*pB) :
    let f := pB*iA
    let g := pA*iB
    let h := pA*hB*iA
    let k := pB*hA*iB
    dB*f=f*dA ∧ dA*g=g*dB ∧
      dA*h+h*dA=1+g*f ∧ dB*k+k*dB=1+f*g := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,lB,Matrix.mul_assoc,uA,Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,lA,Matrix.mul_assoc,uB,Matrix.mul_assoc]
  · exact CSSFinitePerturbation.transfer_flag_homotopy D dA iA pA iB pB hB lA uA rA hB'
  · exact CSSFinitePerturbation.transfer_flag_homotopy D dB iB pB iA pA hA lB uB rB hA'


/-- Reindex the total complex of the first retraction onto that of the second. -/
theorem transfer_reindexed {N : Type*} [Fintype N] [DecidableEq N]
    (E : M ≃ N) (D' : Matrix N N F) (T : D'.submatrix E E = D)
    (I' : Matrix N A F) (P' : Matrix A N F) (J' : Matrix N N F)
    (rA : P'*I'=1) (lA : dA*P'=P'*D') (uA : D'*I'=I'*dA)
    (hA' : D'*J'+J'*D'=1+I'*P')
    (rB : pB*iB=1) (lB : dB*pB=pB*D) (uB : D*iB=iB*dB)
    (hB' : D*hB+hB*D=1+iB*pB) :
    let ea := Equiv.refl A
    let I := I'.submatrix E ea
    let P := P'.submatrix ea E
    let J := J'.submatrix E E
    let f := pB*I
    let g := P*iB
    let h := P*hB*I
    let k := pB*J*iB
    dB*f=f*dA ∧ dA*g=g*dB ∧
      dA*h+h*dA=1+g*f ∧ dB*k+k*dB=1+f*g := by
  intro ea I P J f g h k
  have same (a : Matrix A A F) : a.submatrix ea ea = a := rfl
  have r : P*I=1 := by
    change P'.submatrix ea E * I'.submatrix E ea=1
    rw [submatrix_mul_equiv,rA,submatrix_one_equiv]
  have u : D*I=I*dA := by
    have e := congrArg (fun x : Matrix N A F => x.submatrix E ea) uA
    change (D'*I').submatrix E ea = (I'*dA).submatrix E ea at e
    rw [← submatrix_mul_equiv _ _ E E ea,T,← submatrix_mul_equiv _ _ E ea ea,same] at e
    exact e
  have l : dA*P=P*D := by
    have e := congrArg (fun x : Matrix A N F => x.submatrix ea E) lA
    change (dA*P').submatrix ea E = (P'*D').submatrix ea E at e
    rw [← submatrix_mul_equiv _ _ ea ea E,same,← submatrix_mul_equiv _ _ ea E E,T] at e
    exact e
  have j : D*J+J*D=1+I*P := by
    change D * J'.submatrix E E + J'.submatrix E E * D =
      1 + I'.submatrix E ea * P'.submatrix ea E
    rw [← T,submatrix_mul_equiv,submatrix_mul_equiv,submatrix_mul_equiv]
    have eq := congrArg (fun x : Matrix N N F => x.submatrix E E) hA'
    change (D'*J'+J'*D').submatrix E E = (1+I'*P').submatrix E E at eq
    change (D'*J').submatrix E E+(J'*D').submatrix E E =
      (1 : Matrix N N F).submatrix E E+(I'*P').submatrix E E at eq
    rw [submatrix_one_equiv] at eq
    exact eq
  exact transfer_pair D dA dB I P J iB pB hB r l u j rB lB uB hB'

end Pair

section Quotient

open GJFaces GJHorizontal GJVerticalMatrix GJAnchoredFibers GJCoefficients
attribute [local instance] GJFlagRetraction.coordsFintype GJFlagRetraction.coordsDecidableEq
  GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJAnchorTensor.upperFT GJAnchorTensor.tensorFiberFT
  GJAnchorRetraction.localRetainedFinite GJAnchorRetraction.localRetainedDecide

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (tw : Fin 4 → ℕ)
variable [Fintype (Table A ev n)]

local notation "S" => StalkIndex A ev (n:=n) tw
local notation "F" => Coeff d
local notation "α" => GJFlagRetraction.Coords A ev S
local notation "β" => GJVerticalRetraction.Space A ev (n:=n) tw

/-- The two contractions are based on different charts of the same flags. -/
def toUpper : β ≃ α :=
  (byAnchor A ev S).symm.trans (GJFlagRetraction.flags A ev S).symm

omit [Fintype (Table A ev n)] in
theorem toUpper_flag (x : β) :
    GJFlagRetraction.flags A ev S (toUpper A ev tw x) = (byAnchor A ev S).symm x :=
  (GJFlagRetraction.flags A ev S).apply_symm_apply _

theorem same_total :
    let x := GJFlagRetraction.contraction A ev S F
    let V := GJFlagRetraction.verticalChart A ev S F (boundary A ev tw)
    let y := GJVerticalRetraction.vContract A ev hn tw
    let H := GJVerticalRetraction.H A ev (n:=n) tw
    (x.d+V).submatrix (toUpper A ev tw) (toUpper A ev tw) = y.d+H := by
  dsimp only
  rw [GJFlagRetraction.differential A ev S F,GJVerticalRetraction.vContract_d A ev hn tw]
  apply Matrix.ext
  intro a b
  simp only [submatrix_add,add_apply,submatrix_apply,GJVerticalRetraction.H,
    GJVerticalRetraction.QBoundary,GJFlagRetraction.verticalChart,toUpper_flag]
  exact add_comm _ _

/-- Transfer on the two retained bases via the actual flag differential. -/
theorem actual_pair :
    let x := GJFlagRetraction.contraction A ev S F
    let V := GJFlagRetraction.verticalChart A ev S F (boundary A ev tw)
    let y := GJVerticalRetraction.vContract A ev hn tw
    let H := GJVerticalRetraction.H A ev (n:=n) tw
    let X := ∑ j ∈ Finset.range 5, (V*x.h)^j
    let Y := ∑ j ∈ Finset.range 5, (H*y.h)^j
    let a := x.p*V*x.i
    let b := y.p*H*y.i
    let e := toUpper A ev tw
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
  have T : (x.d+V).submatrix e e = D := same_total A ev hn tw
  letI : Nonempty β := Nonempty.map e.symm (inferInstance : Nonempty α)
  obtain ⟨_,rB,uB,lB,hB⟩ := GJVerticalRetraction.induced A ev hn tw
  obtain ⟨_,rA,uA,lA,hA'⟩ := GJVerticalMatrix.actual_induced A ev tw hn
  simp only [Fintype.card_fin] at rA lA hA'
  exact transfer_reindexed D a b y.i pB (y.h*Y) e (x.d+V) T x.i (x.p*X) (x.h*X)
    rA lA.symm uA hA' rB lB.symm uB hB

end Quotient
end
end MemoryProofs.GJFlagTransfer

import MemoryProofs.GJMixedRetraction
import MemoryProofs.GJFlagTransfer

namespace MemoryProofs.GJMixedVertical
open NumberField Matrix
open GJBase GJFaces GJFaceGeometry GJMixedTensor GJAnchoredFibers GJAnchoredFaces
open GJMixedActual GJCoefficients GJMixedRetraction GJHorizontal
open GJAnchorTensor (upperFT)
open CSSFlagContraction CSSFlagGeometry GJCubical
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 140000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ)

local notation "S" => StalkIndex A ev mode tw
local notation "F" => Coeff d

attribute [local instance] GJAnchorTensor.upperFT GJMixedTensor.tensorFiberFT
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide

abbrev Space := Σ a : Table A ev n, Fiber A ev S a
abbrev Base := Σ a : Table A ev n, Retained A ev a mode tw

def lowerRank (x : Space A ev (n:=n) mode tw) : ℕ := rank A ev x.1

def grade (x : Space A ev (n:=n) mode tw) : ℕ := 4-rank A ev x.2.1.val

variable [Fintype (Table A ev n)]

def vContract := assemble (fun a : Table A ev n => onFiber A ev a hn mode tw)

def QBoundary := GJMixedActual.boundary A ev (n:=n) mode tw

def H : Matrix (Space A ev (n:=n) mode tw) (Space A ev (n:=n) mode tw) F :=
  (horizontal A ev F).submatrix (byAnchor A ev S).symm (byAnchor A ev S).symm

theorem vContract_d :
    (vContract A ev hn mode tw).d =
      (vertical A ev F (QBoundary A ev (n:=n) mode tw)).submatrix (byAnchor A ev S).symm (byAnchor A ev S).symm := by
  rw [GJAnchoredFibers.blockDiagonal_vertical A ev S (QBoundary A ev (n:=n) mode tw)]
  change blockDiagonal' (fun a : Table A ev n => (onFiber A ev a hn mode tw).d)=_
  simp only [onFiber_d,QBoundary]

theorem homology_grade (x y : Space A ev (n:=n) mode tw) (nz : (vContract A ev hn mode tw).h x y≠0) :
    grade A ev mode tw x<grade A ev mode tw y ∧ lowerRank A ev mode tw x=lowerRank A ev mode tw y := by
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  change blockDiagonal' (fun a : Table A ev n => (onFiber A ev a hn mode tw).h) ⟨a,x⟩ ⟨b,y⟩≠0 at nz
  by_cases e : a=b
  · subst b
    rw [blockDiagonal'_apply_eq] at nz
    have H := (onFiber_graded A ev a hn mode tw).hom x y nz
    rw [grade_formula A ev a hn mode tw,grade_formula A ev a hn mode tw] at H
    exact ⟨H,rfl⟩
  · exact (nz (blockDiagonal'_apply_ne _ _ _ e)).elim

theorem base_grade (x : Space A ev (n:=n) mode tw) (y : Base A ev (n:=n) mode tw)
    (nz : (vContract A ev hn mode tw).i x y≠0) :
    grade A ev mode tw x=0 := by
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  change blockDiagonal' (fun a : Table A ev n => (onFiber A ev a hn mode tw).i) ⟨a,x⟩ ⟨b,y⟩≠0 at nz
  by_cases e : a=b
  · subst b
    rw [blockDiagonal'_apply_eq] at nz
    exact (grade_formula A ev a hn mode tw x).symm.trans ((onFiber_graded A ev a hn mode tw).base x y nz)
  · exact (nz (blockDiagonal'_apply_ne _ _ _ e)).elim

omit [Fintype (Table A ev n)] in
theorem horizontal_grade (x y : Space A ev (n:=n) mode tw) (nz : H A ev mode tw x y≠0) :
    grade A ev mode tw x=grade A ev mode tw y ∧ lowerRank A ev mode tw x=lowerRank A ev mode tw y+1 := by
  let e := (byAnchor A ev (n:=n) S).symm
  obtain ⟨h,l⟩ := horizontal_preserves_upper A ev F (e x) (e y) nz
  exact ⟨congrArg (fun v : Sigma S => 4-rank A ev v.1) h,l⟩

theorem horizontal_equations :
    H A ev (n:=n) mode tw * H A ev mode tw=0 ∧
      (vContract A ev hn mode tw).d * H A ev mode tw=H A ev mode tw * (vContract A ev hn mode tw).d := by
  obtain ⟨hh,_,hv⟩ := flag_equations A ev F (QBoundary A ev (n:=n) mode tw)
    (boundary_square A ev mode tw hn) (boundary_support A ev mode tw)
  rw [vContract_d A ev hn mode tw]
  unfold H
  constructor
  · rw [submatrix_mul_equiv,hh]
    rfl
  · rw [submatrix_mul_equiv,submatrix_mul_equiv,hv]

theorem induced [Nonempty (Space A ev (n:=n) mode tw)] :
    let x := vContract A ev hn mode tw
    let δ := H A ev (n:=n) mode tw
    let b := x.p*δ*x.i
    let W := ∑ j ∈ Finset.range 5,(δ*x.h)^j
    let p := x.p*W
    let J := x.h*W
    let D := x.d+δ
    b*b=0 ∧ p*x.i=1 ∧ D*x.i=x.i*b ∧ p*D=b*p ∧ D*J+J*D=1+x.i*p := by
  have eq := horizontal_equations A ev hn mode tw
  refine CSSFlagGeometry.induced (vContract A ev hn mode tw) (H A ev mode tw) eq.1 eq.2
    (grade A ev mode tw) (fun x => 4-lowerRank A ev mode tw x) 4 (fun _ => Nat.sub_le _ _) ?_ ?_ (base_grade A ev hn mode tw)
  · intro x y nz
    obtain ⟨g,r⟩ := horizontal_grade A ev mode tw x y nz
    have hx : lowerRank A ev mode tw x≤4 := rank_bound A ev x.1
    exact ⟨g,by
      change 4-lowerRank A ev mode tw x<4-lowerRank A ev mode tw y
      omega⟩
  · intro x y nz
    obtain ⟨g,r⟩ := homology_grade A ev hn mode tw x y nz
    exact ⟨g,by simpa only using congrArg (fun k : ℕ => 4-k) r⟩

end
end MemoryProofs.GJMixedVertical

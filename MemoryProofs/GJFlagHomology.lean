import MemoryProofs.GJDualStalk
import MemoryProofs.CSSFlagHomology

namespace MemoryProofs.GJFlagHomology
open NumberField Matrix
open GJFaces GJVerticalMatrix GJVerticalRetraction GJDualStalk GJCoefficients
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

local notation "S" => StalkIndex A ev (n:=n) tw
local notation "F" => Coeff d
local notation "Q" => Table A ev n

attribute [local instance] GJFlagRetraction.coordsFintype GJFlagRetraction.coordsDecidableEq
  GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJAnchorTensor.upperFT GJAnchorTensor.tensorFiberFT
  GJAnchorRetraction.localRetainedFinite GJAnchorRetraction.localRetainedDecide

def physical :
    Matrix (GJFlagRetraction.Retained A ev S) (GJFlagRetraction.Retained A ev S) F :=
  (GJVerticalMatrix.boundary A ev tw).submatrix
    (GJHorizontalMaps.retainedEquiv A ev S) (GJHorizontalMaps.retainedEquiv A ev S)

include hn in
theorem physical_square : physical A ev (n:=n) tw * physical A ev tw=0 := by
  unfold physical
  rw [submatrix_mul_equiv,boundary_square A ev tw hn]
  rfl

theorem b_square : bMatrix A ev (n:=n) hn tw * bMatrix A ev hn tw=0 := by
  let e := GJFlagTransfer.toUpper A ev (n:=n) tw
  letI : Nonempty (Space A ev (n:=n) tw) := Nonempty.map e.symm
    (inferInstance : Nonempty (GJFlagRetraction.Coords A ev S))
  exact (GJVerticalRetraction.induced A ev hn tw).1

theorem operator_square {J : Type*} [Fintype J] {D : Matrix J J F} (h : D*D=0) :
    (Matrix.toLin' D).comp (Matrix.toLin' D)=0 := by rw [← Matrix.toLin'_mul,h,map_zero]

theorem coboundary_square :
    (coboundary A ev (n:=n) hn tw).comp (coboundary A ev hn tw)=0 := by
  apply LinearMap.ext
  intro z
  let T := basisGlobal A ev hn tw
  obtain ⟨v,rfl⟩ := T.surjective z
  change coboundary A ev hn tw (coboundary A ev hn tw (T v))=0
  rw [← global_intertwines A ev hn tw,← global_intertwines A ev hn tw,
    Matrix.mulVec_mulVec,b_square A ev hn tw,Matrix.zero_mulVec,map_zero]

/-- The actual two flag transfers induce inverse isomorphisms on
the total cycle quotients. The target uses the intrinsic dual sheaf. -/
def actualHomology :
    CSSFlagHomology.Homology (Matrix.toLin' (physical A ev (n:=n) tw))
      (operator_square (physical_square A ev hn tw)) ≃ₗ[F]
    CSSFlagHomology.Homology (coboundary A ev hn tw) (coboundary_square A ev hn tw) := by
  let x := GJFlagRetraction.contraction A ev S F
  let V := GJFlagRetraction.verticalChart A ev S F (GJVerticalMatrix.boundary A ev tw)
  let y := vContract A ev hn tw
  let H₀ := H A ev (n:=n) tw
  let X₀ := ∑ j ∈ Finset.range 5, (V*x.h)^j
  let Y₀ := ∑ j ∈ Finset.range 5, (H₀*y.h)^j
  let e := GJFlagTransfer.toUpper A ev (n:=n) tw
  let ea := Equiv.refl (GJFlagRetraction.Retained A ev S)
  let iA := x.i.submatrix e ea
  let pA := (x.p*X₀).submatrix ea e
  let hA := (x.h*X₀).submatrix e e
  let pB := y.p*Y₀
  let f := pB*iA
  let g := pA*y.i
  let h := pA*(y.h*Y₀)*iA
  let k := pB*hA*y.i
  let dA := Matrix.toLin' (physical A ev (n:=n) tw)
  let dB := Matrix.toLin' (bMatrix A ev hn tw)
  have a : x.p*V*x.i=physical A ev tw := GJHorizontalMaps.physical_boundary A ev tw
  have T₀ := GJFlagTransfer.actual_pair A ev hn tw
  change bMatrix A ev hn tw*f=f*(x.p*V*x.i) ∧ (x.p*V*x.i)*g=g*bMatrix A ev hn tw ∧
    (x.p*V*x.i)*h+h*(x.p*V*x.i)=1+g*f ∧ bMatrix A ev hn tw*k+k*bMatrix A ev hn tw=1+f*g at T₀
  rw [a] at T₀
  obtain ⟨fc,gc,hh,kk⟩ := T₀
  let first := CSSFlagHomology.equivalence dA (operator_square (physical_square A ev hn tw))
    dB (operator_square (b_square A ev hn tw)) (Matrix.toLin' f) (Matrix.toLin' g)
    (by rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,fc])
    (by rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,gc])
    (Matrix.toLin' h) (Matrix.toLin' k)
    (by rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,← map_add,hh,map_add,Matrix.toLin'_one,
      Matrix.toLin'_mul])
    (by rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,← map_add,kk,map_add,Matrix.toLin'_one,
      Matrix.toLin'_mul])
  let second := CSSFlagHomology.transport dB (operator_square (b_square A ev hn tw))
    (coboundary A ev hn tw) (coboundary_square A ev hn tw) (basisGlobal A ev hn tw) (by
      apply LinearMap.ext
      intro z
      exact (global_intertwines A ev hn tw z).symm)
  exact first.trans second

end
end MemoryProofs.GJFlagHomology

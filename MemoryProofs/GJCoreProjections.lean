import MemoryProofs.GJCharacterFamily

namespace MemoryProofs.GJCoreProjections
open NumberField GJFaces GJCoefficients GJPhysicalCylinder GJPhysicalCone GJPhysicalSupport
open GJMixedDegree GJMixedHomology CSSDegreeHomology CSSMatrixSupport CSSBlockSupport
open Matrix LinearMap CSSQuotientChecks
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local notation "𝔽" => Coeff d
local notation "𝔹" => ZMod 2
local notation "l" => Bit (d:=d)
local notation "aI" => AI A ev (n:=n) mode tw
local notation "bI" => BI A ev (n:=n) mode tw
local notation "Q" => LayerAt A ev (n:=n) mode tw
local notation "p₁" => P1 A ev (n:=n) mode tw
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "p₃" => P3 A ev (n:=n) mode tw
local notation "S₂" => GJPhysicalUpward.Split A ev (n:=n) mode tw 2
local notation "aG" => aGrade A ev (n:=n) mode tw
local notation "bG" => bGrade A ev (n:=n) mode tw
local notation "aD" => GJMixedTransfer.physical A ev (n:=n) mode tw
local notation "bD" => GJMixedTransfer.dualMatrix A ev hn mode tw

def bBoundary (j : ℤ) : Matrix (bI (j-1)) (bI j) 𝔽 := slice bD bG bG (j-1) j
def aBoundary (j : ℤ) : Matrix (aI (j-1)) (aI j) 𝔽 := slice aD aG aG (j-1) j

def minusCore : Matrix (bI 2) p₂ 𝔽 :=
  fromCols (slice (forward A ev hn mode tw) bG aG 2 2) (fromCols 1 (fromCols 0 0))

def plusCore : Matrix (aI 2) p₂ 𝔽 :=
  fromCols 1 (0 : Matrix (aI 2) (Q 2 ⊕ Q 4) 𝔽) * (toPhysical A ev hn mode tw)ᵀ

theorem minus_core_support : Bound (minusCore A ev hn mode tw) (1+mapCap d) := by
  have f := (source_bounds A ev hn mode tw).2.2.1
  exact Bound.mono (M:=minusCore A ev hn mode tw)
    (cols (slice_bound _ f bG aG 2 2) (cols Bound.one (cols Bound.zero Bound.zero))) (by omega)

theorem plus_core_support : Bound (plusCore A ev hn mode tw) (2+2*mapCap d) := by
  have h := (cols (Bound.one (F:=𝔽) (X:=aI 2)) (Bound.zero (Y:=Q 2 ⊕ Q 4))).mul
    (transpose_bound _ (toPhysical_support A ev hn mode tw))
  simpa only [add_zero,one_mul] using (h : Bound (plusCore A ev hn mode tw) _)

theorem minus_core_action (x : p₂ → 𝔽) :
    minusCore A ev hn mode tw *ᵥ x =
      ((coords2 A ev mode tw x).2.1 + (transfer2 A ev hn mode tw).mid (coords2 A ev mode tw x).1) := by
  unfold minusCore
  simp only [cols_action,one_mulVec,zero_mulVec,add_zero,zero_add]
  exact add_comm _ _

theorem plus_core_action (x : p₂ → 𝔽) :
    plusCore A ev hn mode tw *ᵥ x =
      ((GJPhysicalUpward.productTags A ev (n:=n) mode tw 2)
        (GJPhysicalUpward.covectorCoordinates A ev hn mode tw x)).1 := by
  unfold plusCore
  rw [← mulVec_mulVec]
  have c : (toPhysical A ev hn mode tw)ᵀ *ᵥ x=GJPhysicalUpward.covectorCoordinates A ev hn mode tw x := by
    rw [GJPhysicalUpward.covectorCoordinates,toPhysical_matrix,Matrix.toLin'_apply',Matrix.mulVecLin_apply]
  rw [c,cols_action,one_mulVec,zero_mulVec,add_zero]
  rfl

theorem minus_boundary_of_trivial_core (x : p₂ → 𝔽)
    (zero : minusMatrix A ev hn mode tw *ᵥ x=0) (v : bI 3 → 𝔽)
    (triv : bBoundary A ev hn mode tw 3 *ᵥ v=minusCore A ev hn mode tw *ᵥ x) :
    ∃ y : p₃ → 𝔽, D3 A ev hn mode tw *ᵥ y=x := by
  obtain ⟨⟨a,b,t,e⟩,rfl⟩ := (coords2 A ev (n:=n) mode tw).symm.surjective x
  let X := (coords2 A ev (n:=n) mode tw).symm (a,b,t,e)
  let W := productWindow A ev hn mode tw
  let aw := physicalWindow A ev hn mode tw 2
  let bw := dualWindow A ev hn mode tw 2
  let f := transfer2 A ev hn mode tw
  have sz := (GJPhysicalDownward.readout_kernel A ev hn mode tw X).mp (by rwa [minus_matrix])
  have down : W.down (a,b,t,e)=0 := by
    change Matrix.toLin' (D2 A ev hn mode tw) X=0 at sz
    rw [D2,Matrix.toLin'_toMatrix'] at sz
    change (coords1 A ev mode tw).symm (W.down (coords2 A ev mode tw X))=0 at sz
    rw [LinearEquiv.map_eq_zero_iff,LinearEquiv.apply_symm_apply] at sz
    exact sz
  have ht : t=aw.down a := by
    let s : aI 1 → 𝔽 := aw.down a
    have z : s+t=0 := congrArg Prod.fst down
    have twice : s+s=0 := by
      rw [← two_smul 𝔽,show (2:𝔽)=0 from CharP.cast_eq_zero 𝔽 2,zero_smul]
    have u := congrArg (fun y : aI 1 → 𝔽 => s+y) z
    change s+(s+t)=s+0 at u
    rwa [← add_assoc,twice,zero_add,add_zero] at u
  rw [minus_core_action,LinearEquiv.apply_symm_apply] at triv
  have hv : bw.up v=b+f.mid a := triv
  have add : bw.up v+f.mid a=b := by
    rw [hv,add_assoc,← two_smul 𝔽,show (2:𝔽)=0 from CharP.cast_eq_zero 𝔽 2,zero_smul,add_zero]
  refine ⟨(coords3 A ev mode tw).symm (0,v,a,e),?_⟩
  change Matrix.toLin' (D3 A ev hn mode tw) ((coords3 A ev mode tw).symm (0,v,a,e))=X
  rw [D3,Matrix.toLin'_toMatrix']
  change (coords2 A ev mode tw).symm (W.up (coords3 A ev mode tw ((coords3 A ev mode tw).symm (0,v,a,e))))=X
  rw [LinearEquiv.apply_symm_apply]
  apply congrArg (coords2 A ev mode tw).symm
  change (aw.up 0+a,bw.up v+f.mid a,aw.down a,e)=(a,b,t,e)
  rw [map_zero,zero_add,add,ht]

theorem minus_core_closed (x : p₂ → 𝔽) (zero : minusMatrix A ev hn mode tw *ᵥ x=0) :
    bBoundary A ev hn mode tw 2 *ᵥ (minusCore A ev hn mode tw *ᵥ x)=0 := by
  rw [← minus_matrix] at zero
  change Matrix.toLin' (GJPhysicalDownward.readout A ev hn mode tw) x=0 at zero
  rw [GJPhysicalDownward.readout,Matrix.toLin'_toMatrix'] at zero
  let f := transfer2 A ev hn mode tw
  let p := coords2 A ev mode tw x
  change (GJPhysicalDownward.readoutCoordinates A ev mode tw).symm
    (CSSPhysicalCylinder.downwardReadout f p)=0 at zero
  rw [LinearEquiv.map_eq_zero_iff] at zero
  rw [minus_core_action]
  exact congrArg Prod.fst zero
/-- The core bit coordinates use the same field bases as their
physical sectors. -/
def minusBinary := binary (basis A) (minusCore A ev hn mode tw)
def plusBinary := binary (CSSTraceBinary.dual (basis A)) (plusCore A ev hn mode tw)

theorem minus_binary_support :
    Bound (minusBinary A ev hn mode tw) ((1+mapCap d)*commonDegree d) :=
  binary_support _ (minus_core_support A ev hn mode tw) _

theorem plus_binary_support :
    Bound (plusBinary A ev hn mode tw) ((2+2*mapCap d)*commonDegree d) :=
  binary_support _ (plus_core_support A ev hn mode tw) _

end
end MemoryProofs.GJCoreProjections

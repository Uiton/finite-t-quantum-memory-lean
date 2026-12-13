import MemoryProofs.GJPhysicalCylinder

namespace MemoryProofs.GJPhysicalDownward
open NumberField GJFaces GJCoefficients CSSDegreeHomology GJMixedHomology GJPhysicalCylinder
open Matrix LinearMap CSSQuotientChecks
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔽" => Coeff d

abbrev ReadoutIndex := BI A ev (n:=n) mode tw 1 ⊕ AI A ev (n:=n) mode tw 1
local notation "R" => ReadoutIndex A ev (n:=n) mode tw
local notation "P" => P2 A ev (n:=n) mode tw

def readoutCoordinates := LinearEquiv.sumArrowLequivProdArrow
  (BI A ev (n:=n) mode tw 1) (AI A ev (n:=n) mode tw 1) 𝔽 𝔽

/-- S13.6, in the same qubit basis as D2. The readout has exactly
the B1 and A1 tags, including the freely measured A1 residual. -/
def readout : Matrix R P 𝔽 :=
  LinearMap.toMatrix' ((readoutCoordinates A ev mode tw).symm.toLinearMap.comp
    ((CSSPhysicalCylinder.downwardReadout (E:=Disk A ev mode tw → 𝔽)
      (transfer2 A ev hn mode tw)).comp (coords2 A ev mode tw).toLinearMap))

theorem readout_kernel (x : P → 𝔽) :
    readout A ev hn mode tw *ᵥ x=0 ↔ D2 A ev hn mode tw *ᵥ x=0 := by
  change Matrix.toLin' (readout A ev hn mode tw) x=0 ↔ Matrix.toLin' (D2 A ev hn mode tw) x=0
  rw [readout,D2,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
  change (readoutCoordinates A ev mode tw).symm
    (CSSPhysicalCylinder.downwardReadout (transfer2 A ev hn mode tw) (coords2 A ev mode tw x))=0 ↔
    (coords1 A ev mode tw).symm
      ((productWindow A ev hn mode tw).down (coords2 A ev mode tw x))=0
  rw [LinearEquiv.map_eq_zero_iff,LinearEquiv.map_eq_zero_iff]
  exact CSSPhysicalCylinder.downward_kernel (transfer2 A ev hn mode tw)
    (physicalWindow A ev hn mode tw 1).down (physicalWindow A ev hn mode tw 1).square
    (coords2 A ev mode tw x)

theorem readout_chain : readout A ev hn mode tw * D3 A ev hn mode tw=0 := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,map_zero]
  apply LinearMap.ext
  intro x
  apply (readout_kernel A ev hn mode tw _).mpr
  change (Matrix.toLin' (D2 A ev hn mode tw)).comp (Matrix.toLin' (D3 A ev hn mode tw)) x=0
  rw [← Matrix.toLin'_mul,D_square,map_zero,LinearMap.zero_apply]

def ZRows : Matrix (R × Bit (d:=d)) (P × Bit (d:=d)) (ZMod 2) :=
  binary (basis A) (readout A ev hn mode tw)

theorem commuting :
    ZRows A ev hn mode tw * (XRows A ev hn mode tw)ᵀ=0 := by
  unfold ZRows XRows
  rw [transpose_transpose,binary_mul,readout_chain]
  ext i j
  simp [binary]

end
end MemoryProofs.GJPhysicalDownward

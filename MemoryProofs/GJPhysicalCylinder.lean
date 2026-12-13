import MemoryProofs.GJMixedBinary
import MemoryProofs.CSSPhysicalCylinder
import MemoryProofs.CSSTraceBinary

namespace MemoryProofs.GJPhysicalCylinder
open NumberField GJFaces GJCoefficients GJMixedDegree GJMixedHomology CSSDegreeHomology
open GJBinaryHomology (binaryWindow binary_homology_dim)
open CSSQuotientChecks (binary binary_mul)
open Matrix LinearMap
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev AI (j : ℤ) := Layer (aGrade A ev (n:=n) mode tw) j
abbrev BI (j : ℤ) := Layer (bGrade A ev (n:=n) mode tw) j

local notation "a" => AI A ev (n:=n) mode tw
local notation "b" => BI A ev (n:=n) mode tw
local notation "𝔽" => Coeff d
local notation "𝔹" => ZMod 2
local notation "AW" => physicalWindow A ev hn mode tw
local notation "BW" => dualWindow A ev hn mode tw

abbrev Disk := b 4 ⊕ a 3
abbrev P3 := a 3 ⊕ (b 3 ⊕ (a 2 ⊕ Disk A ev (n:=n) mode tw))
abbrev P2 := a 2 ⊕ (b 2 ⊕ (a 1 ⊕ Disk A ev (n:=n) mode tw))
abbrev P1 := a 1 ⊕ (b 1 ⊕ a 0)

local notation "p₃" => P3 A ev (n:=n) mode tw
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "p₁" => P1 A ev (n:=n) mode tw
local notation "𝓔" => Disk A ev (n:=n) mode tw → 𝔽

def transfer2 : ChainMap (AW 2) (BW 2) :=
  matrixChain (aGrade A ev mode tw) (bGrade A ev mode tw) 2
    (GJMixedTransfer.physical A ev mode tw) (GJMixedTransfer.dualMatrix A ev hn mode tw)
    (forward A ev hn mode tw) (physical_degree A ev mode tw) (dual_degree A ev hn mode tw)
    (forward_degree A ev hn mode tw)
    (GJMixedTransfer.physical_square A ev hn mode tw) (GJMixedTransfer.dual_square A ev hn mode tw)
    (transfer_equations A ev hn mode tw).1

def productWindow :=
  CSSPhysicalCylinder.window (E:=𝓔) (transfer2 A ev hn mode tw) (AW 1).down (AW 1).square

def homologyA : Homology (productWindow A ev hn mode tw) ≃ₗ[𝔽] Homology (AW 2) :=
  (CSSPhysicalCylinder.homologyToB (E:=𝓔) (transfer2 A ev hn mode tw) (AW 1).down (AW 1).square).trans
    (actualDegreeHomology A ev hn mode tw 2).symm

private def split3 (X Y Z : Type*) :
    (X ⊕ (Y ⊕ Z) → 𝔽) ≃ₗ[𝔽] ((X → 𝔽) × (Y → 𝔽) × (Z → 𝔽)) :=
  (LinearEquiv.sumArrowLequivProdArrow X (Y ⊕ Z) 𝔽 𝔽).trans
    ((LinearEquiv.refl _ _).prodCongr (LinearEquiv.sumArrowLequivProdArrow Y Z 𝔽 𝔽))

private def split4 (X Y Z T : Type*) :
    (X ⊕ (Y ⊕ (Z ⊕ T)) → 𝔽) ≃ₗ[𝔽] ((X → 𝔽) × (Y → 𝔽) × (Z → 𝔽) × (T → 𝔽)) :=
  (LinearEquiv.sumArrowLequivProdArrow X (Y ⊕ (Z ⊕ T)) 𝔽 𝔽).trans
    ((LinearEquiv.refl _ _).prodCongr (split3 Y Z T))

def coords3 := split4 (d:=d) (a 3) (b 3) (a 2) (Disk A ev (n:=n) mode tw)
def coords2 := split4 (d:=d) (a 2) (b 2) (a 1) (Disk A ev (n:=n) mode tw)
def coords1 := split3 (d:=d) (a 1) (b 1) (a 0)

def coordinateWindow : Window 𝔽 (p₃ → 𝔽) (p₂ → 𝔽) (p₁ → 𝔽) where
  up := (coords2 A ev mode tw).symm.toLinearMap.comp
    ((productWindow A ev hn mode tw).up.comp (coords3 A ev mode tw).toLinearMap)
  down := (coords1 A ev mode tw).symm.toLinearMap.comp
    ((productWindow A ev hn mode tw).down.comp (coords2 A ev mode tw).toLinearMap)
  square := by
    apply LinearMap.ext
    intro z
    let C := productWindow A ev hn mode tw
    let u := coords3 A ev mode tw z
    let e := coords2 A ev (n:=n) mode tw
    change (coords1 A ev mode tw).symm (C.down (e (e.symm (C.up u))))=0
    rw [e.apply_symm_apply,← LinearMap.comp_apply,C.square,LinearMap.zero_apply,map_zero]

def D3 : Matrix p₂ p₃ 𝔽 := LinearMap.toMatrix' (coordinateWindow A ev hn mode tw).up
def D2 : Matrix p₁ p₂ 𝔽 := LinearMap.toMatrix' (coordinateWindow A ev hn mode tw).down

theorem D_square : D2 A ev hn mode tw * D3 A ev hn mode tw=0 := by
  unfold D2 D3
  rw [← LinearMap.toMatrix'_comp,(coordinateWindow A ev hn mode tw).square,map_zero]

def fieldHomology :
    Homology (CSSTraceBinary.fieldWindow (D3 A ev hn mode tw) (D2 A ev hn mode tw)
      (D_square A ev hn mode tw)) ≃ₗ[𝔽] Homology (AW 2) := by
  refine (CSSWindowCoordinates.homologyIn _ _
    (coords3 A ev mode tw) (coords2 A ev mode tw) (coords1 A ev mode tw) ?_ ?_).trans
      (homologyA A ev hn mode tw)
  · intro x
    change (productWindow A ev hn mode tw).up (coords3 A ev mode tw x)=
      coords2 A ev mode tw (Matrix.toLin' (D3 A ev hn mode tw) x)
    rw [D3,Matrix.toLin'_toMatrix']
    exact ((coords2 A ev mode tw).apply_symm_apply _).symm
  · intro x
    change (productWindow A ev hn mode tw).down (coords2 A ev mode tw x)=
      coords1 A ev mode tw (Matrix.toLin' (D2 A ev hn mode tw) x)
    rw [D2,Matrix.toLin'_toMatrix']
    exact ((coords1 A ev mode tw).apply_symm_apply _).symm

abbrev Bit := Fin (commonDegree d)

def basis : Basis (Bit (d:=d)) 𝔹 𝔽 :=
  Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 (common_pos A).ne')

def XRows : Matrix (p₃ × Bit (d:=d)) (p₂ × Bit (d:=d)) 𝔹 :=
  (binary (basis A) (D3 A ev hn mode tw))ᵀ

def ZRows : Matrix (p₁ × Bit (d:=d)) (p₂ × Bit (d:=d)) 𝔹 :=
  binary (basis A) (D2 A ev hn mode tw)

theorem raw_orthogonal : ZRows A ev hn mode tw * (XRows A ev hn mode tw)ᵀ=0 := by
  rw [XRows,ZRows,Matrix.transpose_transpose,binary_mul,D_square]
  ext i j
  simp [CSSQuotientChecks.binary]

def rawWindow := CSSTraceBinary.checkWindow (basis A) (D3 A ev hn mode tw) (D2 A ev hn mode tw)
  (D_square A ev hn mode tw)

def logicalDimension := Module.finrank 𝔹 (Homology (rawWindow A ev hn mode tw))

theorem actual_logical_dimension :
    logicalDimension A ev hn mode tw = Module.finrank 𝔹 (Homology (binaryWindow (AW 2))) := by
  let C := CSSTraceBinary.fieldWindow (D3 A ev hn mode tw) (D2 A ev hn mode tw) (D_square A ev hn mode tw)
  have e₁ := (CSSTraceBinary.binaryHomology (basis A) (D3 A ev hn mode tw) (D2 A ev hn mode tw)
    (D_square A ev hn mode tw)).finrank_eq
  have e₂ := (fieldHomology A ev hn mode tw).finrank_eq
  change logicalDimension A ev hn mode tw=Module.finrank 𝔹 (Homology (binaryWindow C)) at e₁
  rw [e₁,binary_homology_dim C,binary_homology_dim (AW 2),e₂]

theorem raw_rank_count :
    logicalDimension A ev hn mode tw + (XRows A ev hn mode tw).rank +
      (ZRows A ev hn mode tw).rank = Fintype.card (p₂ × Bit (d:=d)) := by
  have h := finrank_formula (rawWindow A ev hn mode tw)
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [XRows,ZRows,Matrix.rank_transpose,Matrix.rank,Matrix.rank]
  simp only [rawWindow,CSSTraceBinary.checkWindow,Matrix.toLin'_apply'] at h
  exact h

theorem qubit_count :
    Fintype.card (p₂ × Bit (d:=d)) = GJMixedBinary.binarySize A ev (n:=n) mode tw := by
  have b₂ := GJMixedCounts.dual_count A ev (n:=n) mode tw 2
  have b₄ := GJMixedCounts.dual_count A ev (n:=n) mode tw 4
  rw [Nat.card_eq_fintype_card] at b₂ b₄
  change Fintype.card (b 2)=GJMixedCounts.shapeSum A ev (n:=n) mode tw true 2 at b₂
  change Fintype.card (b 4)=GJMixedCounts.shapeSum A ev (n:=n) mode tw true 0 at b₄
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,b₂,b₄]
  unfold GJMixedBinary.binarySize GJMixedRate.paddedSize GJMixedMiddle.chainDim
  ring

theorem actual_logical_dimension_formula :
    logicalDimension A ev hn mode tw =
      commonDegree d * GJMixedMiddle.betti A ev hn mode tw 2 :=
  (actual_logical_dimension A ev hn mode tw).trans
    (GJMixedBinary.actual_binary_dimension A ev hn mode tw 2)

local instance coefficientSeparable : Algebra.IsSeparable 𝔹 𝔽 := by infer_instance

theorem actual_upward_covectors :
    binary (CSSTraceBinary.dual (basis A)) (D3 A ev hn mode tw)ᵀ =
      XRows A ev hn mode tw :=
  CSSTraceBinary.dual_transpose (basis A) (D3 A ev hn mode tw)


open GJMixedRate GJRateProfile in
def RawRate {r : ℕ} (A : GJBase.Data (Fin 4) (GJBase.sizes r) K)
    (ev : ∀ i, Even (GJBase.sizes r i)) (hn : 1≤n) [Fintype (Table A ev n)] : Prop :=
    let m := Fintype.card (P2 A ev (n:=n) ladderMode (ladderTwist r) × Bit (d:=GJBase.sizes r))
    0<m ∧ ZRows A ev hn ladderMode (ladderTwist r) * (XRows A ev hn ladderMode (ladderTwist r))ᵀ=0 ∧
      (2/25 : ℚ)<(logicalDimension A ev hn ladderMode (ladderTwist r) : ℚ)/m

open GJMixedRate GJRateProfile in
theorem local_raw_rate {r : ℕ} (D : GJBase.Data (Fin 4) (GJBase.sizes r) K)
    (e : ∀ i, Even (GJBase.sizes r i)) (hn : 1≤n) [Fintype (Table D e n)]
    (pos : 0 < GJMixedBinary.binarySize D e (n:=n) ladderMode (ladderTwist r))
    (rate : (2/25 : ℚ) < (Module.finrank 𝔹
      (Homology (binaryWindow (physicalWindow D e hn ladderMode (ladderTwist r) 2))) : ℚ) /
        GJMixedBinary.binarySize D e (n:=n) ladderMode (ladderTwist r)) : RawRate D e hn := by
  unfold RawRate
  dsimp only
  rw [qubit_count D e,actual_logical_dimension D e hn]
  exact ⟨pos,raw_orthogonal D e hn ladderMode (ladderTwist r),rate⟩

/-- One four-place witness supplies actual raw stabilized CSS matrices
with the rate bound at every positive congruence level. -/
theorem four_place_raw_rate (r : ℕ) (hr : 10≤r) :
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T,
    ∃ D : GJBase.Data (Fin 4) (GJBase.sizes r) T,
    ∃ ev : ∀ i, Even (GJBase.sizes r i),
    ∀ n (hn : 1≤n), ∃ _ : Fintype (Table D ev n), RawRate D ev hn := by
  obtain ⟨T,ft,nt,D,ev,H⟩ := GJMixedBinary.four_place_binary_rate r hr
  refine ⟨T,ft,nt,D,ev,fun n hn => ?_⟩
  obtain ⟨fin,pos,rate⟩ := H n hn
  letI : Fintype (Table D ev n) := fin
  exact ⟨fin,local_raw_rate D ev hn pos rate⟩

end
end MemoryProofs.GJPhysicalCylinder

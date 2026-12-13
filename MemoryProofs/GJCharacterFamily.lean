import MemoryProofs.GJCharacterChecks
import MemoryProofs.GJDownwardMove
import MemoryProofs.GJUpwardMove

namespace MemoryProofs.GJCharacterFamily
open NumberField GJFaces GJCoefficients GJCharacterChecks GJPhysicalCylinder
open GJPhysicalSupport CSSMatrixSupport
open Matrix Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 230000

universe u
variable {K : Type u} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide

local notation "xRows" => XChecks A ev hn mode tw
local notation "zRows" => ZChecks A ev hn mode tw
local notation "p₂" => P2 A ev (n:=n) mode tw × Bit (d:=d)
local notation "𝔹" => ZMod 2
local notation "XT" => (xTags A ev (n:=n) mode tw)
local notation "ZT" => (zTags A ev (n:=n) mode tw)

def upCap (d : Fin 4 → ℕ) := splitCap d*(2+2*mapCap d)*commonDegree d
def downCap (d : Fin 4 → ℕ) := ((mapCap d)^2+2*mapCap d+1)*commonDegree d

theorem X_support :
    RowBound xRows (width d * upCap d) ∧ RowBound xRowsᵀ (upCap d * 2^width d) := by
  have h := (measured_X_support A ev hn mode tw).submatrix (XT).pack.toEmbedding (Equiv.refl p₂).toEmbedding
  exact CSSCharacterRows.weight_and_degree (XT).coord (taggedX A ev hn mode tw) h (x_width A ev hn mode tw)

theorem Z_support :
    RowBound zRows (width d * downCap d) ∧ RowBound zRowsᵀ (downCap d * 2^width d) := by
  have h := (measured_Z_support A ev hn mode tw).submatrix (ZT).pack.toEmbedding (Equiv.refl p₂).toEmbedding
  exact CSSCharacterRows.weight_and_degree (ZT).coord (taggedZ A ev hn mode tw) h (z_width A ev hn mode tw)

theorem X_energy (v : p₂ → 𝔹) :
    2*(univ.filter (fun r => (xRows *ᵥ v) r=1)).card =
      2^width d * (univ.filter (fun t : (XT).Tag => (fun j => (taggedX A ev hn mode tw *ᵥ v) ⟨t,j⟩)≠0)).card :=
  (CSSCharacterRows.count_actual_rows (XT).coord (width d) (taggedX A ev hn mode tw) v).trans
    (CSSCharacterRows.exact_energy (XT).coord (width d) (x_width A ev hn mode tw) (taggedX A ev hn mode tw) v)

theorem Z_energy (v : p₂ → 𝔹) :
    2*(univ.filter (fun r => (zRows *ᵥ v) r=1)).card =
      2^width d * (univ.filter (fun t : (ZT).Tag => (fun j => (taggedZ A ev hn mode tw *ᵥ v) ⟨t,j⟩)≠0)).card :=
  (CSSCharacterRows.count_actual_rows (ZT).coord (width d) (taggedZ A ev hn mode tw) v).trans
    (CSSCharacterRows.exact_energy (ZT).coord (width d) (z_width A ev hn mode tw) (taggedZ A ev hn mode tw) v)

/-- A proposal on the B2 and shifted A1 input groups has a physical
lift with the stated readout and weight. -/
theorem lift_downward (v : GJDownwardMove.input A ev (n:=n) mode tw × Bit (d:=d) → 𝔹)
    (k : ℕ) (weight : CSSBlockSupport.vectorWeight v≤k) :
    ∃ x : p₂ → 𝔹, CSSBlockSupport.vectorWeight x≤k*(2*commonDegree d) ∧
      GJMeasuredCSS.measuredZ A ev hn mode tw *ᵥ x =
        CSSQuotientChecks.binary (basis A) (GJDownwardMove.effectField A ev hn mode tw) *ᵥ v := by
  let L := GJDownwardMove.binaryLift A ev (n:=n) mode tw
  refine ⟨L *ᵥ v,CSSBlockSupport.vector_support L
    (k:=k) (GJDownwardMove.binary_lift_support A ev mode tw).col v weight,?_⟩
  rw [mulVec_mulVec,GJDownwardMove.binary_readout_effect]

open GJMixedRate GJRateProfile in
def FamilyClaim {r : ℕ} (D : GJBase.Data (Fin 4) (GJBase.sizes r) K)
    (e : ∀ i, Even (GJBase.sizes r i)) (hn : 1≤n) [Fintype (Table D e n)] : Prop :=
  let d := GJBase.sizes r
  let X := XChecks D e hn ladderMode (ladderTwist r)
  let Z := ZChecks D e hn ladderMode (ladderTwist r)
  let N := Fintype.card (P2 D e (n:=n) ladderMode (ladderTwist r) × Bit (d:=d))
  0<N ∧ Z*Xᵀ=0 ∧ (2/25:ℚ)<((N-X.rank-Z.rank : ℕ):ℚ)/N ∧
    RowBound X (width d*upCap d) ∧ RowBound Xᵀ (upCap d*2^width d) ∧
    RowBound Z (width d*downCap d) ∧ RowBound Zᵀ (downCap d*2^width d)

open GJMixedRate GJRateProfile in
theorem actual_family_claim {r : ℕ} (D : GJBase.Data (Fin 4) (GJBase.sizes r) K)
    (e : ∀ i, Even (GJBase.sizes r i)) (hn : 1≤n) [Fintype (Table D e n)]
    (h : GJMeasuredCSS.MeasuredRate D e hn) : FamilyClaim D e hn := by
  unfold GJMeasuredCSS.MeasuredRate at h
  unfold FamilyClaim
  dsimp only at h ⊢
  rw [GJMeasuredCSS.measured_dimension D e hn,← dimension D e hn] at h
  obtain ⟨hx,hX⟩ := X_support D e hn ladderMode (ladderTwist r)
  obtain ⟨hz,hZ⟩ := Z_support D e hn ladderMode (ladderTwist r)
  exact ⟨h.1,orthogonal D e hn ladderMode (ladderTwist r),h.2.2,hx,hX,hz,hZ⟩

/-- Full tagged character checks with multiplicities, on the same
arithmetic witness as the measured CSS rate. The constants are fixed
by the chosen degree profile and apply at every positive level. -/
theorem four_place_character_family (r : ℕ) (hr : 10≤r) :
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T,
    ∃ D : GJBase.Data (Fin 4) (GJBase.sizes r) T,
    ∃ e : ∀ i, Even (GJBase.sizes r i),
    ∀ n (hn : 1≤n), ∃ _ : Fintype (Table D e n), FamilyClaim D e hn := by
  obtain ⟨T,ft,nt,D,e,h⟩ := GJMeasuredCSS.four_place_measured_rate r hr
  refine ⟨T,ft,nt,D,e,fun n hn => ?_⟩
  obtain ⟨ftab,p⟩ := h n hn
  letI := ftab
  exact ⟨ftab,actual_family_claim D e hn p⟩

/-- The inverse-transposed correction realizes every Q3 and Q5
residual coordinate while leaving the A3 core readout zero. -/
theorem lift_upward (v : GJUpwardMove.input A ev (n:=n) mode tw × Bit (d:=d) → 𝔹)
    (k : ℕ) (weight : CSSBlockSupport.vectorWeight v≤k) :
    ∃ x : p₂ → 𝔹, CSSBlockSupport.vectorWeight x≤k*(GJUpwardMove.moveCap d*commonDegree d) ∧
      GJMeasuredCSS.measuredX A ev hn mode tw *ᵥ x =
        CSSQuotientChecks.binary (CSSTraceBinary.dual (basis A))
          (GJUpwardMove.residualOutput A ev mode tw) *ᵥ v := by
  let L := GJUpwardMove.binaryLift A ev hn mode tw
  refine ⟨L *ᵥ v,CSSBlockSupport.vector_support L
    (k:=k) (GJUpwardMove.binary_lift_support A ev hn mode tw).col v weight,?_⟩
  rw [mulVec_mulVec,GJUpwardMove.binary_readout_effect]

/-- This packages both physical move matrices with their two support
bounds and their exact syndrome effects. -/
def MoveClaim : Prop :=
  let Lm := GJDownwardMove.binaryLift A ev (n:=n) mode tw
  let Lp := GJUpwardMove.binaryLift A ev hn mode tw
  Bound Lm (2*commonDegree d) ∧ Bound Lp (GJUpwardMove.moveCap d*commonDegree d) ∧
    GJMeasuredCSS.measuredZ A ev hn mode tw * Lm =
      CSSQuotientChecks.binary (basis A) (GJDownwardMove.effectField A ev hn mode tw) ∧
    GJMeasuredCSS.measuredX A ev hn mode tw * Lp =
      CSSQuotientChecks.binary (CSSTraceBinary.dual (basis A)) (GJUpwardMove.residualOutput A ev mode tw)

theorem move_claim : MoveClaim A ev hn mode tw :=
  ⟨GJDownwardMove.binary_lift_support A ev mode tw,GJUpwardMove.binary_lift_support A ev hn mode tw,
    GJDownwardMove.binary_readout_effect A ev hn mode tw,GJUpwardMove.binary_readout_effect A ev hn mode tw⟩

open GJMixedRate GJRateProfile in
theorem four_place_character_and_moves (r : ℕ) (hr : 10≤r) :
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T,
    ∃ D : GJBase.Data (Fin 4) (GJBase.sizes r) T,
    ∃ e : ∀ i, Even (GJBase.sizes r i),
    ∀ n (hn : 1≤n), ∃ _ : Fintype (Table D e n),
      FamilyClaim D e hn ∧ MoveClaim D e hn ladderMode (ladderTwist r) := by
  obtain ⟨T,ft,nt,D,e,H⟩ := four_place_character_family r hr
  refine ⟨T,ft,nt,D,e,fun n hn => ?_⟩
  obtain ⟨ftab,p⟩ := H n hn
  letI := ftab
  exact ⟨ftab,p,move_claim D e hn ladderMode (ladderTwist r)⟩

end
end MemoryProofs.GJCharacterFamily

import MemoryProofs.GJPhysicalDownward
import MemoryProofs.GJPhysicalUpward
import MemoryProofs.CSSReadoutRows

namespace MemoryProofs.GJMeasuredCSS
open NumberField GJFaces GJCoefficients GJPhysicalCylinder GJPhysicalCone
open CSSTraceBinary (encode encode_mulVec dual)
open Matrix LinearMap
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔽" => Coeff d
local notation "𝔹" => ZMod 2
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "p₃" => P3 A ev (n:=n) mode tw
local notation "p₁" => P1 A ev (n:=n) mode tw
local notation "R" => GJPhysicalDownward.ReadoutIndex A ev (n:=n) mode tw
local notation "Q" => LayerAt A ev (n:=n) mode tw
local notation "r₃" => AI A ev (n:=n) mode tw 3
local notation "Fbit" => Bit (d:=d)

abbrev UpperIndex := r₃ ⊕ (Q 3 ⊕ Q 5)
local notation "U" => UpperIndex A ev (n:=n) mode tw

def upperTags : (U → 𝔽) ≃ₗ[𝔹] ((r₃ → 𝔽) × (Q 3 → 𝔽) × (Q 5 → 𝔽)) :=
  (LinearEquiv.sumArrowLequivProdArrow r₃ (Q 3 ⊕ Q 5) 𝔹 𝔽).trans
    ((LinearEquiv.refl _ _).prodCongr (LinearEquiv.sumArrowLequivProdArrow (Q 3) (Q 5) 𝔹 𝔽))

/-- Binary coordinate rows of the physical upward readout, in the
trace-dual basis of the actual qubit covectors. -/
def measuredX : Matrix (U × Fbit) (p₂ × Fbit) 𝔹 :=
  LinearMap.toMatrix' (((upperTags A ev mode tw).symm.trans (encode (dual (basis A)) U)).toLinearMap.comp
    ((GJPhysicalUpward.readout A ev hn mode tw).comp (encode (dual (basis A)) p₂).symm.toLinearMap))

abbrev measuredZ := GJPhysicalDownward.ZRows A ev hn mode tw

theorem x_kernel (v : p₂ × Fbit → 𝔹) :
    XRows A ev hn mode tw *ᵥ v=0 ↔ measuredX A ev hn mode tw *ᵥ v=0 := by
  let eb := encode (dual (basis A)) p₂
  let z := eb.symm v
  have hx : XRows A ev hn mode tw *ᵥ v=encode (dual (basis A)) p₃ ((D3 A ev hn mode tw)ᵀ *ᵥ z) := by
    rw [← actual_upward_covectors A ev hn mode tw]
    have h := encode_mulVec (dual (basis A)) ((D3 A ev hn mode tw)ᵀ) z
    rw [show encode (dual (basis A)) p₂ z=v from eb.apply_symm_apply v] at h
    exact h
  rw [hx,LinearEquiv.map_eq_zero_iff]
  change _ ↔ Matrix.toLin' (measuredX A ev hn mode tw) v=0
  rw [measuredX,Matrix.toLin'_toMatrix']
  change _ ↔ encode (dual (basis A)) U
    ((upperTags A ev mode tw).symm (GJPhysicalUpward.readout A ev hn mode tw z))=0
  rw [LinearEquiv.map_eq_zero_iff,LinearEquiv.map_eq_zero_iff]
  exact (GJPhysicalUpward.readout_kernel A ev hn mode tw z).symm

theorem z_kernel (v : p₂ × Fbit → 𝔹) :
    ZRows A ev hn mode tw *ᵥ v=0 ↔ measuredZ A ev hn mode tw *ᵥ v=0 := by
  let eb := encode (basis A) p₂
  let x := eb.symm v
  have hz := encode_mulVec (basis A) (D2 A ev hn mode tw) x
  have hr := encode_mulVec (basis A) (GJPhysicalDownward.readout A ev hn mode tw) x
  have v_eq : encode (basis A) p₂ x=v := eb.apply_symm_apply v
  rw [v_eq] at hz hr
  change _ = 0 ↔ CSSQuotientChecks.binary (basis A) (GJPhysicalDownward.readout A ev hn mode tw) *ᵥ v = 0
  rw [ZRows,hz,hr,LinearEquiv.map_eq_zero_iff,LinearEquiv.map_eq_zero_iff]
  exact (GJPhysicalDownward.readout_kernel A ev hn mode tw x).symm

theorem orthogonal :
    measuredZ A ev hn mode tw * (measuredX A ev hn mode tw)ᵀ=0 :=
  CSSReadoutRows.orthogonal _ _ _ _ (x_kernel A ev hn mode tw) (z_kernel A ev hn mode tw)
    (raw_orthogonal A ev hn mode tw)

theorem measured_dimension :
    Fintype.card (p₂ × Fbit)-(measuredX A ev hn mode tw).rank-(measuredZ A ev hn mode tw).rank =
      logicalDimension A ev hn mode tw := by
  have x := CSSReadoutRows.rank_preserved _ _ (x_kernel A ev hn mode tw)
  have z := CSSReadoutRows.rank_preserved _ _ (z_kernel A ev hn mode tw)
  have eq := raw_rank_count A ev hn mode tw
  rw [x,z] at eq
  omega

open GJMixedRate GJRateProfile in
def MeasuredRate {r : ℕ} (A : GJBase.Data (Fin 4) (GJBase.sizes r) K)
    (ev : ∀ i, Even (GJBase.sizes r i)) (hn : 1≤n) [Fintype (Table A ev n)] : Prop :=
  let X := measuredX A ev hn ladderMode (ladderTwist r)
  let Z := measuredZ A ev hn ladderMode (ladderTwist r)
  let N := Fintype.card (P2 A ev (n:=n) ladderMode (ladderTwist r) × Bit (d:=GJBase.sizes r))
  0<N ∧ Z*Xᵀ=0 ∧ (2/25:ℚ)<((N-X.rank-Z.rank : ℕ) : ℚ)/N

open GJMixedRate GJRateProfile in
theorem measured_rate_of_raw {r : ℕ} (D : GJBase.Data (Fin 4) (GJBase.sizes r) K)
    (ev : ∀ i, Even (GJBase.sizes r i)) (hn : 1≤n) [Fintype (Table D ev n)]
    (h : RawRate D ev hn) : MeasuredRate D ev hn := by
  unfold RawRate at h
  unfold MeasuredRate
  dsimp only at h ⊢
  rw [measured_dimension]
  exact ⟨h.1,orthogonal D ev hn ladderMode (ladderTwist r),h.2.2⟩

/-- The length and encoded dimension of the commuting S13 readout
arrays are realized on the same arithmetic tower as the raw pair. -/
theorem four_place_measured_rate (r : ℕ) (hr : 10≤r) :
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T,
    ∃ D : GJBase.Data (Fin 4) (GJBase.sizes r) T,
    ∃ ev : ∀ i, Even (GJBase.sizes r i),
    ∀ n (hn : 1≤n), ∃ _ : Fintype (Table D ev n), MeasuredRate D ev hn := by
  obtain ⟨T,ft,nt,D,ev,H⟩ := four_place_raw_rate r hr
  refine ⟨T,ft,nt,D,ev,fun n hn => ?_⟩
  obtain ⟨fin,h⟩ := H n hn
  letI : Fintype (Table D ev n) := fin
  exact ⟨fin,measured_rate_of_raw D ev hn h⟩

end
end MemoryProofs.GJMeasuredCSS

import MemoryProofs.GJCylinderCochain
import MemoryProofs.CSSPhysicalTransfer

namespace MemoryProofs.GJPhysicalDistance
open NumberField GJFaces GJCoefficients GJPhysicalCylinder GJPhysicalSupport GJCoreProjections
open GJMixedDegree CSSBinaryDistance CSSPhysicalTransfer CSSQuotientChecks
open CSSTraceBinary (encode encode_mulVec dual)
open Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔽" => Coeff d
local notation "𝔹" => ZMod 2
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "aI" => AI A ev (n:=n) mode tw
local notation "bI" => BI A ev (n:=n) mode tw
local notation "zR" => GJCharacterChecks.ZChecks A ev hn mode tw
local notation "xR" => GJCharacterChecks.XChecks A ev hn mode tw

def minusLoss (d : Fin 4 → ℕ) := (1+mapCap d)*commonDegree d
def plusLoss (d : Fin 4 → ℕ) := (2+2*mapCap d)*commonDegree d

def MinusCoreDistance (h : ℕ) : Prop :=
  Distance (binary (basis A) (bBoundary A ev hn mode tw 2))
    (binary (basis A) (bBoundary A ev hn mode tw 3))ᵀ h

def PlusCoreDistance (h : ℕ) : Prop :=
  Distance (binary (dual (basis A)) (aBoundary A ev (n:=n) mode tw 3)ᵀ)
    (binary (dual (basis A)) (aBoundary A ev (n:=n) mode tw 2)ᵀ)ᵀ h

private theorem minus_zero (v : p₂ × Bit (d:=d) → 𝔹) (zero : zR *ᵥ v=0) :
    minusMatrix A ev hn mode tw *ᵥ (encode (basis A) p₂).symm v=0 := by
  have hz := (GJCharacterChecks.z_kernel A ev hn mode tw v).mpr zero
  rw [measured_Z_matrix,← (encode (basis A) p₂).apply_symm_apply v,
    encode_mulVec,LinearEquiv.map_eq_zero_iff] at hz
  exact hz

private theorem plus_zero (v : p₂ × Bit (d:=d) → 𝔹) (zero : xR *ᵥ v=0) :
    plusMatrix A ev hn mode tw *ᵥ (encode (dual (basis A)) p₂).symm v=0 := by
  have hx := (GJCharacterChecks.x_kernel A ev hn mode tw v).mpr zero
  rw [measured_X_matrix,← (encode (dual (basis A)) p₂).apply_symm_apply v,
    encode_mulVec,LinearEquiv.map_eq_zero_iff] at hx
  exact hx

/-- Quantitative homological distance on the full tagged physical rows. -/
theorem minus_distance (h₀ h₁ : ℕ) (loss : h₁ * minusLoss d≤h₀)
    (core : MinusCoreDistance A ev hn mode tw h₀) : Distance zR xR h₁ := by
  apply distance_of_projection zR xR _ _ (minusBinary A ev hn mode tw) (minusLoss d) h₀ h₁
    (minus_binary_support A ev hn mode tw).col (Nat.mul_pos (by unfold mapCap; omega) (common_pos A))
    loss _ _ core
  · intro v z
    let e := encode (basis A) p₂
    have u := minus_core_closed A ev hn mode tw _ (minus_zero A ev hn mode tw v z)
    rw [minusBinary,← e.apply_symm_apply v,encode_mulVec,encode_mulVec,u,map_zero]
  · intro v z h
    obtain ⟨w,hw⟩ := h
    let e := encode (basis A) p₂
    let e₃ := encode (basis A) (bI 3)
    rw [transpose_transpose,minusBinary,← e.apply_symm_apply v,← e₃.apply_symm_apply w,
      encode_mulVec,encode_mulVec] at hw
    obtain ⟨y,hy⟩ := minus_boundary_of_trivial_core A ev hn mode tw _ (minus_zero A ev hn mode tw v z) _
      ((encode (basis A) (bI 2)).injective hw)
    have raw := encode_mulVec (basis A) (D3 A ev hn mode tw) y
    rw [hy,e.apply_symm_apply] at raw
    have hkernel (x : p₂ × Bit (d:=d) → 𝔹) (h : xR *ᵥ x=0) : XRows A ev hn mode tw *ᵥ x=0 :=
      (GJMeasuredCSS.x_kernel A ev hn mode tw x).mpr ((GJCharacterChecks.x_kernel A ev hn mode tw x).mpr h)
    obtain ⟨t,ht⟩ := transpose_image_of_kernel_le (XRows A ev hn mode tw) xR hkernel (encode _ _ y)
    refine ⟨t,ht.trans ?_⟩
    rw [XRows,transpose_transpose]
    exact raw

/-- The other sector uses the true inverse transpose and the trace-dual
field basis, with the full character row span as the trivial class. -/
theorem plus_distance (h₀ h₁ : ℕ) (loss : h₁ * plusLoss d≤h₀)
    (core : PlusCoreDistance A ev (n:=n) mode tw h₀) : Distance xR zR h₁ := by
  apply distance_of_projection xR zR _ _ (plusBinary A ev hn mode tw) (plusLoss d) h₀ h₁
    (plus_binary_support A ev hn mode tw).col (Nat.mul_pos (by omega) (common_pos A)) loss _ _ core
  · intro v z
    let e := encode (dual (basis A)) p₂
    have u := GJCylinderCochain.plus_core_closed A ev hn mode tw _ (plus_zero A ev hn mode tw v z)
    rw [plusBinary,← e.apply_symm_apply v,encode_mulVec]
    let M : Matrix (aI 3) (aI 2) 𝔽 := (aBoundary A ev (n:=n) mode tw 3)ᵀ
    change binary (dual (basis A)) M *ᵥ
      (encode (dual (basis A)) (aI 2)) (plusCore A ev hn mode tw *ᵥ e.symm v)=0
    rw [encode_mulVec,show M *ᵥ (plusCore A ev hn mode tw *ᵥ e.symm v)=0 from u,map_zero]
  · intro v z h
    obtain ⟨w,hw⟩ := h
    let e := encode (dual (basis A)) p₂
    let e₁ := encode (dual (basis A)) (aI 1)
    rw [transpose_transpose,plusBinary,← e.apply_symm_apply v,← e₁.apply_symm_apply w,
      encode_mulVec] at hw
    let M : Matrix (aI 2) (aI 1) 𝔽 := (aBoundary A ev (n:=n) mode tw 2)ᵀ
    change binary (dual (basis A)) M *ᵥ (encode (dual (basis A)) (aI 1)) (e₁.symm w)=_ at hw
    rw [encode_mulVec] at hw
    obtain ⟨y,hy⟩ := GJCylinderCochain.plus_boundary_of_trivial_core A ev hn mode tw _
      (plus_zero A ev hn mode tw v z) _ ((encode (dual (basis A)) (aI 2)).injective hw)
    have raw := encode_mulVec (dual (basis A)) (D2 A ev hn mode tw)ᵀ y
    rw [hy,e.apply_symm_apply,CSSTraceBinary.dual_transpose] at raw
    have hkernel (x : p₂ × Bit (d:=d) → 𝔹) (h : zR *ᵥ x=0) : ZRows A ev hn mode tw *ᵥ x=0 :=
      (GJMeasuredCSS.z_kernel A ev hn mode tw x).mpr ((GJCharacterChecks.z_kernel A ev hn mode tw x).mpr h)
    obtain ⟨t,ht⟩ := transpose_image_of_kernel_le (ZRows A ev hn mode tw) zR hkernel (encode _ _ y)
    exact ⟨t,ht.trans raw⟩

def DistanceTransfer : Prop :=
  ∀ h₀ h₁ k₀ k₁ : ℕ,
    h₁ * minusLoss d≤h₀ → k₁ * plusLoss d≤k₀ →
    MinusCoreDistance A ev hn mode tw h₀ → PlusCoreDistance A ev (n:=n) mode tw k₀ →
    Distance zR xR h₁ ∧ Distance xR zR k₁

theorem distance_transfer : DistanceTransfer A ev hn mode tw :=
  fun h₀ h₁ k₀ k₁ hm hp cm cp =>
    ⟨minus_distance A ev hn mode tw h₀ h₁ hm cm,plus_distance A ev hn mode tw k₀ k₁ hp cp⟩

open GJMixedRate GJRateProfile in
theorem four_place_character_moves_distance {T : Type} [Field T] [NumberField T] (r : ℕ)
    (D : GJBase.Data (Fin 4) (GJBase.sizes r) T) (e : ∀ i, Even (GJBase.sizes r i))
    (hn : 1≤n) [Fintype (Table D e n)] :
    GJCharacterFamily.FamilyClaim D e hn →
    GJCharacterFamily.MoveClaim D e hn ladderMode (ladderTwist r) →
    GJCharacterFamily.FamilyClaim D e hn ∧
      GJCharacterFamily.MoveClaim D e hn ladderMode (ladderTwist r) ∧
      DistanceTransfer D e hn ladderMode (ladderTwist r) :=
  fun f m => ⟨f,m,distance_transfer D e hn ladderMode (ladderTwist r)⟩

open GJMixedRate GJRateProfile in
/-- At every positive level on the same four-place witness, both
physical distance tests follow from the two core distance tests. -/
theorem four_place_distance (r : ℕ) (hr : 10≤r) :
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T,
    ∃ D : GJBase.Data (Fin 4) (GJBase.sizes r) T,
    ∃ e : ∀ i, Even (GJBase.sizes r i),
    ∀ n (hn : 1≤n), ∃ _ : Fintype (Table D e n),
      GJCharacterFamily.FamilyClaim D e hn ∧
        GJCharacterFamily.MoveClaim D e hn ladderMode (ladderTwist r) ∧
        DistanceTransfer D e hn ladderMode (ladderTwist r) := by
  obtain ⟨T,ft,nt,D,e,H⟩ := GJCharacterFamily.four_place_character_and_moves r hr
  refine ⟨T,ft,nt,D,e,fun n hn => ?_⟩
  obtain ⟨tab,f,m⟩ := H n hn
  letI := tab
  exact ⟨tab,four_place_character_moves_distance r D e hn f m⟩

end
end MemoryProofs.GJPhysicalDistance

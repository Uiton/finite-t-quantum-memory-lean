import MemoryProofs.GJReadoutAssembly

namespace MemoryProofs.GJLocalSoundness
open NumberField GJFaces GJCoefficients GJPhysicalCylinder GJPhysicalSupport GJCharacterChecks
open GJReadoutAssembly GJCoreProjections GJPhysicalDistance CSSLocalSyndrome
open Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000

universe u
variable {K : Type u} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔹" => ZMod 2
local notation "l" => Bit (d:=d)
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "aI" => AI A ev (n:=n) mode tw
local notation "bI" => BI A ev (n:=n) mode tw
local notation "J" => GJUpwardMove.input A ev (n:=n) mode tw
local notation "XT" => (xTags A ev (n:=n) mode tw)
local notation "ZT" => (zTags A ev (n:=n) mode tw)
local notation "Z" => ZChecks A ev hn mode tw
local notation "X" => XChecks A ev hn mode tw

def downCap (d : Fin 4 → ℕ) : ℕ := 2*commonDegree d
def upResidualCap (d : Fin 4 → ℕ) : ℕ := GJUpwardMove.moveCap d * commonDegree d

def downRate (d : Fin 4 → ℕ) (κ : ℝ) : ℝ := κ/readoutLoss (width d) (downCap d) (downCap d) κ
def upRate (d : Fin 4 → ℕ) (κ : ℝ) : ℝ := κ/readoutLoss (width d) (plusLoss d) (upResidualCap d) κ

include A in
theorem width_pos : 0<width d := by
  refine Nat.mul_pos ?_ (common_pos A)
  unfold GJMixedSupport.baseBound GJMixedSupport.fiberCap
  apply Nat.mul_pos (by decide)
  apply Finset.prod_pos
  intro i _
  unfold GJMixedSupport.axisCap
  positivity

include A in
theorem down_cap_pos : 0<downCap d := Nat.mul_pos (by decide) (common_pos A)

include A in
theorem plus_loss_pos : 0<plusLoss d := Nat.mul_pos (by omega) (common_pos A)

/-- Downward readout. The B2 representative lifts with zero shifted-A1
syndrome. Every shifted-A1 syndrome bit has the given residual lift. -/
theorem downward (ρ₀ ρ : ℕ) (κ : ℝ) (hk : 0<κ) (radii : ρ*minusLoss d≤ρ₀)
    (core : LocalSound (downCheck A ev hn mode tw) ρ₀ κ) :
    LocalSound Z ρ (downRate d κ) :=
  character_transfer (ZT).coord (ZT).pack (sumBits (bI 1) (aI 1) l)
    (GJMeasuredCSS.measuredZ A ev hn mode tw) (downCheck A ev hn mode tw) (minusBinary A ev hn mode tw)
    (downCoreLift A ev mode tw) (GJResidualDescent.downLift A ev mode tw) (width d) (minusLoss d)
    (downCap d) (downCap d) ρ₀ ρ
    (z_width A ev hn mode tw) (minus_binary_support A ev hn mode tw).col
    (down_core_support A ev mode tw).col (GJResidualDescent.down_support A ev mode tw).col
    (down_projection A ev hn mode tw) (down_core_effect A ev hn mode tw) (down_residual_effect A ev hn mode tw)
    hk (width_pos A) (down_cap_pos A) core radii

/-- Upward readout. The exact inverse-transpose lift of the A2 core
representative leaves both residual readouts zero. -/
theorem upward (ρ₀ ρ : ℕ) (κ : ℝ) (hk : 0<κ) (radii : ρ*plusLoss d≤ρ₀)
    (core : LocalSound (upCheck A ev (n:=n) mode tw) ρ₀ κ) :
    LocalSound X ρ (upRate d κ) :=
  character_transfer (XT).coord (XT).pack (sumBits (aI 3) J l)
    (GJMeasuredCSS.measuredX A ev hn mode tw) (upCheck A ev (n:=n) mode tw) (plusBinary A ev hn mode tw)
    (upCoreLift A ev hn mode tw) (GJUpwardMove.binaryLift A ev hn mode tw) (width d) (plusLoss d)
    (plusLoss d) (upResidualCap d) ρ₀ ρ
    (x_width A ev hn mode tw) (plus_binary_support A ev hn mode tw).col
    (up_core_support A ev hn mode tw).col (GJUpwardMove.binary_lift_support A ev hn mode tw).col
    (up_projection A ev hn mode tw) (up_core_effect A ev hn mode tw) (up_residual_effect A ev hn mode tw)
    hk (width_pos A) (plus_loss_pos A) core radii

/-- A pair of listed syndromes with small initial representatives lies
in the corresponding closed safe band. -/
theorem safe_small_band (ρ₀ σ₀ ρ σ : ℕ) (κ η cut : ℝ) (hk : 0<κ) (he : 0<η)
    (rz : ρ*minusLoss d≤ρ₀) (rx : σ*plusLoss d≤σ₀)
    (cz : LocalSound (downCheck A ev hn mode tw) ρ₀ κ)
    (cx : LocalSound (upCheck A ev (n:=n) mode tw) σ₀ η)
    (v w : p₂ × l → 𝔹) (smallZ : Barrier.weight v≤ρ) (smallX : Barrier.weight w≤σ)
    (low : (Barrier.weight (Z *ᵥ v) : ℝ)+Barrier.weight (X *ᵥ w)≤cut) :
    SafeSwap.Safe (BinarySection.column (syndrome Z)) (BinarySection.column (syndrome X))
      (cut/min (downRate d κ) (upRate d η)) (syndrome Z v,syndrome X w) := by
  have zd : 0<downRate d κ := div_pos hk (readoutLoss_pos _ _ _ hk (width_pos A) (down_cap_pos A))
  have xu : 0<upRate d η := div_pos he (readoutLoss_pos _ _ _ he (width_pos A) (plus_loss_pos A))
  exact local_energy_safe Z X ρ σ (lt_min zd xu)
    ((downward A ev hn mode tw ρ₀ ρ κ hk rz cz).lower (min_le_left _ _))
    ((upward A ev hn mode tw σ₀ σ η he rx cx).lower (min_le_right _ _)) v w smallZ smallX low

def SoundnessTransfer : Prop :=
  ∀ (ρ₀ σ₀ : ℕ) (κ η : ℝ), 0<κ → 0<η →
    LocalSound (downCheck A ev hn mode tw) ρ₀ κ →
    LocalSound (upCheck A ev (n:=n) mode tw) σ₀ η →
    LocalSound Z (ρ₀/minusLoss d) (downRate d κ) ∧ LocalSound X (σ₀/plusLoss d) (upRate d η)

theorem soundness_transfer : SoundnessTransfer A ev hn mode tw :=
  fun ρ₀ σ₀ κ η hk he cz cx => ⟨
    downward A ev hn mode tw ρ₀ _ κ hk (Nat.div_mul_le_self _ _) cz,
    upward A ev hn mode tw σ₀ _ η he (Nat.div_mul_le_self _ _) cx⟩

open GJMixedRate GJRateProfile in
/-- Same four-place witness at every positive level. The actual core
matrix and the two core small-set estimates are exposed as inputs. -/
theorem four_place_local_soundness (r : ℕ) (hr : 10≤r) :
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T,
    ∃ D : GJBase.Data (Fin 4) (GJBase.sizes r) T,
    ∃ e : ∀ i, Even (GJBase.sizes r i),
    ∀ n (hn : 1≤n), ∃ _ : Fintype (Table D e n),
      GJCharacterFamily.FamilyClaim D e hn ∧
        GJCharacterFamily.MoveClaim D e hn ladderMode (ladderTwist r) ∧
        DistanceTransfer D e hn ladderMode (ladderTwist r) ∧
        SoundnessTransfer D e hn ladderMode (ladderTwist r) := by
  obtain ⟨T,ft,nt,D,e,H⟩ := four_place_distance r hr
  refine ⟨T,ft,nt,D,e,fun n hn => ?_⟩
  obtain ⟨ftab,f,m,dt⟩ := H n hn
  letI := ftab
  exact ⟨ftab,f,m,dt,soundness_transfer D e hn ladderMode (ladderTwist r)⟩

end
end MemoryProofs.GJLocalSoundness

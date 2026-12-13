import MemoryProofs.GJLocalSoundness
import MemoryProofs.CSSSyndromePath

namespace MemoryProofs.GJSyndromePath
open NumberField GJFaces GJCoefficients GJPhysicalCylinder GJCharacterChecks
open GJReadoutAssembly GJPhysicalDistance GJLocalSoundness CSSLocalSyndrome CSSSyndromePath
open Barrier SyndromeEnergy
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option synthInstance.maxHeartbeats 235000

universe u
variable {K : Type u} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "Z" => ZChecks A ev hn mode tw
local notation "X" => XChecks A ev hn mode tw
local notation "H" => syndrome Z
local notation "T" => syndrome X
local notation "S" => State H T
local notation "B" => downCheck A ev hn mode tw
local notation "C" => upCheck A ev (n:=n) mode tw

include A in
private theorem down_positive {κ : ℝ} (hk : 0<κ) : 0<downRate d κ :=
  div_pos hk (readoutLoss_pos _ _ _ hk (width_pos A) (down_cap_pos A))

include A in
private theorem up_positive {η : ℝ} (he : 0<η) : 0<upRate d η :=
  div_pos he (readoutLoss_pos _ _ _ he (width_pos A) (plus_loss_pos A))

/-- Starting in the two physical soundness radii suffices for the
whole permitted component. A cap may allot different amounts of
the measured row penalty to the two sectors. -/
theorem safe_component {ρ₀ σ₀ wz wx : ℕ} {κ η E₁ E₂ : ℝ}
    (hk : 0<κ) (he : 0<η) (coreZ : LocalSound B ρ₀ κ) (coreX : LocalSound C σ₀ η)
    (rz : ⌊E₁/downRate d κ⌋₊+wz≤ρ₀/minusLoss d)
    (rx : ⌊E₂/upRate d η⌋₊+wx≤σ₀/plusLoss d)
    (cap : S → Prop)
    (energyCap : ∀ s : S, cap s → (weight s.1.val : ℝ)≤E₁ ∧ (weight s.2.val : ℝ)≤E₂)
    {start last : S} (startSmall : Within H T (ρ₀/minusLoss d) (σ₀/plusLoss d) start)
    (startCap : cap start) (path : Reaches H T wz wx cap start last) :
    Within H T ⌊E₁/downRate d κ⌋₊ ⌊E₂/upRate d η⌋₊ last ∧
      SafeSwap.Safe (rangeColumn H) (rangeColumn T)
        (max (⌊E₁/downRate d κ⌋₊ : ℕ) (⌊E₂/upRate d η⌋₊ : ℕ) : ℝ) last ∧
      downRate d κ*(minWeight H last.1 : ℝ)+upRate d η*(minWeight T last.2 : ℝ)
        ≤penaltyEnergy H T last := by
  obtain ⟨sz,sx⟩ := soundness_transfer A ev hn mode tw ρ₀ σ₀ κ η hk he coreZ coreX
  obtain ⟨within,_,joint⟩ := reachable_bounds Z X (down_positive A hk) (up_positive A he)
    sz sx rz rx cap energyCap startSmall startCap path
  refine ⟨within,?_,joint⟩
  exact safe_of_within H T within

/-- The component of zero syndrome in the closed total-energy
sublevel set. The endpoint requires no separate support assumption. -/
theorem safe_zero_component {ρ₀ σ₀ wz wx : ℕ} {κ η E : ℝ}
    (hk : 0<κ) (he : 0<η) (coreZ : LocalSound B ρ₀ κ) (coreX : LocalSound C σ₀ η)
    (rz : ⌊E/downRate d κ⌋₊+wz≤ρ₀/minusLoss d)
    (rx : ⌊E/upRate d η⌋₊+wx≤σ₀/plusLoss d)
    (hE : 0≤E) {last : S} (path : Reaches H T wz wx (Below H T E) 0 last) :
    SafeSwap.Safe (rangeColumn H) (rangeColumn T)
      (max (⌊E/downRate d κ⌋₊ : ℕ) (⌊E/upRate d η⌋₊ : ℕ) : ℝ) last := by
  exact (safe_component A ev hn mode tw hk he coreZ coreX rz rx (Below H T E)
    (fun _ => sector_cap_of_total H T) (zero_within H T _ _) (zero_below H T hE) path).2.1

/-- The safe-component bound can be consumed directly by the
decoded-word column theorem, using the usual strict word margins. -/
theorem decoded_zero_component {L : Type*} [Fintype L] [DecidableEq L]
    [Fintype (H).range] [DecidableEq (H).range] [Fintype (T).range] [DecidableEq (T).range]
    {ρ₀ σ₀ wz wx : ℕ} {κ η E R : ℝ}
    (hk : 0<κ) (he : 0<η) (coreZ : LocalSound B ρ₀ κ) (coreX : LocalSound C σ₀ η)
    (rz : ⌊E/downRate d κ⌋₊+wz≤ρ₀/minusLoss d)
    (rx : ⌊E/upRate d η⌋₊+wx≤σ₀/plusLoss d)
    (hE : 0≤E) {last : S} (path : Reaches H T wz wx (Below H T E) 0 last)
    (P : (P2 A ev (n:=n) mode tw × Bit (d:=d)) × SafeSwap.Axis →
      Matrix (SafeSwap.Chip L (H).range (T).range) (SafeSwap.Chip L (H).range (T).range) ℂ)
    (dec : SafeSwap.Corrects P (rangeColumn H) (rangeColumn T) R)
    (w : SafeSwap.Word (P2 A ev (n:=n) mode tw × Bit (d:=d)))
    (dx : (max (⌊E/downRate d κ⌋₊ : ℕ) (⌊E/upRate d η⌋₊ : ℕ) : ℝ)+SafeSwap.wx w<R)
    (dz : (max (⌊E/downRate d κ⌋₊ : ℕ) (⌊E/upRate d η⌋₊ : ℕ) : ℝ)+SafeSwap.wz w<R) :
    ∃ t : S, ∃ u : ℂ, ∀ l j, SafeSwap.wordMatrix P w j (l,last)=if j=(l,t) then u else 0 :=
  DecodedSafety.safe_word P (rangeColumn H) (rangeColumn T) w dx dz dec
    (safe_zero_component A ev hn mode tw hk he coreZ coreX rz rx hE path)

/-- An unrestricted path from zero that breaches either floor budget
has a first crossing vertex above the prescribed total row-energy cap. -/
theorem first_barrier_from_zero {ρ₀ σ₀ wz wx L : ℕ} {κ η E : ℝ}
    (hk : 0<κ) (he : 0<η) (coreZ : LocalSound B ρ₀ κ) (coreX : LocalSound C σ₀ η)
    (rz : ⌊E/downRate d κ⌋₊+wz≤ρ₀/minusLoss d)
    (rx : ⌊E/upRate d η⌋₊+wx≤σ₀/plusLoss d)
    (s : ℕ → S) (start : s 0=0)
    (edge : ∀ i < L, Step H T wz wx (s i) (s (i+1)))
    (escape : ¬ Within H T ⌊E/downRate d κ⌋₊ ⌊E/upRate d η⌋₊ (s L)) :
    ∃ i < L, (∀ j ≤ i, Within H T ⌊E/downRate d κ⌋₊ ⌊E/upRate d η⌋₊ (s j)) ∧
      ¬ Within H T ⌊E/downRate d κ⌋₊ ⌊E/upRate d η⌋₊ (s (i+1)) ∧
      min (downRate d κ*((⌊E/downRate d κ⌋₊:ℕ)+1))
        (upRate d η*((⌊E/upRate d η⌋₊:ℕ)+1))≤penaltyEnergy H T (s (i+1)) ∧
      E<penaltyEnergy H T (s (i+1)) := by
  obtain ⟨sz,sx⟩ := soundness_transfer A ev hn mode tw ρ₀ σ₀ κ η hk he coreZ coreX
  have z := down_positive A hk
  have x := up_positive A he
  have zero : Within H T ⌊E/downRate d κ⌋₊ ⌊E/upRate d η⌋₊ (s 0) := by rw [start]; exact zero_within H T _ _
  obtain ⟨i,hi,before,outside,lower⟩ := first_crossing Z X z x sz sx rz rx s zero edge escape
  exact ⟨i,hi,before,outside,lower,crossing_above_cap Z X z x sz sx rz rx (before i le_rfl) (edge i hi) outside⟩

/-- A level of the arithmetic family admits the zero-component
bound for all permitted caps, step widths and core estimates. -/
def ZeroComponentClaim : Prop :=
  ∀ (ρ₀ σ₀ wz wx : ℕ) (κ η E : ℝ), 0<κ → 0<η → 0≤E →
    LocalSound B ρ₀ κ → LocalSound C σ₀ η →
    ⌊E/downRate d κ⌋₊+wz≤ρ₀/minusLoss d →
    ⌊E/upRate d η⌋₊+wx≤σ₀/plusLoss d →
    ∀ last : S, Reaches H T wz wx (Below H T E) 0 last →
      SafeSwap.Safe (rangeColumn H) (rangeColumn T)
        (max (⌊E/downRate d κ⌋₊ : ℕ) (⌊E/upRate d η⌋₊ : ℕ) : ℝ) last

theorem zero_component_claim : ZeroComponentClaim A ev hn mode tw :=
  fun _ _ _ _ _ _ _ hk he hE cz cx rz rx _ p => safe_zero_component A ev hn mode tw hk he cz cx rz rx hE p

open GJMixedRate GJRateProfile in
theorem four_place_zero_component (r : ℕ) (hr : 10≤r) :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : NumberField F,
    ∃ D : GJBase.Data (Fin 4) (GJBase.sizes r) F,
    ∃ e : ∀ i, Even (GJBase.sizes r i),
    ∀ n (hn : 1≤n), ∃ _ : Fintype (Table D e n),
      GJCharacterFamily.FamilyClaim D e hn ∧ GJCharacterFamily.MoveClaim D e hn ladderMode (ladderTwist r) ∧
        DistanceTransfer D e hn ladderMode (ladderTwist r) ∧
        SoundnessTransfer D e hn ladderMode (ladderTwist r) ∧ ZeroComponentClaim D e hn ladderMode (ladderTwist r) := by
  obtain ⟨F,f,nf,D,e,base⟩ := four_place_local_soundness r hr
  refine ⟨F,f,nf,D,e,fun n hn => ?_⟩
  obtain ⟨tab,claim,move,dist,sound⟩ := base n hn
  letI := tab
  exact ⟨tab,claim,move,dist,sound,zero_component_claim D e hn ladderMode (ladderTwist r)⟩

end
end MemoryProofs.GJSyndromePath

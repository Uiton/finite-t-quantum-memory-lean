import MemoryProofs.PacketCheckReadout
import MemoryProofs.CSSClockClosure

namespace MemoryProofs.CSSPhysicalReadout
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketSupport MemoryProofs.PrivatePacket MemoryProofs.PacketCheckReadout
open MemoryProofs.LogisticLocal MemoryProofs.LogisticSemigroup MemoryProofs.Barrier
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000

variable {I X Z P J Y K : Type*} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
  [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
variable (H : Bits I →+ Bits X) (Kz : Bits I →+ Bits Z)
  [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]

def bit (x : H.range × Kz.range) (i : X ⊕ Z) : Bool :=
  decide (checkBit H Kz x i ≠ 0)

private theorem binary_injective : Function.Injective (fun b : ZMod 2 => decide (b ≠ 0)) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

omit [Fintype X] [Fintype Z] in
/-- A supported CSS observable has a local quantum readout obtained
by resolving only the selected stabilizer signs. -/
theorem css_readout_of_checks
    (E : Matrix (Y → K) ((H.range × Kz.range) × (J → Bool)) ℂ)
    (Zcheck : (X ⊕ Z) → Op Y K) (checkPatch : (X ⊕ Z) → Finset Y)
    (hermCheck : ∀ i, (Zcheck i)ᴴ=Zcheck i)
    (squareCheck : ∀ i, Zcheck i*Zcheck i=1)
    (commCheck : ∀ i j, Commute (Zcheck i) (Zcheck j))
    (localCheck : ∀ i, Zcheck i ∈ algebra K (checkPatch i))
    (sectorCheck : ∀ i, Zcheck i*E=E*Diagonal.realDiag
      (fun x : (H.range × Kz.range) × (J → Bool) => sign (bit H Kz x.1 i)))
    (readWidth : ℕ) (checkWidth : ∀ i, (checkPatch i).card ≤ readWidth)
    (s : Finset (X ⊕ Z)) (a : H.range × Kz.range → ℝ) (support : Supported (checkBit H Kz) s a) :
    ∃ (t : Finset Y) (O : Op Y K), t.card ≤ readWidth*s.card ∧ O ∈ algebra K t ∧
      ‖O‖ ≤ ‖a‖ ∧ O*E=E*Diagonal.realDiag
        (fun x : (H.range × Kz.range) × (J → Bool) => a x.1) := by
  let Q := fun i => checkProjector (Zcheck i)
  have localP (i : X ⊕ Z) (b : Bool) : Q i b ∈ algebra K (checkPatch i) := by
    let A := algebra K (checkPatch i)
    have base := A.smul_mem (A.sub_mem A.one_mem (localCheck i)) ((2:ℂ)⁻¹)
    cases b
    · exact A.sub_mem A.one_mem base
    · exact base
  have read : ∀ i b, Q i b*E=E*Diagonal.realDiag (fun x : (H.range × Kz.range) × (J → Bool) =>
      if bit H Kz x.1 i=b then 1 else 0) :=
    fun i b => projector_action (Zcheck i) E (fun x => bit H Kz x.1 i) (sectorCheck i) b
  obtain ⟨O,localO,normO,action⟩ := local_readout_of_projectors Q E
    (fun x i => bit H Kz x.1 i) checkPatch localP
    (fun i => projector_herm _ (hermCheck i)) (fun i => projector_orth _ (squareCheck i))
    (fun i j => projectors_commute (commCheck i j)) read s (fun x => a x.1) ‖a‖
    (norm_nonneg _) (fun x => norm_le_pi_norm a x.1)
    (fun x y same => support x.1 y.1 (fun i hi => binary_injective (same i hi)))
  refine ⟨s.biUnion checkPatch,O,?_,localO,normO,action⟩
  exact (card_biUnion_le_card_mul s checkPatch readWidth (fun i _ => checkWidth i)).trans_eq (Nat.mul_comm _ _)

/-- The complete CSS collision comparison constructs its physical readout
from the local commuting check signs on the same embedded sector. -/
theorem physical_css_comparison_of_checks
    (ω : J → ℝ) (owner : J → P) (A : P → Mat (H.range × Kz.range))
    (flip : P → H.range × Kz.range)
    (herm : ∀ p, (A p)ᴴ=A p) (gaps : ∀ j, 0 ≤ ω j)
    (seed : ∀ p x y, ‖A p y x‖^2=if y=x+flip p then 1 else 0)
    (present : ∀ p x, ∃! j, owner j=p ∧
      |penaltyEnergy H Kz (x+flip p)-penaltyEnergy H Kz x|=ω j)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    (f : H.range × Kz.range → ℝ) {t C : ℝ} (ht : 0 ≤ t)
    (seedPatch : Finset (X ⊕ Z)) (fLocal : Supported (checkBit H Kz) seedPatch f)
    (d q : ℕ) (degree : ∀ x, (univ.filter fun p => checkBit H Kz (flip p) x ≠ 0).card ≤ d)
    (size : ∀ p, (changedChecks H Kz (flip p)).card ≤ q)
    (hC : ((2*(d:ℝ))^2*(1+(d:ℝ)*q)) ≤ C)
    (E : Matrix (Y → K) ((H.range × Kz.range) × (J → Bool)) ℂ) (iso : Eᴴ*E=1)
    {Check : Type*} [Fintype Check] (B : J → Op Y K)
    (contacts : ∀ j, B j*E=E*contact (penaltyEnergy H Kz) ω j (A (owner j)))
    (support : Check → Finset Y) (anchor packet : J → Y) (flipped : J → Finset Check)
    (incident : ∀ j c, c ∈ flipped j → anchor j ∈ support c)
    (privatePacket : Function.Injective packet) (multip w₀ d₀ : ℕ)
    (width : ∀ c, (support c).card ≤ w₀)
    (degree₀ : ∀ x, (univ.filter (fun c => x ∈ support c)).card ≤ d₀)
    (multiplicity : ∀ x, (univ.filter (fun j => anchor j=x)).card ≤ multip)
    (supported : ∀ j, B j ∈ algebra K (PacketExchangeSupport.contactPatch
      (anchor j) (packet j) (flipped j) support))
    {h : ℝ} (hh : 0 ≤ h) (strength : ∀ j, ‖B j‖ ≤ h)
    (quantumConstant :
      let w := 2+d₀*w₀
      let a := (1+d₀*w₀)*multip+1
      (2*h*(a:ℝ))^3*(1+(a:ℝ)*w)^3 ≤ C)
    (readWidth : ℕ) (hWidth : 1 ≤ readWidth)
    (Zcheck : (X ⊕ Z) → Op Y K) (checkPatch : (X ⊕ Z) → Finset Y)
    (hermCheck : ∀ i, (Zcheck i)ᴴ=Zcheck i)
    (squareCheck : ∀ i, Zcheck i*Zcheck i=1)
    (commCheck : ∀ i j, Commute (Zcheck i) (Zcheck j))
    (localCheck : ∀ i, Zcheck i ∈ algebra K (checkPatch i))
    (checkedWidth : ∀ i, (checkPatch i).card ≤ readWidth)
    (sectorCheck : ∀ i, Zcheck i*E=E*Diagonal.realDiag
      (fun x : (H.range × Kz.range) × (J → Bool) => sign (bit H Kz x.1 i))) :
    let growth := ((1+d*q:ℕ):ℝ)
    let μ := Real.log (growth^4)+1
    let η := growth*Real.exp (-μ)
    let cap := (2*(seedPatch.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
    let hNorm := (1+2*(cap*t))*‖f‖
    let b := ((readWidth*max 1 seedPatch.card:ℕ):ℝ)
    let V := ∑ j, contact (penaltyEnergy H Kz) ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare (penaltyEnergy H Kz) (energy ω))+(g:ℂ) • V) dt
    ∀ x : H.range × Kz.range, |((fun Z =>
        PacketThermalReturn.thermalCompress (energy ω) β (pull U (Z ⊗ₖ (1:Mat (J → Bool)))))^[⌈t/α^2⌉₊]
          (Diagonal.realDiag f) x x).re-clock (penaltyEnergy H Kz) (fun p a => a+flip p) β t f x| ≤
      (2*(t+1)*(C*b^3*hNorm*(1-growth^3*η)⁻¹)+‖generator (penaltyEnergy H Kz) (fun p a => a+flip p) β f‖)*α :=
  CSSClockClosure.physical_css_geometric_comparison H Kz ω owner A flip herm gaps seed present β g dt α
    angle ha ha1 f ht seedPatch fLocal d q degree size hC E iso B contacts support anchor packet
    flipped incident privatePacket multip w₀ d₀ width degree₀ multiplicity supported hh strength
    quantumConstant readWidth hWidth
    (css_readout_of_checks H Kz E Zcheck checkPatch hermCheck squareCheck commCheck localCheck
      sectorCheck readWidth checkedWidth)

end
end MemoryProofs.CSSPhysicalReadout

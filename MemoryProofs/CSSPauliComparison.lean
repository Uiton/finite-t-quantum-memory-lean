import MemoryProofs.CSSPauliChecks

namespace MemoryProofs.CSSPauliComparison
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketSupport MemoryProofs.PrivatePacket MemoryProofs.PacketCheckReadout
open MemoryProofs.LogisticLocal MemoryProofs.LogisticSemigroup MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPhysicalReadout MemoryProofs.PacketContactConstruction
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSContactBounds
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {I X Z Y J : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
  [DecidableEq X] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
variable (rx : X → Bits I) (rz : Z → Bits I)

omit [DecidableEq X] [DecidableEq Z] [Fintype Y] [DecidableEq Y] in
/-- Exactly two physical Pauli axes per supported qubit
change a given check, which bounds the clock's proposal incidence. -/
theorem proposal_degree (chip : I ↪ Y) (c : X ⊕ Z) :
    (univ.filter fun p : I × Axis => checkBit (rowMap rx) (rowMap rz) (shift rx rz p) c ≠ 0).card =
      2*(patch chip (CSSPauliChecks.row rx rz c)).card := by
  let sites := univ.filter (fun i => CSSPauliChecks.row rx rz c i ≠ 0)
  let axes := (univ : Finset Axis).erase (axis c)
  have eq : (univ.filter fun p : I × Axis =>
      checkBit (rowMap rx) (rowMap rz) (shift rx rz p) c ≠ 0) = sites ×ˢ axes := by
    ext p
    have changed : c ∈ changedChecks (rowMap rx) (rowMap rz) (shift rx rz p) ↔
        checkBit (rowMap rx) (rowMap rz) (shift rx rz p) c ≠ 0 := by simp [changedChecks]
    simp only [sites,axes,mem_filter,mem_univ,true_and,mem_product,mem_erase,and_true,← changed]
    exact changed_iff rx rz p c
  have two : axes.card=2 := by
    rw [Finset.card_erase_of_mem (mem_univ _),card_univ]
    decide
  rw [eq,Finset.card_product,two,patch,Finset.card_map,Nat.mul_comm]

omit [Fintype Y] [DecidableEq X] [DecidableEq Z] in
/-- Each changed check contains the proposal's qubit. The clock patch
therefore has size bounded by the physical check incidence at that site. -/
theorem changed_degree (chip : I ↪ Y) (p : I × Axis) :
    (changedChecks (rowMap rx) (rowMap rz) (shift rx rz p)).card ≤
      (univ.filter fun c => chip p.1 ∈ patch chip (CSSPauliChecks.row rx rz c)).card := by
  apply card_le_card
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,(chip_mem_patch chip _ _).mpr ((changed_iff rx rz p c).mp hc).1⟩

variable [Fintype (rowMap rx).range] [DecidableEq (rowMap rx).range]
  [Fintype (rowMap rz).range] [DecidableEq (rowMap rz).range]

/-- The repeated collision comparison for binary CSS rows and actual
three-axis Pauli proposals. Locality, anticommutation, and the classical
patch sizes follow from the same rows used to define the syndrome. -/
theorem physical_css_comparison_of_rows
    (ω : J → ℝ) (owner : J → I × Axis) (A : (I × Axis) → Mat ((rowMap rx).range × (rowMap rz).range))
    (herm : ∀ p, (A p)ᴴ=A p) (gaps : ∀ j, 0 ≤ ω j)
    (seed : ∀ p x y, ‖A p y x‖^2=if y=x+shift rx rz p then 1 else 0)
    (present : ∀ p x, ∃! j, owner j=p ∧
      |penaltyEnergy (rowMap rx) (rowMap rz) (x+shift rx rz p)-penaltyEnergy (rowMap rx) (rowMap rz) x|=ω j)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    (f : (rowMap rx).range × (rowMap rz).range → ℝ) {t C : ℝ} (ht : 0 ≤ t)
    (seedPatch : Finset (X ⊕ Z)) (fLocal : Supported (checkBit (rowMap rx) (rowMap rz)) seedPatch f)
    (w₀ d₀ : ℕ)
    (hC : ((2*((2*w₀:ℕ):ℝ))^2*(1+((2*w₀:ℕ):ℝ)*d₀)) ≤ C)
    (E : Matrix (Y → Bool) (((rowMap rx).range × (rowMap rz).range) × (J → Bool)) ℂ) (iso : Eᴴ*E=1)
    (chip : I ↪ Y) (packet : J → Y)
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (sectorCheck : ∀ i, check chip (CSSPauliChecks.row rx rz i) (axis i)*E=E*Diagonal.realDiag
      (fun x : ((rowMap rx).range × (rowMap rz).range) × (J → Bool) =>
        sign (bit (rowMap rx) (rowMap rz) x.1 i)))
    (shiftPauli : ∀ p : I × Axis, ModeTensor.localOp (chip p.1) (spin p.2)*E=E*chipLift (A p))
    (packetAction : ∀ j, unitPacket (packet j) (ω j)*E=E*((1:Mat ((rowMap rx).range × (rowMap rz).range)) ⊗ₖ packetComponent ω j))
    (packetAdjoint : ∀ j, (unitPacket (packet j) (ω j))ᴴ*E=E*((1:Mat ((rowMap rx).range × (rowMap rz).range)) ⊗ₖ (packetComponent ω j)ᴴ))
    (privatePacket : Function.Injective packet) (multip : ℕ)
    (hWidth : 1 ≤ w₀) (width : ∀ c, (patch chip (CSSPauliChecks.row rx rz c)).card ≤ w₀)
    (degree₀ : ∀ y, (univ.filter (fun c => y ∈ patch chip (CSSPauliChecks.row rx rz c))).card ≤ d₀)
    (multiplicity : ∀ y, (univ.filter (fun j => chip (owner j).1=y)).card ≤ multip)
    (quantumConstant :
      let w := 2+d₀*w₀
      let a := (1+d₀*w₀)*multip+1
      (4*(a:ℝ))^3*(1+(a:ℝ)*w)^3 ≤ C) :
    let d := 2*w₀
    let q := d₀
    let growth := ((1+d*q:ℕ):ℝ)
    let μ := Real.log (growth^4)+1
    let η := growth*Real.exp (-μ)
    let cap := (2*(seedPatch.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
    let hNorm := (1+2*(cap*t))*‖f‖
    let b := ((w₀*max 1 seedPatch.card:ℕ):ℝ)
    let V := ∑ j, contact (penaltyEnergy (rowMap rx) (rowMap rz)) ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare (penaltyEnergy (rowMap rx) (rowMap rz)) (energy ω))+(g:ℂ) • V) dt
    ∀ x : (rowMap rx).range × (rowMap rz).range, |((fun Z =>
        PacketThermalReturn.thermalCompress (energy ω) β (pull U (Z ⊗ₖ (1:Mat (J → Bool)))))^[⌈t/α^2⌉₊]
          (Diagonal.realDiag f) x x).re-clock (penaltyEnergy (rowMap rx) (rowMap rz)) (fun p a => a+shift rx rz p) β t f x| ≤
      (2*(t+1)*(C*b^3*hNorm*(1-growth^3*η)⁻¹)+‖generator (penaltyEnergy (rowMap rx) (rowMap rz)) (fun p a => a+shift rx rz p) β f‖)*α := by
  let chk (c : X ⊕ Z) := check chip (CSSPauliChecks.row rx rz c) (axis c)
  let sup (c : X ⊕ Z) := patch chip (CSSPauliChecks.row rx rz c)
  have d (c : X ⊕ Z) := (proposal_degree rx rz chip c).le.trans (Nat.mul_le_mul_left 2 (width c))
  have q (p : I × Axis) := (changed_degree rx rz chip p).trans (degree₀ (chip p.1))
  exact physical_css_comparison_with_unit_packets (rowMap rx) (rowMap rz)
    ω owner A (shift rx rz) herm gaps seed present β g dt α angle ha ha1 f ht seedPatch fLocal
    (2*w₀) d₀ d q hC E iso chk sup
    (fun c => check_herm chip (CSSPauliChecks.row rx rz c) (axis c))
    (fun c => check_square chip (CSSPauliChecks.row rx rz c) (axis c))
    (checks_comm chip rx rz orth) (fun c => check_local chip (CSSPauliChecks.row rx rz c) (axis c)) sectorCheck
    (fun p => spin p.2) (fun p => chip p.1) packet (fun p => spin_herm p.2) (fun p => spin_square p.2) shiftPauli
    (fun c => factor chip (CSSPauliChecks.row rx rz c) (axis c)) (fun _ => rfl)
    (flipped_factor_anticommute chip rx rz) packetAction packetAdjoint
    (fun p c hc => (chip_mem_patch chip _ _).mpr ((changed_iff rx rz p c).mp hc).1)
    privatePacket multip w₀ d₀ hWidth width degree₀ multiplicity quantumConstant

end
end MemoryProofs.CSSPauliComparison

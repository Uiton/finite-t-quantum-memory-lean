import MemoryProofs.PacketContactNorm

namespace MemoryProofs.CSSContactBounds
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketSupport MemoryProofs.PrivatePacket MemoryProofs.PacketCheckReadout
open MemoryProofs.LogisticLocal MemoryProofs.LogisticSemigroup MemoryProofs.Barrier
open MemoryProofs.CSSPhysicalReadout MemoryProofs.PacketContactConstruction
open MemoryProofs.CSSPhysicalContacts MemoryProofs.PacketContactNorm
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

section Strength
variable {I X Z Y K : Type*} [Fintype X] [Fintype Z] [Fintype Y] [DecidableEq Y]
  [Fintype K] [DecidableEq K]
variable (H : Bits I →+ Bits X) (Kz : Bits I →+ Bits Z)

/-- The polynomial in the physical CSS contact is contractive whenever
the Pauli flips the indicated check signs on the full Hilbert space. -/
theorem css_contact_norm (Zcheck : (X ⊕ Z) → Op Y K) (δ : H.range × Kz.range)
    (A R : Op Y K) (ω : ℝ)
    (hermCheck : ∀ i, (Zcheck i)ᴴ=Zcheck i)
    (squareCheck : ∀ i, Zcheck i*Zcheck i=1)
    (commCheck : ∀ i j, Commute (Zcheck i) (Zcheck j))
    (hermA : Aᴴ=A) (squareA : A*A=1)
    (anti : ∀ i ∈ changedChecks H Kz δ, A*Zcheck i= -(Zcheck i*A))
    (packet : ‖R‖ ≤ 1) :
    ‖cssContact H Kz Zcheck δ A R ω‖ ≤ 2*couplingScale ω := by
  classical
  have unitary : Aᴴ*A=1 := by rw [hermA,squareA]
  apply contact_norm_of_selector _ _ _ _ _ unitary packet
  rw [incidentHamiltonian,incident_difference Zcheck (changedChecks H Kz δ) A squareA anti]
  exact check_selector_norm Zcheck (changedChecks H Kz δ) hermCheck commCheck squareCheck ω

end Strength

section Packet
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The physical packet component is placed at its own qubit site. -/
def unitPacket (site : Y) (ω : ℝ) : Op Y Bool :=
  packetComponent (fun _ : Y => ω) site

private theorem unit_packet_local (site : Y) (ω : ℝ) :
    unitPacket site ω ∈ algebra Bool {site} :=
  PacketSupport.site site (mem_singleton_self _) _

private theorem local_pauli_square (site : Y) (P : Mat Bool) (square : P*P=1) :
    ModeTensor.localOp site P * ModeTensor.localOp site P=1 := by
  simp only [ModeTensor.localOp,ModeTensor.mul]
  rw [← ModeTensor.one]
  apply congrArg ModeTensor.tensor
  funext x
  by_cases h : site=x <;> simp [h,square]

end Packet

section Comparison
variable {I X Z P J Y : Type*} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
variable (H : Bits I →+ Bits X) (Kz : Bits I →+ Bits Z)
  [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]

/-- For the concrete qubit packets the full CSS clock comparison derives
the uniform contact bound from the local Pauli and check factors. -/
theorem physical_css_comparison_with_unit_packets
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
    (E : Matrix (Y → Bool) ((H.range × Kz.range) × (J → Bool)) ℂ) (iso : Eᴴ*E=1)
    (Zcheck : (X ⊕ Z) → Op Y Bool) (checkPatch : (X ⊕ Z) → Finset Y)
    (hermCheck : ∀ i, (Zcheck i)ᴴ=Zcheck i)
    (squareCheck : ∀ i, Zcheck i*Zcheck i=1)
    (commCheck : ∀ i j, Commute (Zcheck i) (Zcheck j))
    (localCheck : ∀ i, Zcheck i ∈ algebra Bool (checkPatch i))
    (sectorCheck : ∀ i, Zcheck i*E=E*Diagonal.realDiag
      (fun x : (H.range × Kz.range) × (J → Bool) => sign (bit H Kz x.1 i)))
    (pauli : P → Mat Bool) (anchor : P → Y) (packet : J → Y)
    (hermPauli : ∀ p, (pauli p)ᴴ=pauli p) (squarePauli : ∀ p, pauli p*pauli p=1)
    (shiftPauli : ∀ p, ModeTensor.localOp (anchor p) (pauli p)*E=E*chipLift (A p))
    (checkFactor : (X ⊕ Z) → Y → Mat Bool)
    (checkTensor : ∀ i, Zcheck i=ModeTensor.tensor (checkFactor i))
    (anti : ∀ p i, i ∈ changedChecks H Kz (flip p) →
      pauli p*checkFactor i (anchor p)= -(checkFactor i (anchor p)*pauli p))
    (packetAction : ∀ j, unitPacket (packet j) (ω j)*E=E*((1:Mat (H.range × Kz.range)) ⊗ₖ packetComponent ω j))
    (packetAdjoint : ∀ j, (unitPacket (packet j) (ω j))ᴴ*E=E*((1:Mat (H.range × Kz.range)) ⊗ₖ (packetComponent ω j)ᴴ))
    (incident : ∀ p i, i ∈ changedChecks H Kz (flip p) → anchor p ∈ checkPatch i)
    (privatePacket : Function.Injective packet) (multip w₀ d₀ : ℕ)
    (hWidth : 1 ≤ w₀) (width : ∀ c, (checkPatch c).card ≤ w₀)
    (degree₀ : ∀ x, (univ.filter (fun c => x ∈ checkPatch c)).card ≤ d₀)
    (multiplicity : ∀ x, (univ.filter (fun j => anchor (owner j)=x)).card ≤ multip)
    (quantumConstant :
      let w := 2+d₀*w₀
      let a := (1+d₀*w₀)*multip+1
      (4*(a:ℝ))^3*(1+(a:ℝ)*w)^3 ≤ C) :
    let growth := ((1+d*q:ℕ):ℝ)
    let μ := Real.log (growth^4)+1
    let η := growth*Real.exp (-μ)
    let cap := (2*(seedPatch.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
    let hNorm := (1+2*(cap*t))*‖f‖
    let b := ((w₀*max 1 seedPatch.card:ℕ):ℝ)
    let V := ∑ j, contact (penaltyEnergy H Kz) ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare (penaltyEnergy H Kz) (energy ω))+(g:ℂ) • V) dt
    ∀ x : H.range × Kz.range, |((fun Z =>
        PacketThermalReturn.thermalCompress (energy ω) β (pull U (Z ⊗ₖ (1:Mat (J → Bool)))))^[⌈t/α^2⌉₊]
          (Diagonal.realDiag f) x x).re-clock (penaltyEnergy H Kz) (fun p a => a+flip p) β t f x| ≤
      (2*(t+1)*(C*b^3*hNorm*(1-growth^3*η)⁻¹)+‖generator (penaltyEnergy H Kz) (fun p a => a+flip p) β f‖)*α := by
  let PA (p : P) := ModeTensor.localOp (anchor p) (pauli p)
  let R (j : J) := unitPacket (packet j) (ω j)
  have hPA (p : P) : (PA p)ᴴ=PA p := by
    simp only [PA,ModeTensor.local_adjoint,hermPauli]
  have sq (p : P) : PA p*PA p=1 := local_pauli_square _ _ (squarePauli p)
  have fullAnti (p : P) (i : X ⊕ Z) (changed : i ∈ changedChecks H Kz (flip p)) :
      PA p*Zcheck i= -(Zcheck i*PA p) := by
    rw [checkTensor i]
    exact tensor_anticommute_at (checkFactor i) (anchor p) (pauli p) (anti p i changed)
  have strength (j : J) :
      ‖cssContact H Kz Zcheck (flip (owner j)) (PA (owner j)) (R j) (ω j)‖ ≤ 2 :=
    (css_contact_norm H Kz Zcheck (flip (owner j)) (PA (owner j)) (R j) (ω j)
      hermCheck squareCheck commCheck (hPA (owner j)) (sq (owner j)) (fullAnti (owner j))
      (packet_component_norm (fun _ : Y => ω j) (packet j))).trans (twice_coupling_scale_le (ω j))
  exact physical_css_comparison_of_local_contacts H Kz ω owner A flip herm gaps seed present β g dt α
    angle ha ha1 f ht seedPatch fLocal d q degree size hC E iso Zcheck checkPatch hermCheck squareCheck
    commCheck localCheck sectorCheck PA R anchor packet hPA sq shiftPauli packetAction packetAdjoint
    (fun p => PacketSupport.site (anchor p) (mem_singleton_self _) _) (fun j => unit_packet_local _ _)
    incident privatePacket multip w₀ d₀ hWidth width degree₀ multiplicity (by norm_num) strength
    (by simpa only [show (2:ℝ)*2=4 by norm_num] using quantumConstant)

end Comparison
end
end MemoryProofs.CSSContactBounds

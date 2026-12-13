import MemoryProofs.CSSHoldClosure
import MemoryProofs.PacketFreshWarm

namespace MemoryProofs.CSSHoldLoaded
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSSyndromeBasis MemoryProofs.CSSPacketFrequencies
open MemoryProofs.CSSPacketSchedule MemoryProofs.CSSResonantCoordinates MemoryProofs.CSSHoldCones
open MemoryProofs.CSSMeshCharge (termInBasis)
open MemoryProofs.PacketOrbitReturn (pureDensity upperBand)
open MemoryProofs.PacketQubitStream MemoryProofs.PacketStreamSchedule MemoryProofs.FreshPacketStream
open MemoryProofs.PacketSupport MemoryProofs.PacketMeshClosure MemoryProofs.TensorDynamics
open MemoryProofs.PacketProtocolPath MemoryProofs.PacketHamiltonianVolterra
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open MemoryProofs.ResonantPackets (withPacket)
open MemoryProofs.PacketContactConstruction (chipLift chipLift_apply)
open scoped BigOperators Matrix.L2OpNorm Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {I X Z A : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Chip" => (I → Bool)
local notation "Bath" n:arg => (Registers (Freq → Bool) n)
local notation "Joint" n:arg => (Chip × Bath n)
local instance bathEq (n : ℕ) : DecidableEq (Bath n) :=
  FreshPacketStream.registerDecidableEq (B := Freq → Bool) n
local instance eqTerm : DecidableEq (Term rx rz) := Classical.decEq _

omit [DecidableEq X] [DecidableEq Z] in
/-- The exact native phase path is isometric in the check basis used to
apply the warm-band theorem. All overlaps stay in the simultaneous phase. -/
theorem exact_hold_unitary (C : LabeledBasis rx rz) (g dt : ℝ)
    (B : List (Finset (Term rx rz))) (n : ℕ) (V : Mat Chip) (vHerm : Vᴴ=V) (t : ℝ) :
    let W := propagate (physicalSchedule (physicalPhase (terms (termInBasis rx rz C g) n)
      (chipLift (C.Uᴴ*V*C.U))) (packets B dt n)) t
    Wᴴ*W=1 := by
  intro W
  let U := propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n)
      (qubitReindex I Freq n (chipLift V))) (packets B dt n)) t
  have same : U=basisToNative rx rz C n W := native_disordered_in_basis rx rz C g dt B n V t
  have termHerm (j : Fin n × Term rx rz) := native_term_hermitian rx rz C g n j
  have field : (qubitReindex I Freq n (chipLift V))ᴴ=qubitReindex I Freq n (chipLift V) := by
    rw [qubitReindex_adjoint]
    simp only [chipLift_apply,CarrierSwap.adj_tensor,Matrix.conjTranspose_one,vHerm]
  have active (bs : List (Finset (Fin n × Term rx rz))) (j : Fin n × Term rx rz) :
      (activeContact (nativeTerms (term rx rz g) n) bs j)ᴴ=
        activeContact (nativeTerms (term rx rz g) n) bs j := by
    unfold activeContact
    split <;> simp [termHerm]
  have unitU : Uᴴ*U=1 := mul_eq_one_comm.mp (propagate_unitary _ (by
    intro l hl
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hl
    simp [physicalPhase,Matrix.conjTranspose_add,Matrix.conjTranspose_sum,active,field]) t)
  apply CSSHoldTransfer.basisToNative_injective rx rz C n
  have one : basisToNative rx rz C n 1=(1:Op (Sites I Freq n) Bool) := by
    convert (basisToNative rx rz C n).map_one using 1
  rw [map_mul,← basisToNative_adjoint,one,← same]
  exact unitU

omit [DecidableEq X] [DecidableEq Z] in
/-- The matrix tail of the native hold in physical qubit coordinates
implies the corresponding tail on a coherent loaded carrier, with the
same precise chronology and any idle old-packet or purifier factors. -/
theorem physical_return_on_loaded_carrier (C : LabeledBasis rx rz) (g dt β : ℝ)
    (B : List (Finset (Term rx rz))) (n : ℕ) (V : Mat Chip) (vHerm : Vᴴ=V) (t : ℝ)
    (x : EuclideanSpace ℂ (Chip × A)) (unit : ‖x‖=1)
    (warm target p leak : ℝ) (hp : 0≤p) :
    let E := penaltyEnergy (rowMap rx) (rowMap rz) ∘ C.label
    let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) n
    let U := propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n)
      (qubitReindex I Freq n (chipLift V))) (packets B dt n)) t
    let W := propagate (physicalSchedule (physicalPhase (terms (termInBasis rx rz C g) n)
      (chipLift (C.Uᴴ*V*C.U))) (packets B dt n)) t
    let F := basisToNative rx rz C n
    (‖(WithLp.equiv 2 _).symm ((upperBand (fun i : Chip × A => E i.1) warm) *ᵥ
      (fun i => x i))‖≤leak) →
    (∀ ρ : Mat Chip, ρ.PosSemidef → ρ.trace.re=1 → (1-upperBand E warm)*ρ=ρ →
      Thermal.expect (push U (F (withPacket ρ b β)))
        (F (upperBand (fun i : Joint n => E i.1) target))≤p) →
    Thermal.expect (push (system (A × Bath n) W) (pureDensity (PacketFreshColumn.loadFresh x b β)))
      (upperBand (fun i : Joint n × (A × Bath n) => E i.1.1) target)≤(Real.sqrt p+leak)^2 := by
  intro E b U W F hot tail
  have same : U=F W := native_disordered_in_basis rx rz C g dt B n V t
  haveI : Nonempty (Bath n) := registerNonempty (B := Freq → Bool) n
  apply PacketFreshWarm.loaded_warm_tail W (exact_hold_unitary rx rz C g dt B n V vHerm t)
    x unit E warm target p leak hp hot b β
  intro ρ pos norm band
  have native := tail ρ pos norm band
  rw [same,basisToNative_push,basisToNative_expect] at native
  exact native

end
end MemoryProofs.CSSHoldLoaded

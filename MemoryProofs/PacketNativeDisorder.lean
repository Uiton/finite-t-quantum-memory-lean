import MemoryProofs.PacketQubitStream
import MemoryProofs.CSSPacketSchedule

namespace MemoryProofs.PacketNativeDisorder
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.PacketSupport
open MemoryProofs.FreshPacketStream MemoryProofs.PacketStreamSchedule MemoryProofs.PacketQubitStream
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolPath MemoryProofs.PacketHamiltonianVolterra
open MemoryProofs.PacketContactConstruction (chipLift)
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L]

/-- The same chip-only field is present during every collision. All
inactive packets are spectators of the field and of the active contact. -/
theorem native_disordered_endpoint (H : L → Op (I ⊕ J) Bool)
    (blocks : List (Finset L)) (cover : usedContacts blocks=univ)
    (V : Mat (I → Bool)) (dt : ℝ) (hdt : 0 ≤ dt) (n : ℕ) :
    let P := packets blocks dt n
    let F := qubitReindex I J n
    let H₁ := splitOperator (∑ j, H j)+chipLift (B := J → Bool) V
    propagate (physicalSchedule (physicalPhase (nativeTerms H n) (F (chipLift V))) P) (duration P) =
      F (stream (evolution H₁ dt) n) := by
  dsimp only
  let F := (qubitReindex I J n).toAlgHom
  let D := (splitOperator (I := I) (J := J)).toAlgHom
  let H₀ := fun j => D (H j)
  let Q := packets blocks dt n
  let H₁ := D (∑ j, H j)+chipLift (B := J → Bool) V
  have align : nativeTerms H n=F ∘ terms H₀ n := rfl
  change propagate (physicalSchedule (physicalPhase (nativeTerms H n) (F (chipLift V))) Q)
    (duration Q)=F (stream (evolution H₁ dt) n)
  rw [align,← map_physicalEndpoint F]
  apply congrArg F
  have phases :
      physicalSchedule (physicalPhase (terms H₀ n) (chipLift V)) Q =
        List.ofFn fun k : Fin n => (dt,liftPhase n k H₁) := by
    simp only [Q,physicalSchedule,packets,List.map_ofFn]
    apply congrArg List.ofFn
    funext k
    apply congrArg (Prod.mk dt)
    have h := active_sum H₀ blocks cover n k dt
    change (∑ j, activeContact (terms H₀ n) (blocks.map (Finset.map (phaseLabel k))) j) + 0 =
      liftPhase n k (∑ j,H₀ j) at h
    rw [add_zero] at h
    change (∑ j, activeContact (terms H₀ n) (blocks.map (Finset.map (phaseLabel k))) j)+chipLift V =
      liftPhase n k H₁
    rw [h]
    simp only [H₁,map_add,map_sum,liftPhase_chip,H₀]
  have time : duration (physicalSchedule (physicalPhase (terms H₀ n) (chipLift V)) Q) =
      duration Q := by simp [duration,physicalSchedule,List.map_map,Function.comp_def]
  rw [← time,phases]
  exact propagate_phases H₁ dt hdt n

end
end MemoryProofs.PacketNativeDisorder

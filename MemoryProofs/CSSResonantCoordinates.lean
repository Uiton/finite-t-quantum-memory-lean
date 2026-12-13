import MemoryProofs.CSSMeshCharge
import MemoryProofs.PacketNativeDisorder

namespace MemoryProofs.CSSResonantCoordinates
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.Gibbs
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSJointBasis MemoryProofs.CSSSyndromeBasis
open MemoryProofs.CSSPacketFrequencies MemoryProofs.CSSPacketSchedule MemoryProofs.CSSMeshCharge
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolSubdivision MemoryProofs.PacketProtocolPath
open MemoryProofs.PacketHamiltonianVolterra MemoryProofs.FreshPacketStream MemoryProofs.PacketQubitStream
open MemoryProofs.PacketStreamSchedule MemoryProofs.PacketNativeDisorder MemoryProofs.PacketSupport
open MemoryProofs.PacketContactConstruction (chipLift chipLift_apply)
open MemoryProofs.PacketOperatorClock (lift_realDiag)
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

section Conjugation
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

def conjugate (U : Mat Q) (iso : Uᴴ*U=1) : Mat Q →ₐ[ℂ] Mat Q where
  toFun A := push U A
  map_one' := by simp [push,mul_eq_one_comm.mp iso]
  map_zero' := by simp [push]
  map_add' A B := by simp [push,Matrix.mul_add,Matrix.add_mul]
  map_mul' A B := by
    change U*(A*B)*Uᴴ = (U*A*Uᴴ)*(U*B*Uᴴ)
    calc
      _ = U*A*(Uᴴ*U)*B*Uᴴ := by simp only [iso,Matrix.mul_one,Matrix.mul_assoc]
      _ = _ := by noncomm_ring
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one,push,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,mul_eq_one_comm.mp iso]

theorem conjugate_adjoint (U : Mat Q) (iso : Uᴴ*U=1) (A : Mat Q) :
    (conjugate U iso A)ᴴ=conjugate U iso Aᴴ := by
  change (U*A*Uᴴ)ᴴ=U*Aᴴ*Uᴴ
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem conjugate_expect (U : Mat Q) (iso : Uᴴ*U=1) (ρ O : Mat Q) :
    Thermal.expect (conjugate U iso ρ) (conjugate U iso O)=Thermal.expect ρ O := by
  change Thermal.expect (push U ρ) (push U O)=_
  rw [Thermal.transport]
  have h : pull U (push U O)=O := by
    unfold pull push
    calc _ = (Uᴴ*U)*O*(Uᴴ*U) := by noncomm_ring
         _ = _ := by rw [iso,Matrix.one_mul,Matrix.mul_one]
  rw [h]

end Conjugation

variable {I X Z : Type*} [Fintype I] [DecidableEq I]
  [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Chip" => (I → Bool)
local notation "Pair" => ((I → Bool) × (Freq → Bool))
local notation "Joint" n:arg => ((I → Bool) × Registers (Freq → Bool) n)

private theorem lifted_adjoint {P B : Type*} [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    (U : Mat P) : (chipLift (B := B) U)ᴴ=chipLift Uᴴ := by
  simp only [chipLift_apply,CarrierSwap.adj_tensor,Matrix.conjTranspose_one]

private theorem lifted_iso {P B : Type*} [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    (U : Mat P) (iso : Uᴴ*U=1) : (chipLift (B := B) U)ᴴ*chipLift U=1 := by
  rw [lifted_adjoint,← map_mul,iso,map_one]

/-- The whole-register basis map changes the chip basis and flattens
the packet indices exactly once. -/
def basisToNative (C : LabeledBasis rx rz) (n : ℕ) :
    Mat (Joint n) →ₐ[ℂ] Op (Sites I Freq n) Bool :=
  (qubitReindex I Freq n).toAlgHom.comp (conjugate (chipLift C.U) (lifted_iso C.U C.iso))

theorem basisToNative_adjoint (C : LabeledBasis rx rz) (n : ℕ) (A : Mat (Joint n)) :
    (basisToNative rx rz C n A)ᴴ=basisToNative rx rz C n Aᴴ := by
  change (qubitReindex I Freq n _)ᴴ=qubitReindex I Freq n _
  rw [qubitReindex_adjoint]
  apply congrArg (qubitReindex I Freq n)
  exact conjugate_adjoint (chipLift C.U) (lifted_iso C.U C.iso) A

theorem basisToNative_push (C : LabeledBasis rx rz) (n : ℕ) (U ρ : Mat (Joint n)) :
    push (basisToNative rx rz C n U) (basisToNative rx rz C n ρ)=
      basisToNative rx rz C n (push U ρ) := by
  simp only [push,basisToNative_adjoint,map_mul]

theorem basisToNative_expect (C : LabeledBasis rx rz) (n : ℕ) (ρ O : Mat (Joint n)) :
    Thermal.expect (basisToNative rx rz C n ρ) (basisToNative rx rz C n O)=Thermal.expect ρ O := by
  change Thermal.expect (qubitReindex I Freq n _) (qubitReindex I Freq n _)=_
  rw [qubitReindex_expect]
  exact conjugate_expect (chipLift C.U) (lifted_iso C.U C.iso) ρ O

private theorem split_term (C : LabeledBasis rx rz) (g : ℝ) (j : Term rx rz) :
    splitOperator (term rx rz g j) =
      push (chipLift C.U) (termInBasis rx rz C g j) := by
  let D := joint (J := Freq) C.U
  have eq : term rx rz g j=D*termInBasis rx rz C g j*Dᴴ := by
    rw [← term_basis_action rx rz C g j,Matrix.mul_assoc,joint_onto C.U C.onto,Matrix.mul_one]
  rw [eq,split_joint_product rx rz,push,lifted_adjoint]

/-- The decoded term at every active phase equals the actual physical
term after one shared chip basis change on the whole joint register. -/
theorem native_basis_term (C : LabeledBasis rx rz) (g : ℝ) (n : ℕ) (j : Fin n × Term rx rz) :
    basisToNative rx rz C n (terms (termInBasis rx rz C g) n j) =
      nativeTerms (term rx rz g) n j := by
  change qubitReindex I Freq n (push (chipLift C.U) (liftPhase n j.1 (termInBasis rx rz C g j.2))) =
    qubitReindex I Freq n (liftPhase n j.1 (splitOperator (term rx rz g j.2)))
  rw [split_term rx rz C g j.2]
  apply congrArg (qubitReindex I Freq n)
  simp only [push,lifted_adjoint,map_mul,liftPhase_chip]

/-- The native synchronized comparison circuit is the image of the
decoded CSS mesh used by the compensated syndrome-charge proof. -/
theorem native_mesh_in_basis (C : LabeledBasis rx rz) (g dt : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ) :
    let P := packetMesh r (packets blocks dt n)
    meshProduct (nativeTerms (term rx rz g) n) P =
      basisToNative rx rz C n (meshProduct (terms (termInBasis rx rz C g) n) P) := by
  dsimp only
  have h : basisToNative rx rz C n ∘ terms (termInBasis rx rz C g) n =
      nativeTerms (term rx rz g) n := funext (native_basis_term rx rz C g n)
  rw [map_meshProduct,h]

local instance termDecidableEq : DecidableEq (Term rx rz) := Classical.decEq _

/-- A static chip field and the exact physical schedule can be expressed
using the same coordinates as the basis mesh, throughout the hold. -/
theorem native_disordered_in_basis (C : LabeledBasis rx rz) (g dt : ℝ)
    (blocks : List (Finset (Term rx rz))) (n : ℕ) (V : Mat Chip) (t : ℝ) :
    let P := packets blocks dt n
    let V' := C.Uᴴ*V*C.U
    propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n)
        (qubitReindex I Freq n (chipLift V))) P) t =
      basisToNative rx rz C n (propagate (physicalSchedule (physicalPhase
        (terms (termInBasis rx rz C g) n) (chipLift V')) P) t) := by
  dsimp only
  rw [map_physicalEndpoint]
  have h : basisToNative rx rz C n ∘ terms (termInBasis rx rz C g) n =
      nativeTerms (term rx rz g) n :=
    funext (native_basis_term rx rz C g n)
  rw [h]
  have v : basisToNative rx rz C n (chipLift (C.Uᴴ*V*C.U))=qubitReindex I Freq n (chipLift V) := by
    change qubitReindex I Freq n (push (chipLift C.U) (chipLift (C.Uᴴ*V*C.U))) = _
    apply congrArg (qubitReindex I Freq n)
    rw [push,lifted_adjoint,← map_mul,← map_mul]
    apply congrArg (chipLift (B := Registers (Freq → Bool) n))
    calc
      _ = (C.U*C.Uᴴ)*V*(C.U*C.Uᴴ) := by noncomm_ring
      _ = V := by rw [C.onto,Matrix.one_mul,Matrix.mul_one]
  rw [v]

/-- Each unit-penalty check in the joint energy observable has its
actual physical check patch after changing to native qubit coordinates. -/
theorem native_check_local (C : LabeledBasis rx rz) (g : ℝ) (n : ℕ)
    (k : Fin n) (c : X ⊕ Z) :
    let f := fun i : Joint n => if CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label i.1) c then (1:ℝ) else 0
    basisToNative rx rz C n (Diagonal.realDiag f) ∈
      algebra Bool ((termPatch rx rz (.inl c)).map (phaseSite k)) := by
  dsimp only
  let value := fun i : Chip => if CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label i) c then (1:ℝ) else 0
  have h : terms (termInBasis rx rz C g) n (k,.inl c)=
      Diagonal.realDiag (fun i : Joint n => value i.1) := by
    change liftPhase n k (Diagonal.realDiag (fun i : Pair => value i.1))=_
    rw [← lift_realDiag value,liftPhase_chip,lift_realDiag]
  rw [← h,native_basis_term]
  exact native_term_local rx rz g n (k,.inl c)

end
end MemoryProofs.CSSResonantCoordinates

import MemoryProofs.PacketQubitStream
import MemoryProofs.PacketCharge

namespace MemoryProofs.PacketStreamCharge
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketThermalReturn
open MemoryProofs.FreshPacketStream MemoryProofs.PacketStreamSchedule MemoryProofs.PacketQubitStream
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolSubdivision
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {S B J : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

/-- The joint charge for a check uses the product of its compensating
signs on all retained packet slices. -/
def streamSign (b : B → ℝ) (n : ℕ) (x : Registers B n) : ℝ :=
  ∏ k : Fin n, b (registerChart B n x k)

omit [Fintype B] [DecidableEq B] in
theorem streamSign_nonzero (b : B → ℝ) (nonzero : ∀ k, b k ≠ 0)
    (n : ℕ) (x : Registers B n) :
    streamSign b n x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => nonzero _)

/-- A one-packet compensating sign charge remains conserved after
inserting the operator at its selected active phase. -/
theorem liftPhase_charge (A : Mat (S × B)) (c : S → ℝ) (b : B → ℝ)
    (one : Commute (Diagonal.realDiag fun i : S × B => c i.1*b i.2) A)
    (n : ℕ) (k : Fin n) :
    Commute (Diagonal.realDiag fun i : S × Registers B n => c i.1*streamSign b n i.2)
      (liftPhase n k A) := by
  show _*_ = _*_
  ext x y
  rw [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,liftPhase_entry]
  by_cases eq : ∀ j : Fin n, j ≠ k → registerChart B n x.2 j=registerChart B n y.2 j
  · let r := fun z : Registers B n => ∏ j ∈ univ.erase k, b (registerChart B n z j)
    have hrest : r x.2=r y.2 := by
      apply prod_congr rfl
      intro j hj
      rw [eq j (mem_erase.mp hj).1]
    have prod (z : Registers B n) :
        streamSign b n z=b (registerChart B n z k)*r z :=
      (mul_prod_erase _ _ (mem_univ k)).symm
    have h := congrFun (congrFun one.eq (x.1,registerChart B n x.2 k)) (y.1,registerChart B n y.2 k)
    simp only [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_mul] at h
    simp only [if_pos eq,mul_one,prod,hrest,Complex.ofReal_mul]
    calc
      _ = (((c x.1:ℂ)*(b (registerChart B n x.2 k):ℂ))*
        A (x.1,registerChart B n x.2 k) (y.1,registerChart B n y.2 k))*(r y.2:ℂ) := by ring
      _ = _ := by rw [h]; ring
  · simp only [if_neg eq,mul_zero,zero_mul]

/-- Every block in the physical-phase mesh, including refined packet
steps, preserves the original chip sign after thermal compression. -/
theorem mesh_stream_charge (H : J → Mat (S × B)) (blocks : List (Finset J))
    (c : S → ℝ) (b : B → ℝ) (nonzero : ∀ k, b k ≠ 0)
    (comm : ∀ j, Commute (Diagonal.realDiag fun i : S × B => c i.1*b i.2) (H j))
    (dt β : ℝ) (n r : ℕ) (ω : B → ℝ)
    (f : S × Registers B n → ℝ) :
    Commute (Diagonal.realDiag c)
      (thermalCompress (streamEnergy ω n) β
        (pull (meshProduct (terms H n) (packetMesh r (packets blocks dt n))) (Diagonal.realDiag f))) :=
  mesh_loaded_charge _ _ _ β f c (streamSign b n) (streamSign_nonzero b nonzero n)
    (fun j => liftPhase_charge (H j.2) c b (comm j.2) n j.1)

end
end MemoryProofs.PacketStreamCharge

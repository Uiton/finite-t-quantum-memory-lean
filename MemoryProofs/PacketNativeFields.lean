import MemoryProofs.DecodedMovingPath
import MemoryProofs.CSSPacketSchedule

namespace MemoryProofs.PacketNativeFields
open Matrix Finset MemoryProofs.Thermal MemoryProofs.ModeTensor MemoryProofs.PacketSupport
open MemoryProofs.PacketContactConstruction (chipLift chipLift_apply)
open MemoryProofs.PacketQubitStream MemoryProofs.PacketStreamSchedule MemoryProofs.FreshPacketStream
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

/-- A single-site operator has its original norm bound on the whole
native spin register. All other sites are identity factors. -/
theorem local_norm (j : X) (A : Mat K) : ‖localOp j A‖≤‖A‖ := by
  let e := Equiv.funSplitAt j K
  let T := chipLift (B := {i : X // i ≠ j} → K) A
  have form : localOp j A=Matrix.reindex e.symm e.symm T := by
    ext x y
    change (∏ i, (if j=i then A else 1) (x i) (y i)) =
      A (x j) (y j)*(1 : Mat ({i : X // i ≠ j} → K)) (fun i => x i) (fun i => y i)
    by_cases h : (fun i : {i : X // i ≠ j} => x i)=(fun i : {i : X // i ≠ j} => y i)
    · rw [Matrix.one_apply,if_pos h,mul_one,prod_eq_single j]
      · simp
      · intro i _ hi
        have hxy := congrFun h ⟨i,hi⟩
        simp [Ne.symm hi,Matrix.one_apply,hxy]
      · simp
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [Matrix.one_apply,if_neg h,mul_zero]
      apply prod_eq_zero (mem_univ (i:X))
      simp [Matrix.one_apply,Ne.symm i.property,hi]
  rw [form]
  exact (MemoryProofs.DecodedMovingPath.reindex_norm_le e.symm T).trans (PacketOperatorClock.lift_norm A)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Static arbitrary single-qubit Hermitian fields extend to the actual
enlarged register with zero terms on private packet sites. The physical
generator uses exactly their original norms and supports. -/
theorem chip_field_extension {n : ℕ} (k : Fin n)
    (V : I → Mat Bool) (herm : ∀ i, (V i)ᴴ=V i)
    (ε : ℝ) (he : 0≤ε) (bound : ∀ i, ‖V i‖≤ε) :
    let embed : Sites I J n → Op (Sites I J n) Bool :=
      Sum.elim (fun i => localOp (.inl i) (V i)) (fun _ => 0)
    (∑ s, embed s)=qubitReindex I J n (chipLift (∑ i, localOp i (V i))) ∧
    (∀ s, (embed s)ᴴ=embed s) ∧
    (∀ s, ‖embed s‖≤ε) ∧
    (∀ s, embed s ∈ algebra Bool {s}) := by
  intro embed
  have site_lift (i : I) :
      qubitReindex I J n (chipLift (localOp i (V i))) =
        localOp (.inl i : Sites I J n) (V i) := by
    have h := nativeLift_site (J := J) k (.inl i : I ⊕ J) (V i)
    have s : splitOperator (localOp (.inl i : I ⊕ J) (V i)) = chipLift (localOp i (V i)) :=
      CSSJointBasis.lift_chip_site i (V i)
    change qubitReindex I J n (liftPhase n k (splitOperator (localOp (.inl i : I ⊕ J) (V i)))) =
      localOp (.inl i : Sites I J n) (V i) at h
    rwa [s,liftPhase_chip] at h
  refine ⟨?_,?_,?_,?_⟩
  · rw [Fintype.sum_sum_type,map_sum,map_sum]
    simp [embed,site_lift]
  · rintro (i|j)
    · change (localOp (.inl i : Sites I J n) (V i))ᴴ=localOp (.inl i) (V i)
      rw [local_adjoint,herm]
    · simp [embed]
  · rintro (i|j)
    · exact (local_norm (.inl i : Sites I J n) (V i)).trans (bound i)
    · simpa [embed] using he
  · rintro (i|j)
    · exact site _ (mem_singleton_self _) _
    · exact (algebra Bool _).zero_mem

end
end MemoryProofs.PacketNativeFields

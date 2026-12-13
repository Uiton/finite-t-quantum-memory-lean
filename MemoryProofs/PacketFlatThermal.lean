import MemoryProofs.PacketProductCones
import MemoryProofs.CSSResonantCoordinates

namespace MemoryProofs.PacketFlatThermal
open Matrix Finset MemoryProofs.Thermal MemoryProofs.ResonantPackets
open MemoryProofs.PacketSupport MemoryProofs.PacketThermalReturn MemoryProofs.PacketQubitStream
open MemoryProofs.FreshPacketStream MemoryProofs.PacketProductCones
open MemoryProofs.PacketContactConstruction (chipLift chipLift_apply)
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Flat (J : Type*) (n : ℕ) := Fin n × J

def packetChart (J : Type*) (n : ℕ) : (Flat J n → Bool) ≃ Registers (J → Bool) n :=
  (Equiv.curry (Fin n) J Bool).trans (registerChart (J → Bool) n).symm

def flatEnergy (ω : J → ℝ) (n : ℕ) (l : Flat J n) (b : Bool) : ℝ :=
  PrivatePacket.spinEnergy (ω l.2) b

omit [DecidableEq J] in
theorem sum_energy (ω : J → ℝ) (n : ℕ) (x : Registers (J → Bool) n) :
    streamEnergy (PrivatePacket.energy ω) n x =
      ∑ k : Fin n, ∑ j, PrivatePacket.spinEnergy (ω j) (registerChart (J → Bool) n x k j) := by
  induction n with
  | zero => simp [streamEnergy]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [registerChart,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,streamEnergy,pairEnergy]
    exact congrArg (fun v => PrivatePacket.energy ω x.1+v) (ih x.2)

omit [DecidableEq J] in
theorem flat_energy (ω : J → ℝ) (n : ℕ) (x : Flat J n → Bool) :
    streamEnergy (PrivatePacket.energy ω) n (packetChart J n x) = siteSum (flatEnergy ω n) x := by
  rw [sum_energy,siteSum,Fintype.sum_prod_type]
  have get (k : Fin n) : registerChart (J → Bool) n (packetChart J n x) k=fun j => x (k,j) := by
    change registerChart (J → Bool) n ((registerChart (J → Bool) n).symm (fun k j => x (k,j))) k=_
    rw [Equiv.apply_symm_apply]
  simp only [get,flatEnergy]

theorem flat_probability (ω : J → ℝ) (β : ℝ) (n : ℕ) (x : Flat J n → Bool) :
    probability (streamEnergy (PrivatePacket.energy ω) n) β (packetChart J n x) =
      probability (siteSum (flatEnergy ω n)) β x := by
  unfold probability
  rw [flat_energy]
  have sum : (∑ y, Real.exp (-β*siteSum (flatEnergy ω n) y)) =
      ∑ y, Real.exp (-β*streamEnergy (PrivatePacket.energy ω) n y) :=
    Fintype.sum_equiv (packetChart J n) _ _ (fun y => by rw [flat_energy])
  rw [sum]

/-- The regrouped fresh-packet Gibbs trace is the product Gibbs trace
on the actual indexed private spins. -/
theorem compressed_reindex (ω : J → ℝ) (β : ℝ) (n : ℕ)
    (A : Mat ((I → Bool) × Registers (J → Bool) n)) :
    compress (flatEnergy ω n) β (qubitReindex I J n A) =
      thermalCompress (streamEnergy (PrivatePacket.energy ω) n) β A := by
  ext x y
  change (∑ k : Flat J n → Bool, (probability (siteSum (flatEnergy ω n)) β k:ℂ)*
      A (x,packetChart J n k) (y,packetChart J n k)) =
    ∑ k : Registers (J → Bool) n,
      (probability (streamEnergy (PrivatePacket.energy ω) n) β k:ℂ)*A (x,k) (y,k)
  exact Fintype.sum_equiv (packetChart J n) _ _ (fun k => by rw [flat_probability])

/-- Packet compression commutes with a chip-only change of basis. -/
theorem thermalCompress_chip_push {S B : Type*} [Fintype S] [DecidableEq S]
    [Fintype B] [DecidableEq B] (b : B → ℝ) (β : ℝ)
    (U : Mat S) (A : Mat (S × B)) :
    thermalCompress b β (push (chipLift U) A)=push U (thermalCompress b β A) := by
  have left (V : Mat S) (O : Mat (S × B)) :
      thermalCompress b β (chipLift V * O)=V*thermalCompress b β O := by
    ext i j
    simp only [thermalCompress,Matrix.mul_apply,Fintype.sum_prod_type,chipLift_apply,
      Matrix.kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have entry (x : B) (y : S) :
        (∑ z : B, if x=z then V i y * O (y,z) (j,x) else 0)=V i y*O (y,x) (j,x) := by
      rw [sum_eq_single x]
      · simp
      · intro z _ hz
        simp [hz.symm]
      · simp
    simp only [entry,mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro t _
    ring
  have right (V : Mat S) (O : Mat (S × B)) :
      thermalCompress b β (O*chipLift V)=thermalCompress b β O*V := by
    ext i j
    simp only [thermalCompress,Matrix.mul_apply,Fintype.sum_prod_type,chipLift_apply,
      Matrix.kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    have entry (x : B) (y : S) :
        (∑ z : B, if z=x then O (i,x) (y,z)*V y j else 0)=O (i,x) (y,x)*V y j := by
      rw [sum_eq_single x]
      · simp
      · intro z _ hz
        simp [hz]
      · simp
    simp only [entry,mul_sum,sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro t _
    ring
  unfold push
  rw [show (chipLift (B := B) U)ᴴ=chipLift Uᴴ by
    simp only [chipLift_apply,CarrierSwap.adj_tensor,Matrix.conjTranspose_one],right,left]

end
end MemoryProofs.PacketFlatThermal

import MemoryProofs.PacketReplayHamiltonian
import MemoryProofs.SwapTransport

namespace MemoryProofs.PacketPairOrbit

open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PacketIntegerReplay MemoryProofs.PacketReplayHamiltonian
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev Joint := Fin 4 × Fin 4
abbrev OrbitLabel := Fin 4

private def count (x : ℕ) : ℕ := x%2+(x/2)%2

def energyIndex (x : Joint) : Pair :=
  ⟨4*(count x.1.val%2)+x.2.val,by have hb := x.2.isLt; omega⟩

/-- The outgoing bath word determines the applied chip mask because
every interaction toggles the same physical bit on both the chip and
the bath. Their XOR therefore labels a stationary block. -/
def orbitLabel (x : Joint) : OrbitLabel :=
  ⟨(x.1.val ^^^ x.2.val)%4, Nat.mod_lt _ (by decide)⟩

private def flip (x : Fin 4) (k : ℕ) : Fin 4 :=
  ⟨(x.val ^^^ (2^k))%4, Nat.mod_lt _ (by decide)⟩

private def jointInt (arm : Arm) (i j : Joint) : ℤ :=
  let s := count j.1.val%2
  let b := j.2.val
  if i=j then (2*(s+count b):ℕ)
  else if (List.range 2).any (fun k =>
    i == (flip j.1 k,flip j.2 k) && (arm == .suddenXX || !(s == b/(2^k)%2))) then 1 else 0

/-- The clean joint mask Hamiltonian retains both physical chip bits
and both bath bits. The arms differ only in the allowed flips. -/
def jointHamiltonian (arm : Arm) : Mat Joint :=
  fun i j => ((jointInt arm i j:ℤ):ℂ)/2

private def incidence (a : OrbitLabel) (i : Joint) (j : Pair) : ℤ :=
  if orbitLabel i=a ∧ energyIndex i=j then 1 else 0

def orbitColumn (a : OrbitLabel) : Matrix Joint Pair ℂ :=
  fun i j => (incidence a i j:ℂ)

private theorem block_integer (arm : Arm) :
    ∀ (a : OrbitLabel) (i : Joint) (j : Pair),
      (∑ k : Joint, jointInt arm i k*incidence a k j)=
        ∑ k : Pair, incidence a i k*h2 arm k.val j.val := by
  cases arm <;> decide

/-- The published syndrome/bath Hamiltonian is exactly the joint
Hamiltonian on every retained XOR orbit. -/
theorem block_hamiltonian (arm : Arm) (a : OrbitLabel) :
    jointHamiltonian arm*orbitColumn a=orbitColumn a*pairHamiltonian arm := by
  ext i j
  have q := congrArg (fun x : ℤ => (x:ℂ)*(2:ℂ)⁻¹) (block_integer arm a i j)
  simp only [Int.cast_sum,Int.cast_mul,sum_mul] at q
  simp only [jointHamiltonian,orbitColumn,pairHamiltonian,Matrix.mul_apply,div_eq_mul_inv]
  convert q using 1 <;>
    apply sum_congr rfl <;>
    intro k _ <;> ring

private theorem same_label_and_index :
    ∀ i j : Joint, orbitLabel i=orbitLabel j → energyIndex i=energyIndex j → i=j := by
  decide

private theorem power_intertwines {P Q : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (A : Mat P) (B : Mat Q) (V : Matrix P Q ℂ) (eq : A*V=V*B) (n : ℕ) :
    A^n*V=V*B^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,Matrix.mul_assoc (A^n) A,eq,← Matrix.mul_assoc (A^n) V,ih,Matrix.mul_assoc]

private theorem exponential_intertwines {P Q : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (A : Mat P) (B : Mat Q) (V : Matrix P Q ℂ) (eq : A*V=V*B) :
    NormedSpace.exp ℂ A*V=V*NormedSpace.exp ℂ B := by
  let L : Mat Q →L[ℂ] Matrix P Q ℂ :=
    LinearMap.toContinuousLinearMap {
      toFun := fun X => V*X
      map_add' := fun X Y => Matrix.mul_add V X Y
      map_smul' := fun r X => Matrix.mul_smul V r X }
  let R : Mat P →L[ℂ] Matrix P Q ℂ :=
    LinearMap.toContinuousLinearMap {
      toFun := fun X => X*V
      map_add' := fun X Y => Matrix.add_mul X Y V
      map_smul' := fun r X => Matrix.smul_mul r X V }
  change R (NormedSpace.exp ℂ A)=L (NormedSpace.exp ℂ B)
  simp only [NormedSpace.exp_eq_tsum]
  rw [R.map_tsum (NormedSpace.expSeries_summable' A),L.map_tsum (NormedSpace.expSeries_summable' B)]
  congr 1
  funext n
  simp only [map_smul]
  congr 1
  exact power_intertwines A B V eq n

/-- The clean physical joint unitary has the published orbit matrix
entries, and all matrix elements between distinct XOR labels vanish. -/
theorem actual_pair_entries (arm : Arm) (i j : Joint) (t : ℝ) :
    evolution (jointHamiltonian arm) t i j=
      if orbitLabel i=orbitLabel j then
        evolution (pairHamiltonian arm) t (energyIndex i) (energyIndex j)
      else 0 := by
  let a := orbitLabel j
  let V := orbitColumn a
  let U := evolution (jointHamiltonian arm) t
  let W := evolution (pairHamiltonian arm) t
  have inter : U*V=V*W := by
    unfold U W evolution
    apply exponential_intertwines
    rw [Matrix.smul_mul,Matrix.mul_smul,block_hamiltonian]
  have on (k : Joint) : V k (energyIndex j)=if k=j then 1 else 0 := by
    have equivalent : orbitLabel k=a ∧ energyIndex k=energyIndex j ↔ k=j :=
      ⟨fun h => same_label_and_index k j h.1 h.2,fun h => by simp [h,a]⟩
    simp [V,orbitColumn,incidence,equivalent]
  have lhs : (U*V) i (energyIndex j)=U i j := by
    simp [Matrix.mul_apply,on,mul_ite]
  have rhs : (V*W) i (energyIndex j)=
      if orbitLabel i=a then W (energyIndex i) (energyIndex j) else 0 := by
    by_cases e : orbitLabel i=a <;>
      simp [V,orbitColumn,incidence,Matrix.mul_apply,e,ite_mul,eq_comm]
  have entry := congrFun (congrFun inter i) (energyIndex j)
  rwa [lhs,rhs] at entry

/-- Apply the same two-bit flip mask to the chip register and outgoing
bath word. -/
def translatedPair (m : Fin 4) (j : Joint) : Joint :=
  ((⟨(j.1.val ^^^ m.val)%4, Nat.mod_lt _ (by decide)⟩),
   (⟨(j.2.val ^^^ m.val)%4, Nat.mod_lt _ (by decide)⟩))

private theorem translated_orbit :
    ∀ (m : Fin 4) (j : Joint), orbitLabel (translatedPair m j)=orbitLabel j := by decide

theorem actual_pair_flip (arm : Arm) (m : Fin 4) (j : Joint) :
    evolution (jointHamiltonian arm) 1 (translatedPair m j) j =
      evolution (pairHamiltonian arm) 1 (energyIndex (translatedPair m j)) (energyIndex j) := by
  rw [actual_pair_entries,if_pos (translated_orbit m j)]

/-- The replay's integer row and column indices are the same indices
selected by the physical orbit unitary. -/
theorem replay_pair_indices : ∀ (m : Fin 4) (j : Joint),
    (energyIndex j).val=4*(count j.1.val%2)+j.2.val ∧
    (energyIndex (translatedPair m j)).val=
      4*((count j.1.val%2) ^^^ (count m.val%2))+(m.val ^^^ j.2.val) := by decide

/-- The product bath has excited probability 1/16 on each input spin. -/
def thermalWeight (b : Fin 4) : ℝ := ((15^(2-count b.val):ℕ):ℝ)/256

/-- With the physical two-spin Gibbs input, the clipped Taylor
probabilities give a lower bound for the actual clean mask transition. -/
theorem thermal_pair_lower (arm : Arm) (input mask : Fin 4) :
    let H := pairHamiltonian arm
    let K := DrivenContour.Chip.negI • H
    let P := ∑ k ∈ range 43, ((k.factorial:ℝ)⁻¹) • K^k
    let r := 4^43/(Nat.factorial 43:ℝ)
    (∑ b : Fin 4, thermalWeight b*
      max 0 (‖P (energyIndex (translatedPair mask (input,b))) (energyIndex (input,b))‖^2-r*(2+r))) ≤
      ∑ b : Fin 4, thermalWeight b*
        ‖evolution (jointHamiltonian arm) 1 (translatedPair mask (input,b)) (input,b)‖^2 := by
  intro H K P r
  apply sum_le_sum
  intro b _
  rw [actual_pair_flip]
  exact mul_le_mul_of_nonneg_left (actual_pair_lower arm _ _) (by unfold thermalWeight; positivity)

end
end MemoryProofs.PacketPairOrbit

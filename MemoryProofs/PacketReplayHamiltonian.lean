import MemoryProofs.PacketIntegerReplay
import MemoryProofs.PacketIntegerTail
import MemoryProofs.PhysicalCNOT

namespace MemoryProofs.PacketReplayHamiltonian

open Matrix MemoryProofs.Thermal MemoryProofs.PhysicalCNOT MemoryProofs.Gibbs
open MemoryProofs.PacketIntegerReplay
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

abbrev Pair := Fin 8

/-- The same physical matrix used for the exact integer polynomial,
now acting on the complex two-spin-packet Hilbert space. -/
def pairHamiltonian (arm : Arm) : Mat Pair :=
  fun i j => (h2 arm i.val j.val:ℂ)/2

private theorem h2_symmetric (arm : Arm) :
    ∀ i j : Pair, h2 arm i.val j.val=h2 arm j.val i.val := by
  cases arm <;> decide

theorem pair_hermitian (arm : Arm) : (pairHamiltonian arm)ᴴ=pairHamiltonian arm := by
  ext i j
  simp [Matrix.conjTranspose_apply,pairHamiltonian,Complex.star_def,h2_symmetric arm j i]

private def energy (i : Pair) : ℕ := i.val/4+i.val%2+(i.val/2)%2

private def partner (k : Bool) (i : Pair) : Pair :=
  ⟨(i.val ^^^ (if k then 6 else 5))%8,Nat.mod_lt _ (by decide)⟩

private def allow (arm : Arm) (k : Bool) (i : Pair) : Bool :=
  arm == .suddenXX || !(i.val/4==(i.val/(if k then 2 else 1))%2)

private theorem partner_twice (k : Bool) : Function.Involutive (partner k) := by
  change ∀ i : Pair, partner k (partner k i)=i
  cases k <;> decide

private def permutation (k : Bool) : Mat Pair :=
  mono (partner k) (fun _ => 1)

private def contact (arm : Arm) (k : Bool) : Mat Pair :=
  Matrix.diagonal (fun i => if allow arm k i then 1 else 0)*permutation k

private theorem h2_entries (arm : Arm) :
    ∀ i j : Pair,
      h2 arm i.val j.val=
        (if i=j then (2*energy i:ℕ) else 0)+(if j=partner false i ∧ allow arm false i then 1 else 0)+
          (if j=partner true i ∧ allow arm true i then 1 else 0) := by
  cases arm <;> decide

private theorem matrix_split (arm : Arm) :
    pairHamiltonian arm =
      Matrix.diagonal (fun i => (energy i:ℂ))+
        (2:ℂ)⁻¹ • contact arm false+(2:ℂ)⁻¹ • contact arm true := by
  ext i j
  rw [pairHamiltonian,h2_entries]
  have diag :
      ((((if i=j then 2*energy i else 0):ℕ):ℤ):ℂ)=
        2*(if i=j then (energy i:ℂ) else 0) := by
    by_cases h : i=j <;> simp [h]
  have letter (k : Bool) :
      ((if j=partner k i ∧ allow arm k i then 1 else 0:ℤ):ℂ)=
        (if allow arm k i then (1:ℂ) else 0)*(if j=partner k i then 1 else 0) := by
    by_cases e : j=partner k i <;> cases a : allow arm k i <;> simp [e,a]
  simp only [Int.cast_add,diag,letter,Matrix.add_apply,Matrix.diagonal_apply,Matrix.smul_apply,
    smul_eq_mul,contact,Matrix.diagonal_mul,permutation,mono]
  ring

private theorem contact_norm (arm : Arm) (k : Bool) : ‖contact arm k‖≤1 := by
  have U : (permutation k)ᴴ*permutation k=1 := by
    unfold permutation
    rw [mono_herm _ _ (partner_twice k) (by simp),mono_mul,← mono_id]
    simp only [one_mul]
    exact congrArg (fun f : Pair → Pair => mono f (fun _ => 1)) (funext (partner_twice k))
  have proj := MemoryProofs.Diagonal.diag_norm_le
    (fun i : Pair => if allow arm k i then (1:ℂ) else 0) (c := 1) zero_le_one
    (fun i => by cases h : allow arm k i <;> simp [h])
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_one₀ proj (norm_nonneg _) (MemoryProofs.Diagonal.norm_unitary_le U))

/-- Both exact 8 by 8 Hamiltonians in the source certificate have
operator norm at most four. The bound keeps the two actual allowed-flip
masks separately as partial isometries. -/
theorem pair_norm (arm : Arm) : ‖pairHamiltonian arm‖≤4 := by
  have maxE : ∀ i : Pair, energy i≤3 := by decide
  have D := MemoryProofs.Diagonal.diag_norm_le (fun i => (energy i:ℂ)) (c := 3) (by norm_num)
    (fun i => by simpa using (show (energy i:ℝ)≤3 by exact_mod_cast maxE i))
  have term (k : Bool) : ‖(2:ℂ)⁻¹ • contact arm k‖≤1/2 := by
    rw [norm_smul, norm_inv, show ‖(2:ℂ)‖=2 by norm_num, ← one_div]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left (contact_norm arm k)
      (by norm_num : (0:ℝ)≤1/2))
  rw [matrix_split]
  refine (norm_add_le _ _).trans ?_
  linarith [(norm_add_le (Matrix.diagonal fun i => (energy i:ℂ)) ((2:ℂ)⁻¹ • contact arm false)),
    D,term false,term true]

/-- The same two explicitly checked Hamiltonians satisfy the absolute
42nd-order unitary remainder used by the published arithmetic. -/
theorem actual_pair_taylor (arm : Arm) :
    let H := pairHamiltonian arm
    let K := DrivenContour.Chip.negI • H
    ‖evolution H 1-(∑ k ∈ Finset.range 43, ((k.factorial:ℝ)⁻¹) • K^k)‖≤4^43/(Nat.factorial 43:ℝ) :=
  PacketIntegerTail.degree_42 _ (pair_hermitian arm) (pair_norm arm)

/-- For either actual Hamiltonian, the clipped and padded squared Taylor
entries are lower probabilities for the real unitary collision. -/
theorem actual_pair_lower (arm : Arm) (i j : Pair) :
    let H := pairHamiltonian arm
    let K := DrivenContour.Chip.negI • H
    let Q := ∑ k ∈ Finset.range 43, ((k.factorial:ℝ)⁻¹) • K^k
    let r := 4^43/(Nat.factorial 43:ℝ)
    max 0 (‖Q i j‖^2-r*(2+r)) ≤ ‖evolution H 1 i j‖^2 := by
  intro H K Q r
  have t : ‖evolution H 1-Q‖≤r := actual_pair_taylor arm
  have normU : ‖evolution H 1‖≤1 :=
    MemoryProofs.Diagonal.norm_unitary_le (mul_eq_one_comm.mp (evolution_unitary H (pair_hermitian arm) 1))
  have bound := (OrderedVolume.entry_le_norm (evolution H 1) i j).trans normU
  have diff : ‖evolution H 1 i j-Q i j‖≤r :=
    (OrderedVolume.entry_le_norm (evolution H 1-Q) i j).trans t
  exact max_le (sq_nonneg _) (PacketIntegerTail.squared_modulus_padding _ _ _ bound diff)

end
end MemoryProofs.PacketReplayHamiltonian

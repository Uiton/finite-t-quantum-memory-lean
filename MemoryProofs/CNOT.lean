import MemoryProofs.Diagonal
import Mathlib.Data.ZMod.Basic
namespace MemoryProofs.CNOT
open Matrix MemoryProofs.Diagonal
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section
abbrev Bit := ZMod 2
abbrev Pair := Bit × Bit
def bit (a : Bit) : ℕ := if a = 0 then 0 else 1
def row (xCheck : Bool) (v : Pair) : Pair :=
  if xCheck then (v.1 + v.2,v.2) else (v.1,v.2+v.1)
def cost (v : Pair) : ℕ := bit v.1 + bit v.2

theorem add_self_bit (x : Bit) : x+x=0 := by fin_cases x <;> decide
theorem row_le (b : Bool) (v : Pair) : cost (row b v) ≤ 2*cost v := by
  rcases v with ⟨u,v⟩
  cases b <;> fin_cases u <;> fin_cases v <;> decide

/-- Computational-basis CNOT is a coordinatewise shear. Its conjugation of an X
translation and its pullback of a Z phase give the two different check rules. -/
abbrev Bits (I : Type*) := I → Bit
def gate {I : Type*} (v : Bits I × Bits I) := (v.1,v.2+v.1)
theorem gate_involutive {I : Type*} (v : Bits I × Bits I) : gate (gate v)=v := by
  apply Prod.ext
  · rfl
  · ext i; simp [gate, add_assoc, add_self_bit]
theorem conjugate_translation {I : Type*} (v d : Bits I × Bits I) :
    gate (gate v + d) = v + gate d := by
  apply Prod.ext
  · rfl
  · ext i
    change (v.2 i + v.1 i + d.2 i) + (v.1 i + d.1 i) = v.2 i + (d.2 i + d.1 i)
    calc _ = v.2 i + (d.2 i + d.1 i) + (v.1 i + v.1 i) := by abel
         _ = _ := by rw [add_self_bit,add_zero]
theorem conjugate_phase {I : Type*} (l r : Bits I →+ Bit) (v : Bits I × Bits I) :
    l (gate v).1 + r (gate v).2 = (l+r) v.1 + r v.2 := by
  simp [gate]; abel

theorem aligned_check {I : Type*} (h : Bits I →+ Bit) (u v : Bits I) :
    (h (u+v), h v) = row true (h u,h v) ∧
    (h u, h (v+u)) = row false (h u,h v) := by simp [row]

variable {J Ω : Type*} [Fintype J]
def energy (s : J → Pair) : ℝ := ∑ i, (cost (s i) : ℝ)
def after (kind : J → Bool) (s : J → Pair) : J → Pair := fun i => row (kind i) (s i)
theorem energy_le (kind : J → Bool) (s : J → Pair) : energy (after kind s) ≤ 2*energy s := by
  unfold energy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast row_le (kind i) (s i)

variable [Fintype Ω] [DecidableEq Ω]
def compatible (G : Matrix Ω Ω ℂ) (s : Ω → J → Pair) (kind : J → Bool) : Prop :=
  ∀ r c, G r c ≠ 0 → s r = after kind (s c)

/-- Off-diagonal blocks may act arbitrarily inside degenerate syndrome spaces. -/
theorem through_diag {G : Matrix Ω Ω ℂ} {e f : Ω → ℝ}
    (support : ∀ i j, G i j ≠ 0 → e i = f j) : realDiag e * G = G * realDiag f := by
  ext i j; simp only [realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases z : G i j=0
  · simp [z]
  · rw [support i j z]; exact mul_comm _ _

theorem conjugate_energy {G : Matrix Ω Ω ℂ} (unitary : Gᴴ*G=1)
    {s : Ω → J → Pair} {kind : J → Bool} (h : compatible G s kind) :
    Gᴴ * realDiag (fun i => energy (s i)) * G = realDiag (fun i => energy (after kind (s i))) := by
  rw [Matrix.mul_assoc,through_diag (fun i j n => congrArg energy (h i j n)),
      ← Matrix.mul_assoc,unitary,Matrix.one_mul]

/-- Loewner order is expressed by positive semidefiniteness of the difference. -/
theorem double_energy {G : Matrix Ω Ω ℂ} (unitary : Gᴴ*G=1)
    {s : Ω → J → Pair} {kind : J → Bool} (h : compatible G s kind) :
    (2 • realDiag (fun i => energy (s i)) - Gᴴ*realDiag (fun i => energy (s i))*G).PosSemidef := by
  rw [conjugate_energy unitary h]
  have eq : 2 • realDiag (fun i => energy (s i)) = realDiag (fun i => 2*energy (s i)) := by
    unfold realDiag; rw [← Matrix.diagonal_smul]; apply congrArg Matrix.diagonal; funext i
    simp [two_smul,two_mul]
  rw [eq]
  exact realDiag_mono fun i => energy_le kind (s i)

theorem commuting_energy {G : Matrix Ω Ω ℂ} (unitary : Gᴴ*G=1)
    {s : Ω → J → Pair} {kind : J → Bool} (h : compatible G s kind) :
    Commute (Gᴴ*realDiag (fun i => energy (s i))*G) (realDiag (fun i => energy (s i))) := by
  rw [conjugate_energy unitary h]
  show _ * _ = _ * _
  simp [realDiag, Matrix.diagonal_mul_diagonal, mul_comm]

theorem imaginary_time {G : Matrix Ω Ω ℂ} (unitary : Gᴴ*G=1)
    {s : Ω → J → Pair} {kind : J → Bool} (h : compatible G s kind) {β : ℝ} (hb : 0 ≤ β) :
    ‖NormedSpace.exp ℂ ((β : ℂ) • realDiag (fun i => energy (s i))) * G *
      NormedSpace.exp ℂ (((-2*β : ℝ) : ℂ) • realDiag (fun i => energy (s i)))‖ ≤ 1 := by
  rw [exp_realDiag, exp_realDiag,through_diag (fun i j n =>
    congrArg (fun x => Real.exp (β*energy x)) (h i j n)), Matrix.mul_assoc]
  have bound : ‖realDiag (fun i => Real.exp (β*energy (after kind (s i)))) *
      realDiag (fun i => Real.exp ((-2*β)*energy (s i)))‖ ≤ 1 := by
    unfold realDiag
    rw [Matrix.diagonal_mul_diagonal]
    apply diag_norm_le _ zero_le_one
    intro i
    simp only [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      ← Real.exp_add, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_nonneg hb (sub_nonneg.mpr (energy_le kind (s i)))]
  exact (Matrix.l2_opNorm_mul ..).trans (by
    simpa using mul_le_mul (norm_unitary_le unitary) bound (norm_nonneg _) zero_le_one)

/-- On a target Z error detected by one X row the costs are one and two. -/
theorem target_Z_cost : cost ((0,1) : Pair) = 1 ∧ cost (row true (0,1)) = 2 := by decide

end
end MemoryProofs.CNOT

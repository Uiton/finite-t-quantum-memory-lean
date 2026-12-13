import Mathlib.Data.Matrix.Rank

namespace MemoryProofs.MatrixRankReplay
open Matrix
set_option autoImplicit false

variable {F X Y : Type*} [Field F] [Fintype X] [Fintype Y]

/-- A rank factorization with a left inverse for its column factor
and a right inverse for its row factor. All four arrays are inputs. -/
structure Certificate (F X Y : Type*) (r : ℕ) where
  columns : Matrix X (Fin r) F
  rows : Matrix (Fin r) Y F
  left : Matrix (Fin r) X F
  right : Matrix Y (Fin r) F

namespace Certificate

def Valid {r : ℕ} (M : Matrix X Y F) (C : Certificate F X Y r) : Prop :=
  C.columns * C.rows = M ∧ C.left * C.columns = 1 ∧ C.rows * C.right = 1

/-- Check a certificate using only finite field operations and equality.
With computable input field operations and arrays this is executable. -/
def check [DecidableEq F] {r : ℕ} (M : Matrix X Y F) (C : Certificate F X Y r) : Bool :=
  decide (C.columns * C.rows = M ∧ C.left * C.columns = 1 ∧ C.rows * C.right = 1)

theorem check_iff [DecidableEq F] {r : ℕ} (M : Matrix X Y F) (C : Certificate F X Y r) :
    check M C=true ↔ Valid M C := by
  simp [check,Valid]

theorem rank_of_valid {r : ℕ} (M : Matrix X Y F) (C : Certificate F X Y r)
    (h : Valid M C) : M.rank=r := by
  obtain ⟨fac,li,ri⟩ := h
  apply Nat.le_antisymm
  · rw [← fac]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa only [Fintype.card_fin] using C.columns.rank_le_card_width)
  · have e : C.left*M*C.right=1 := by
      rw [← fac,← Matrix.mul_assoc,li,Matrix.one_mul,ri]
    have lo := (Matrix.rank_mul_le_left (C.left*M) C.right).trans (Matrix.rank_mul_le_right C.left M)
    rw [e,Matrix.rank_one,Fintype.card_fin] at lo
    exact lo

theorem rank_of_check [DecidableEq F] {r : ℕ} (M : Matrix X Y F) (C : Certificate F X Y r)
    (h : check M C=true) : M.rank=r :=
  rank_of_valid M C ((check_iff M C).1 h)

end Certificate
end MemoryProofs.MatrixRankReplay

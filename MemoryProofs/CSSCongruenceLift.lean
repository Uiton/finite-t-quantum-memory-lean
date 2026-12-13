import Mathlib.Tactic
import Mathlib.Data.Matrix.Mul

namespace MemoryProofs.CSSCongruenceLift

open Matrix Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {R Q I J K : Type*} [Semiring R] [Group Q] [Fintype Q] [DecidableEq Q]

/-- The lifted table uses the original stalk matrix entry and the right
translation prescribed by the base incidence. A face or stalk index is
paired with its congruence quotient coordinate. -/
def liftTable (A : Matrix J I R) (voltage : J → I → Q) : Matrix (J × Q) (I × Q) R :=
  fun jq iq => if jq.2=iq.2*voltage jq.1 iq.1 then A jq.1 iq.1 else 0

variable [Fintype J]

/-- Composition of the lifted incidences agrees with lifting the
composed table whenever all contributing incidence paths have the
same net right translation. -/
theorem compose_tables (A : Matrix J I R) (B : Matrix K J R)
    (v : J → I → Q) (w : K → J → Q) (u : K → I → Q)
    (coherent : ∀ k j i, B k j*A j i≠0 → v j i*w k j=u k i) :
    liftTable B w*liftTable A v=liftTable (B*A) u := by
  ext ⟨k,r⟩ ⟨i,q⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have localSum (j : J) :
      (∑ p : Q, liftTable B w (k,r) (j,p)*liftTable A v (j,p) (i,q))=
        if r=q*u k i then B k j*A j i else 0 := by
    have eval : (∑ p : Q, liftTable B w (k,r) (j,p)*liftTable A v (j,p) (i,q))=
        (if r=(q*v j i)*w k j then B k j else 0)*A j i := by
      simp only [liftTable,Prod.fst,Prod.snd,mul_ite,mul_zero,Finset.sum_ite_eq',
        mem_univ,if_true]
    rw [eval]
    by_cases z : B k j*A j i=0
    · simp [ite_mul,z]
    · rw [mul_assoc,coherent k j i z,ite_mul,zero_mul]
  simp_rw [localSum]
  by_cases h : r=q*u k i <;>
    simp [liftTable,h,Matrix.mul_apply]

/-- A base differential product equal to zero remains zero on every
finite congruence quotient. -/
theorem lifted_chain (A : Matrix J I R) (B : Matrix K J R)
    (v : J → I → Q) (w : K → J → Q) (u : K → I → Q)
    (coherent : ∀ k j i, B k j*A j i≠0 → v j i*w k j=u k i) (base : B*A=0) :
    liftTable B w*liftTable A v=0 := by
  rw [compose_tables A B v w u coherent,base]
  ext p q
  simp [liftTable]

variable [Fintype I]

omit [Fintype J] in
/-- No lifted row has more nonzero columns than its base-table row.
The quotient coordinate is unique for each base column. -/
theorem row_width [DecidableEq R] (A : Matrix J I R) (voltage : J → I → Q) (row : J × Q) :
    (univ.filter (fun col => liftTable A voltage row col≠0)).card≤
      (univ.filter (fun i => A row.1 i≠0)).card := by
  have step (col : I × Q) (hn : liftTable A voltage row col≠0) :
      row.2=col.2*voltage row.1 col.1 ∧ A row.1 col.1≠0 := by
    unfold liftTable at hn
    split at hn
    · exact ⟨‹_›,hn⟩
    · exact False.elim (hn rfl)
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro col hc
    exact mem_filter.mpr ⟨mem_univ _,(step col (mem_filter.mp hc).2).2⟩
  · intro x hx y hy e
    have a := (step x (mem_filter.mp hx).2).1
    have b := (step y (mem_filter.mp hy).2).1
    rw [e] at a
    exact Prod.ext e (mul_right_cancel (a.symm.trans b))

omit [Fintype I] in
/-- The fixed base-table column bound transfers for the same reason:
the lifted target coordinate is fixed by the base row. -/
theorem column_degree [DecidableEq R] (A : Matrix J I R) (voltage : J → I → Q) (col : I × Q) :
    (univ.filter (fun row => liftTable A voltage row col≠0)).card≤
      (univ.filter (fun j => A j col.1≠0)).card := by
  have step (row : J × Q) (hn : liftTable A voltage row col≠0) :
      row.2=col.2*voltage row.1 col.1 ∧ A row.1 col.1≠0 := by
    unfold liftTable at hn
    split at hn
    · exact ⟨‹_›,hn⟩
    · exact False.elim (hn rfl)
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro row hr
    exact mem_filter.mpr ⟨mem_univ _,(step row (mem_filter.mp hr).2).2⟩
  · intro x hx y hy e
    have a := (step x (mem_filter.mp hx).2).1
    have b := (step y (mem_filter.mp hy).2).1
    exact Prod.ext e ((a.trans (congrArg (fun j => col.2*voltage j col.1) e)).trans b.symm)

end MemoryProofs.CSSCongruenceLift

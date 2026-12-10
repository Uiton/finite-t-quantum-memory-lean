import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace MemoryProofs.Characters
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The subset is the support of a binary character, including the empty support. -/
def chi (x : ι → Bool) (a : Finset ι) : ℤ := ∏ i ∈ a, if x i then (-1 : ℤ) else 1
def energy (x : ι → Bool) : ℤ :=
  ∑ a ∈ (univ : Finset ι).powerset.erase ∅, (1 - chi x a)

theorem completed_energy (x : ι → Bool) :
    energy x = if ∃ i, x i = true then (2 : ℤ) ^ Fintype.card ι else 0 := by
  classical
  have hem : (∅ : Finset ι) ∈ (univ : Finset ι).powerset := by simp
  have he : energy x = ∑ a ∈ (univ : Finset ι).powerset, (1 - chi x a) := by
    unfold energy
    rw [← sum_erase_add _ (fun a : Finset ι => (1 : ℤ) - chi x a) hem]
    simp [chi]
  rw [he, sum_sub_distrib]
  unfold chi
  rw [← prod_one_add]
  by_cases h : ∃ i, x i = true
  · obtain ⟨i,hi⟩ := h
    have hz : (∏ j : ι, (1 + (if x j then (-1 : ℤ) else 1))) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [hi])
    simp [hz, hi, show ∃ j, x j = true from ⟨i,hi⟩]
  · have h0 : ∀ i, x i = false := fun i => Bool.eq_false_iff.mpr (fun hi => h ⟨i,hi⟩)
    simp [h, h0]

/-- The raw character sum has different values from the completed check energy. -/
theorem raw_sum (x : ι → Bool) :
    (∑ a ∈ (univ : Finset ι).powerset.erase ∅, chi x a) =
      if ∃ i, x i = true then -1 else (2:ℤ)^Fintype.card ι-1 := by
  classical
  have empty_mem : (∅ : Finset ι) ∈ (univ : Finset ι).powerset := mem_powerset.mpr (empty_subset _)
  have all : (∑ a ∈ (univ : Finset ι).powerset, chi x a) =
      if ∃ i, x i = true then 0 else (2:ℤ)^Fintype.card ι := by
    unfold chi; rw [← prod_one_add]
    split_ifs with h
    · obtain ⟨i,hi⟩ := h; exact prod_eq_zero (mem_univ i) (by simp [hi])
    · have h0 : ∀ i, x i=false := fun i => Bool.eq_false_iff.mpr (fun hi => h ⟨i,hi⟩)
      simp [h0]
  rw [← sum_erase_add _ (chi x) empty_mem,show chi x ∅=1 by simp [chi]] at all
  split_ifs at all ⊢ <;> omega

end MemoryProofs.Characters

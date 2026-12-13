import MemoryProofs.CSSDictionaryWords

namespace MemoryProofs.CSSDescentPacking

open Finset
open scoped BigOperators
set_option autoImplicit false

/-- The quadratic mixing correction can consume at most one quarter
of the supported faces at a fixed dilute cutoff. -/
theorem core_count {F I C lam K η Z : ℝ}
    (f : 0≤F) (z : 0<Z) (k : 0≤K) (dilute : F≤η*Z)
    (linear : lam≤1/2) (quadratic : K*η≤1/4)
    (recursion : F≤C*I+lam*F+K*F^2/Z) :
    F/4≤C*I := by
  have h : F/Z≤η := (div_le_iff₀ z).mpr dilute
  have q : K*(F/Z)≤1/4 := (mul_le_mul_of_nonneg_left h k).trans quadratic
  have upper : K*F^2/Z≤F/4 := by
    calc
      K*F^2/Z = (K*(F/Z))*F := by ring
      _≤(1/4)*F := mul_le_mul_of_nonneg_right q f
      _=F/4 := by ring
  linarith [mul_le_mul_of_nonneg_right linear f]

/-- Core and residual moves decrease the same physical energy. The
core count and one independent move per occupied residual give a
fixed count before multiplicities in the lift map are removed. -/
theorem mixed_count {F R I C : ℝ} (r : 0≤R) (c : 1≤4*C)
    (h : F/4≤C*I) :
    F+R≤(4*C)*(I+R) := by
  have res := mul_le_mul_of_nonneg_right c r
  nlinarith

/-- A fixed radius provides a uniform bound on centers lifting to the
same word. Summing the actual fibers transfers the center count to
the state-independent dictionary of distinct physical moves. -/
theorem descent_count_from_fibers {Center Move : Type*}
    [DecidableEq Move] (improving : Finset Center) (dictionary : Finset Move)
    (lift : Center → Move) (drop : Move → Prop) [DecidablePred drop]
    (overlap : ℕ)
    (good : ∀ v ∈ improving, lift v ∈ dictionary ∧ drop (lift v))
    (fibers : ∀ m ∈ dictionary.filter drop,
      (improving.filter (fun v => lift v=m)).card≤overlap) :
    improving.card≤overlap*(dictionary.filter drop).card := by
  have maps : Set.MapsTo lift (improving : Set Center) (dictionary.filter drop : Set Move) :=
    fun v hv => mem_filter.mpr (good v hv)
  rw [card_eq_sum_card_fiberwise maps]
  calc
    _≤∑ _m ∈ dictionary.filter drop, overlap := sum_le_sum fibers
    _=_ := by simp only [sum_const,nsmul_eq_mul]; exact Nat.mul_comm _ _

/-- Combining the mixed support count and the fixed lift multiplicity
gives the exact form of the distinct strict-descent input of the
physical reference clock. -/
theorem mixed_dictionary_count {Center Move : Type*} [DecidableEq Move]
    (improving : Finset Center) (dictionary : Finset Move) (lift : Center → Move)
    (drop : Move → Prop) [DecidablePred drop] (overlap : ℕ) (C l M E : ℝ)
    (hc : 0≤C) (hB : 0<overlap) (annulus : l*M<E)
    (support : E≤(4*C)*(improving.card:ℝ))
    (good : ∀ v ∈ improving, lift v ∈ dictionary ∧ drop (lift v))
    (fibers : ∀ m ∈ dictionary.filter drop,
      (improving.filter (fun v => lift v=m)).card≤overlap) :
    (l/(4*C*overlap))*M≤((dictionary.filter drop).card:ℝ) := by
  have f := descent_count_from_fibers improving dictionary lift drop overlap good fibers
  have f' : (improving.card:ℝ)≤(overlap:ℝ)*((dictionary.filter drop).card:ℝ) := by
    exact_mod_cast f
  have upper : E≤(4*C*overlap)*((dictionary.filter drop).card:ℝ) := by
    simpa only [mul_assoc] using support.trans (mul_le_mul_of_nonneg_left f' (by positivity : 0≤4*C))
  by_cases z : C=0
  · subst C
    simp only [mul_zero,zero_mul,div_zero,zero_mul,Nat.cast_nonneg]
  have den : 0<4*C*(overlap:ℝ) := by positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ den]
  linarith

end MemoryProofs.CSSDescentPacking

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

namespace MemoryProofs.Readout
open Finset Polynomial
variable {I J F : Type*} [Fintype I] [Fintype J] [Field F] [DecidableEq F]

/-- Shortened RS words at an arbitrary injective evaluation list. -/
theorem rs_distance (points : I ↪ F) {p q : F[X]} {k : ℕ}
    (hpq : p ≠ q) (hp : p.natDegree < k) (hq : q.natDegree < k) :
    Fintype.card I + 1 ≤ hammingDist (fun i => p.eval (points i)) (fun i => q.eval (points i)) + k := by
  classical
  let agree := (univ : Finset I).filter (fun i => p.eval (points i) = q.eval (points i))
  have incl : agree.map points ⊆ (p-q).roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hpq)]
    simpa [Polynomial.IsRoot] using sub_eq_zero.mpr (mem_filter.mp hi).2
  have cap : agree.card ≤ (p-q).natDegree := calc
    _ = (agree.map points).card := (card_map _).symm
    _ ≤ (p-q).roots.toFinset.card := card_le_card incl
    _ ≤ (p-q).roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := Polynomial.card_roots' _
  have deg : (p-q).natDegree < k := (Polynomial.natDegree_sub_le ..).trans_lt (max_lt hp hq)
  have part := filter_card_add_filter_neg_card_eq_card
    (s := (univ : Finset I)) (fun i => p.eval (points i) = q.eval (points i))
  simp only [card_univ] at part
  change agree.card + hammingDist (fun i => p.eval (points i)) (fun i => q.eval (points i)) = Fintype.card I at part
  omega

omit [Field F] in
/-- Binary distance is counted on all blocks, including correctly decoded blocks. -/
theorem concatenated_distance (inner : F → J → Bool) (di : ℕ)
    (sep : ∀ u v, u ≠ v → di ≤ hammingDist (inner u) (inner v))
    (x y : I → F) :
    hammingDist x y * di ≤ ∑ i, hammingDist (inner (x i)) (inner (y i)) := by
  classical
  calc
    _ = ∑ i ∈ (univ : Finset I).filter (fun i => x i ≠ y i), di := by simp [hammingDist]
    _ = ∑ i, if x i ≠ y i then di else 0 := Finset.sum_filter ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · exact sep _ _ hi
      · exact Nat.zero_le _

omit [Field F] [DecidableEq F] in
/-- A wrong inner decision costs at least half the inner distance by the
triangle inequality. The hypothesis is the nearest-word decoder property. -/
theorem wrong_inner_cost (inner : F → J → Bool) {di : ℕ}
    (sep : ∀ u v, u ≠ v → di ≤ hammingDist (inner u) (inner v))
    (receive : J → Bool) {u v : F} (wrong : u ≠ v)
    (nearest : hammingDist receive (inner v) ≤ hammingDist receive (inner u)) :
    di ≤ 2 * hammingDist (inner u) receive := by
  have tri := hammingDist_triangle (inner u) receive (inner v)
  rw [hammingDist_comm receive (inner u)] at nearest
  have h := sep u v wrong
  omega

/-- For no ≥ 2k and ni = 4ℓ, the manuscript gives 2do ≥ no and 8di ≥ ni.
The strict 1/80 promise implies the outer bounded-distance decoding promise. -/
theorem record_budget {no ni di dout errors bad : ℕ}
    (outer : no ≤ 2*dout) (inner : ni ≤ 8*di)
    (cost : bad*di ≤ 2*errors) (mask : 80*errors < no*ni) : 2*bad < dout := by
  by_contra! h
  have h1 := Nat.mul_le_mul outer inner
  have h2 := Nat.mul_le_mul_right di h
  nlinarith

omit [Field F] in
theorem single_shot (inner : F → J → Bool) {di dout : ℕ}
    (sep : ∀ u v, u ≠ v → di ≤ hammingDist (inner u) (inner v))
    (sent decided : I → F) (receive : I → J → Bool)
    (nearest : ∀ i, hammingDist (receive i) (inner (decided i)) ≤
      hammingDist (receive i) (inner (sent i)))
    (outer : Fintype.card I ≤ 2*dout) (innerLength : Fintype.card J ≤ 8*di)
    (mask : 80*(∑ i, hammingDist (inner (sent i)) (receive i)) < Fintype.card I * Fintype.card J) :
    2*hammingDist sent decided < dout := by
  classical
  apply record_budget outer innerLength _ mask
  calc
    _ = ∑ i ∈ (univ : Finset I).filter (fun i => sent i ≠ decided i), di := by simp [hammingDist]
    _ = ∑ i, if sent i ≠ decided i then di else 0 := Finset.sum_filter ..
    _ ≤ ∑ i, 2*hammingDist (inner (sent i)) (receive i) := by
      apply sum_le_sum; intro i _
      split_ifs with h
      · exact wrong_inner_cost inner sep _ h (nearest i)
      · exact Nat.zero_le _
    _ = _ := (Finset.mul_sum ..).symm

omit [Field F] in
theorem unique_outer {x y received : I → F} {dist : ℕ}
    (sep : x ≠ y → dist ≤ hammingDist x y)
    (hx : 2*hammingDist x received < dist)
    (hy : hammingDist received y ≤ hammingDist received x) : x = y := by
  by_contra h
  have hl := sep h
  have ht := hammingDist_triangle x received y
  rw [hammingDist_comm received x] at hy
  omega

/-- Final decoded polynomial equals the sent one. A nearest outer word is one
realization of bounded-distance decoding. Both distances refer to actual words. -/
theorem rs_record_decodes (points : I ↪ F) (inner : F → J → Bool)
    {k di : ℕ} (rate : 2*k ≤ Fintype.card I) (innerLength : Fintype.card J ≤ 8*di)
    (sep : ∀ u v, u ≠ v → di ≤ hammingDist (inner u) (inner v))
    (p q : F[X]) (hp : p.natDegree < k) (hq : q.natDegree < k)
    (received : I → J → Bool) (decided : I → F)
    (innerNearest : ∀ i, hammingDist (received i) (inner (decided i)) ≤
      hammingDist (received i) (inner (p.eval (points i))))
    (outerNearest : hammingDist decided (fun i => q.eval (points i)) ≤
      hammingDist decided (fun i => p.eval (points i)))
    (mask : 80*(∑ i, hammingDist (inner (p.eval (points i))) (received i)) <
      Fintype.card I * Fintype.card J) : p=q := by
  let x := fun i => p.eval (points i)
  let y := fun i => q.eval (points i)
  have h := single_shot (dout := Fintype.card I + 1 - k) inner sep x decided received innerNearest
    (by omega) innerLength mask
  by_contra ne
  have d := rs_distance points ne hp hq
  change Fintype.card I + 1 ≤ hammingDist x y + k at d
  change hammingDist decided y ≤ hammingDist decided x at outerNearest
  rw [hammingDist_comm decided x] at outerNearest
  have tri := hammingDist_triangle x decided y
  omega

end MemoryProofs.Readout

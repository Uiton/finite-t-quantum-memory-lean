import MemoryProofs.Readout
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MemoryProofs.InnerCode
open Finset
open scoped symmDiff BigOperators
noncomputable section

abbrev Words (ℓ : ℕ) := Finset (Fin (4*ℓ))
def small (ℓ : ℕ) := (univ : Finset (Words ℓ)).filter (fun s => 2*s.card < ℓ)

/-- Integer volume estimate for the balls used in the binary linear greedy construction. -/
theorem small_volume (ℓ : ℕ) : (small ℓ).card ≤ 2^(3*ℓ) := by
  have bound : (small ℓ).card*2^(7*ℓ) ≤ 2^(3*ℓ)*2^(7*ℓ) := calc
    _ = ∑ _s ∈ small ℓ, 2^(7*ℓ) := by simp
    _ ≤ ∑ s ∈ small ℓ, 4^(4*ℓ-s.card) := by
      apply sum_le_sum; intro s hs
      have h := (mem_filter.mp hs).2
      change 2*s.card<ℓ at h
      change 2 ^ (7*ℓ) ≤ (2^2)^(4*ℓ-s.card)
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      omega
    _ ≤ ∑ s : Words ℓ, 4^(4*ℓ-s.card) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = 5^(4*ℓ) := by simpa using Fintype.sum_pow_mul_eq_add_pow (Fin (4*ℓ)) (1:ℕ) 4
    _ ≤ 2^(3*ℓ)*2^(7*ℓ) := by
      rw [← pow_add,show 3*ℓ+7*ℓ=10*ℓ by omega,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide : 5^4 ≤ 2^10) _
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

/-- Each step adjoins one coset to a binary subspace. Addition of supports is
symmetric difference. The resulting 2^k words are closed under that addition. -/
theorem greedy_linear (ℓ k : ℕ) (hk : k≤ℓ) :
    ∃ C : Finset (Words ℓ), (∅ : Words ℓ) ∈ C ∧ C.card=2^k ∧
      (∀ x ∈ C, ∀ y ∈ C, x ∆ y ∈ C) ∧ (∀ x ∈ C, x ≠ ∅ → ℓ ≤ 2*x.card) := by
  classical
  induction k with
  | zero =>
    refine ⟨{∅},by simp,by simp,?_,?_⟩
    · simp
    · simp
  | succ k ih =>
    obtain ⟨C,zero,card,closed,dist⟩ := ih (by omega)
    let forbidden := (C ×ˢ small ℓ).image (fun p => p.1 ∆ p.2)
    have strict : forbidden.card < (univ : Finset (Words ℓ)).card := calc
      _ ≤ (C ×ˢ small ℓ).card := card_image_le
      _ = 2^k*(small ℓ).card := by rw [card_product,card]
      _ ≤ 2^k*2^(3*ℓ) := Nat.mul_le_mul_left _ (small_volume ℓ)
      _ < 2^(4*ℓ) := by rw [← pow_add]; apply Nat.pow_lt_pow_right (by decide); omega
      _ = _ := by simp [Words]
    obtain ⟨v,_,hv⟩ := exists_mem_not_mem_of_card_lt_card strict
    have far (x : Words ℓ) (hx : x∈C) : ℓ ≤ 2*(x∆v).card := by
      by_contra! near
      apply hv
      exact mem_image.mpr ⟨(x,x∆v),mem_product.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,near⟩⟩,
        symmDiff_symmDiff_cancel_left x v⟩
    have outside : v ∉ C := by
      intro h
      have hh := far v h
      simp at hh
      omega
    let translated := C.image (· ∆ v)
    have dis : Disjoint C translated := by
      apply disjoint_left.mpr
      intro y hy hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact outside ((symmDiff_symmDiff_cancel_left x v) ▸ closed x hx (x∆v) hy)
    refine ⟨C ∪ translated,mem_union_left _ zero,?_,?_,?_⟩
    · rw [card_union_of_disjoint dis,card_image_of_injective _ (symmDiff_left_injective v),card,pow_succ]; omega
    · intro x hx y hy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact mem_union_left _ (closed x hx y hy)
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        exact mem_union_right _ (mem_image.mpr ⟨x∆z, closed x hx z hz,symmDiff_assoc ..⟩)
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        exact mem_union_right _ (mem_image.mpr ⟨z∆y,closed z hz y hy,by ac_rfl⟩)
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
        have cross : (z∆v)∆(w∆v)=z∆w := calc
          _ = (z∆w)∆(v∆v) := by ac_rfl
          _ = _ := by simp
        rw [cross]; exact mem_union_left _ (closed z hz w hw)
    · intro x hx nonzero
      rcases mem_union.mp hx with h | h
      · exact dist x h nonzero
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        exact far y hy

def flags {ℓ : ℕ} (s : Words ℓ) (i : Fin (4*ℓ)) : Bool := decide (i∈s)

theorem hamming_flags {ℓ : ℕ} (s t : Words ℓ) :
    hammingDist (flags s) (flags t) = (s∆t).card := by
  apply congrArg Finset.card
  ext i
  by_cases a : i∈s <;> by_cases b : i∈t <;> simp [flags,mem_symmDiff,a,b]

/-- Alphabet symbols may be labelled by any bijection to the linear binary
codebook. The outer field multiplication need not preserve this labelling. -/
theorem inner_exists (F : Type*) [Fintype F] (ℓ : ℕ) (size : Fintype.card F=2^ℓ) :
    ∃ inner : F → Fin (4*ℓ) → Bool, ∀ u v, u≠v →
      (ℓ+1)/2 ≤ hammingDist (inner u) (inner v) := by
  obtain ⟨C,_,card,closed,dist⟩ := greedy_linear ℓ ℓ le_rfl
  let e : F ≃ {x // x∈C} := Fintype.equivOfCardEq (by simpa [card] using size)
  refine ⟨fun u => flags (e u).val,?_⟩
  intro u v ne
  have diff : (e u).val ∆ (e v).val ≠ ∅ := fun h => ne (e.injective (Subtype.ext (symmDiff_eq_empty.mp h)))
  have bound := dist _ (closed _ (e u).property _ (e v).property) diff
  rw [hamming_flags]; omega

/-- The rounded lengths and the actual evaluation points of the outer RS code
give the strict 1/80 endpoint on the constructed inner code. -/
theorem protected_record (F : Type*) [Field F] [Fintype F] [DecidableEq F] (ℓ : ℕ)
    (size : Fintype.card F=2^ℓ) :
    ∃ inner : F → Fin (4*ℓ) → Bool, ∀ p q : Polynomial F,
      p.natDegree < (2^ℓ-1)/2 → q.natDegree < (2^ℓ-1)/2 →
      ∀ (received : Fˣ → Fin (4*ℓ) → Bool) (decided : Fˣ → F),
      (∀ i, hammingDist (received i) (inner (decided i)) ≤
        hammingDist (received i) (inner (p.eval (i:F)))) →
      hammingDist decided (fun i => q.eval (i:F)) ≤ hammingDist decided (fun i => p.eval (i:F)) →
      80*(∑ i : Fˣ, hammingDist (inner (p.eval (i:F))) (received i)) < (2^ℓ-1)*(4*ℓ) → p=q := by
  obtain ⟨inner,sep⟩ := inner_exists F ℓ size
  refine ⟨inner,?_⟩
  intro p q hp hq received decided innerNear outerNear corrupt
  let pts : Fˣ ↪ F := ⟨Units.val,fun _ _ h => Units.ext h⟩
  have len : Fintype.card Fˣ=2^ℓ-1 := by rw [Fintype.card_units,size]
  apply Readout.rs_record_decodes pts inner (k := (2^ℓ-1)/2) (di := (ℓ+1)/2)
    (by rw [len]; omega) (by simp; omega) sep p q hp hq received decided innerNear outerNear
  simpa [len,pts] using corrupt

end
end MemoryProofs.InnerCode

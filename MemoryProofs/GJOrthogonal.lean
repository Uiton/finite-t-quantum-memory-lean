import MemoryProofs.CSSProjectiveStalk
namespace MemoryProofs.GJOrthogonal
open Matrix CSSProjectiveStalk
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
variable {F k : Type*} [Field F] [Field k] [Fintype F] [CharP F 2] (φ : F →+* k)
omit [CharP F 2] in
theorem topSum :
    (∑ x : F, x^(Fintype.card F - 1)) = -1 := by
  have z : Fintype.card F - 1 ≠ 0 := by have := Fintype.one_lt_card (α:=F); omega
  have t (x : F) : x^(Fintype.card F - 1) + (if x=0 then 1 else 0) = 1 := by
    by_cases e : x=0
    · simp [e,zero_pow z]
    · simp [e,FiniteField.pow_card_sub_one_eq_one x e]
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = ∑ x : F, (x^(Fintype.card F - 1) + (if x=0 then 1 else 0)) := by
      simp [Finset.sum_add_distrib]
    _ = 0 := by simp only [t,Finset.sum_const,Finset.card_univ,nsmul_one,FiniteField.cast_card_eq_zero]

theorem ortho (h u v : ℕ) (huv : u+v=Fintype.card F - 1) :
    (encoder φ h u)ᵀ * encoder φ h v = 0 := by
  ext i j
  have p : i.val ≤ u := Nat.le_of_lt_succ i.isLt
  have q : j.val ≤ v := Nat.le_of_lt_succ j.isLt
  let e : F ≃ F := Equiv.ofBijective (iterateFrobenius F 2 h)
      (Finite.injective_iff_bijective.mp (iterateFrobenius_inj F 2 h))
  have hsum : (∑ x : F, encoder φ h u (some x) i * encoder φ h v (some x) j) =
      φ (∑ x : F, x^(i.val+j.val)) := by
    rw [← e.sum_comp (fun x => x^(i.val+j.val)),map_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [e,encoder,evaluate,iterateFrobenius_def,pow_add]
  rw [Matrix.mul_apply,Matrix.zero_apply,Fintype.sum_option]
  simp only [Matrix.transpose_apply,hsum]
  by_cases a : i.val+j.val=Fintype.card F-1
  · have hi : i.val=u := by omega
    have hj : j.val=v := by omega
    rw [a,topSum]
    simp [encoder,evaluate,hi,hj]
  · have z : i.val+j.val<Fintype.card F-1 := by omega
    rw [FiniteField.sum_pow_lt_card_sub_one F _ z]
    by_cases b : i.val=u
    · have hj : v-j.val≠0 := by omega
      simp [encoder,evaluate,zero_pow hj]
    · have hi : u-i.val≠0 := by omega
      simp [encoder,evaluate,zero_pow hi]

end
end MemoryProofs.GJOrthogonal

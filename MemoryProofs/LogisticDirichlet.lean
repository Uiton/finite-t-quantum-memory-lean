import MemoryProofs.LogisticReturn

namespace MemoryProofs.LogisticDirichlet
open Finset MemoryProofs.LogisticSemigroup MemoryProofs.LogisticReturn
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {S P : Type*} [Fintype S] [Fintype P]

def squareMass (w f : S → ℝ) : ℝ := ∑ x, w x*(f x)^2

def form (e : S → ℝ) (dest : P → S → S) (β : ℝ) (f : Obs S) : ℝ :=
  -(∑ x, weight e β x*f x*generator e dest β f x)

private theorem form_expanded (e : S → ℝ) (dest : P → S → S) (β : ℝ) (f : Obs S) :
    form e dest β f =
      ∑ p, ∑ x, (weight e β x * rate e dest β p x)*f x*(f x-f (dest p x)) := by
  unfold form
  simp only [generator_apply,mul_sum,← sum_neg_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro x _
  ring

omit [Fintype P] in
private theorem symmetric_sum (dest : P → S → S) (inv : ∀ p, Function.Involutive (dest p))
    (e : S → ℝ) (β : ℝ) (p : P) (F : S → S → ℝ) :
    (∑ x, (weight e β x * rate e dest β p x)*F x (dest p x)) =
      ∑ x, (weight e β x * rate e dest β p x)*F (dest p x) x := by
  apply Fintype.sum_equiv (inv p).toPerm
  intro x
  change _ = (weight e β (dest p x) * rate e dest β p (dest p x))*
    F (dest p (dest p x)) (dest p x)
  rw [inv p x,← rate_balance e dest inv β p x]

/-- The reversible logistic form is a positive sum of signed edge
differences, with the directed edges counted twice. -/
theorem form_edges (e : S → ℝ) (dest : P → S → S)
    (inv : ∀ p, Function.Involutive (dest p)) (β : ℝ) (f : Obs S) :
    2*form e dest β f =
      ∑ p, ∑ x, (weight e β x * rate e dest β p x)*(f x-f (dest p x))^2 := by
  rw [form_expanded,mul_sum]
  apply sum_congr rfl
  intro p _
  nth_rw 1 [two_mul]
  have balance := symmetric_sum dest inv e β p (fun x y => f x*(f x-f y))
  simp only [← mul_assoc] at balance
  conv_lhs => congr; skip; rw [balance]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  ring

/-- The ground-state transform applied to the reversible proposal
generator. This takes a pointwise drift bound only on the live band. -/
theorem dirichlet_from_drift (e : S → ℝ) (dest : P → S → S)
    (inv : ∀ p, Function.Involutive (dest p)) (β : ℝ) (live : S → Prop)
    (v : Obs S) (vpos : ∀ x, 0 < v x) (γ : ℝ)
    (drift : ∀ x, live x → γ ≤ -generator e dest β v x / v x)
    (f : Obs S) (supported : ∀ x, ¬live x → f x=0) :
    γ*squareMass (weight e β) f ≤ form e dest β f := by
  let D := generator e dest β
  let w := weight e β
  refine le_trans ?_ (show (∑ x, w x*(f x)^2*(-D v x / v x)) ≤ form e dest β f from ?_)
  · rw [squareMass,mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_comm γ]
    by_cases h : live x
    · exact mul_le_mul_of_nonneg_left (drift x h) (mul_nonneg (weight_pos _ _ _).le (sq_nonneg _))
    · simp [supported x h]
  · have diff :
        form e dest β f - (∑ x, w x*(f x)^2*(-D v x / v x)) =
          ∑ p, ∑ x, (w x*rate e dest β p x)*
            ((f x)^2*v (dest p x)/v x-f x*f (dest p x)) := by
      have pot :
          (∑ x, w x*(f x)^2*(-D v x / v x)) =
            ∑ p, ∑ x, (w x*rate e dest β p x)*(f x)^2*(v x-v (dest p x))/v x := by
        simp only [D,generator_apply,← sum_neg_distrib,sum_div,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        apply sum_congr rfl
        intro x _
        ring
      rw [form_expanded,pot,← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      simp only [w]
      field_simp [(vpos x).ne']
      ring
    rw [← sub_nonneg,diff]
    apply sum_nonneg
    intro p _
    let F (x y : S) := (f x)^2*v y/v x-f x*f y
    have twice : 2*(∑ x, (w x*rate e dest β p x)*F x (dest p x)) =
        ∑ x, (w x*rate e dest β p x)*v x*v (dest p x)*(f x/v x-f (dest p x)/v (dest p x))^2 := by
      rw [two_mul]
      conv_lhs => congr; skip; rw [symmetric_sum dest inv e β p F]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      dsimp only [F]
      field_simp [(vpos x).ne',(vpos (dest p x)).ne']
      ring
    change 0 ≤ ∑ x, (w x*rate e dest β p x)*F x (dest p x)
    have h : 0 ≤ 2*(∑ x, (w x*rate e dest β p x)*F x (dest p x)) := by
      rw [twice]
      apply sum_nonneg
      intro x _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (weight_pos _ _ _).le
        (rate_nonneg _ _ _ _ _)) (vpos _).le) (vpos _).le) (sq_nonneg _)
    linarith

/-- A comparison of directed edge-square sums transfers the killed
gap from the dictionary to the physical proposal generator. -/
theorem transfer_gap {D : Type*} [Fintype D] (e : S → ℝ) (dest : P → S → S)
    (jump : D → S → S) (siteInv : ∀ p, Function.Involutive (dest p))
    (dictInv : ∀ d, Function.Involutive (jump d)) (β : ℝ)
    (live : S → Prop) (v : Obs S) (vpos : ∀ x, 0 < v x) (γ C : ℝ) (hC : 0 < C)
    (drift : ∀ x, live x → γ ≤ -generator e jump β v x / v x)
    (comparison : ∀ f : Obs S,
      (∑ d, ∑ x, (weight e β x*rate e jump β d x)*(f x-f (jump d x))^2) ≤
        C*(∑ p, ∑ x, (weight e β x*rate e dest β p x)*(f x-f (dest p x))^2))
    (f : Obs S) (supported : ∀ x, ¬live x → f x=0) :
    γ/C*squareMass (weight e β) f ≤ form e dest β f := by
  have cmp := comparison f
  rw [← form_edges e jump dictInv β,← form_edges e dest siteInv β] at cmp
  have dic := dirichlet_from_drift e jump dictInv β live v vpos γ drift f supported
  have comb : γ*squareMass (weight e β) f ≤ C*form e dest β f :=
    dic.trans (by linarith)
  rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm (form e dest β f)]
  exact comb

end
end MemoryProofs.LogisticDirichlet

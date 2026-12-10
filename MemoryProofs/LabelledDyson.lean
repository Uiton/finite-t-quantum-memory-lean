import MemoryProofs.Dyson
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fintype.BigOperators

set_option maxHeartbeats 900000
namespace MemoryProofs.LabelledDyson
open MemoryProofs.Dyson Finset Filter MeasureTheory
open scoped BigOperators Topology
noncomputable section

variable {J E : Type*} [Fintype J] [NormedRing E] [NormedAlgebra ℝ E]
abbrev History (J : Type*) := (n : ℕ) × (Fin n → J)

/-- The leftmost slot is the latest insertion on this branch. -/
def term (K : J → ℝ → E) : (n : ℕ) → (Fin n → J) → ℝ → E
  | 0,_,_ => 1
  | n+1,w,t => ∫ s in (0:ℝ)..t, K (w 0) s * term K n (Fin.tail w) s

omit [Fintype J] in
theorem continuous_term (K : J → ℝ → E) (hc : ∀ j, Continuous (K j)) : ∀ n w, Continuous (term K n w)
  | 0,_ => continuous_const
  | n+1,w => intervalIntegral.continuous_primitive (fun a b =>
      ((hc _).mul (continuous_term K hc n (Fin.tail w))).intervalIntegrable a b) 0

theorem head_sum {F : Type*} [AddCommMonoid F] (n : ℕ) (f : J → (Fin n → J) → F) :
    (∑ w : Fin (n+1) → J, f (w 0) (Fin.tail w))=∑ a, ∑ u, f a u := by
  simpa only [Fin.consEquiv_symm_apply,Fintype.sum_prod_type] using
    (Fin.consEquiv (fun _ : Fin (n+1) => J)).symm.sum_comp (fun p => f p.1 p.2)

theorem collect (K : J → ℝ → E) (hc : ∀ j, Continuous (K j)) : ∀ n t,
    (∑ w, term K n w t)=iter (fun s => ∑ j, K j s) (fun _ => 1) n t
  | 0,t => by simp [term,iter]
  | n+1,t => by
    rw [iter]
    simp only [term]
    rw [← intervalIntegral.integral_finset_sum (s := (univ : Finset (Fin (n+1) → J)))
      (f := fun w s => K (w 0) s * term K n (Fin.tail w) s) (fun w _ =>
      ((hc _).mul (continuous_term K hc n (Fin.tail w))).intervalIntegrable 0 t)]
    apply intervalIntegral.integral_congr; intro s _
    dsimp only
    rw [head_sum n (fun j w => K j s * term K n w s)]
    simp only [← mul_sum,collect K hc n,← sum_mul]

omit [Fintype J] in
theorem term_bound (K : J → ℝ → E) (hc : ∀ j, Continuous (K j))
    {T : ℝ} (c : J → ℝ) (pos : ∀ j, 0≤c j) (size : ∀ j t, t∈Set.Icc 0 T → ‖K j t‖≤c j) :
    ∀ n (w : Fin n → J) t, 0≤t → t≤T →
      ‖term K n w t‖ ≤ (‖(1:E)‖*(∏ i, c (w i))/(n.factorial:ℝ))*t^n
  | 0,w,t,_,_ => by simp [term]
  | n+1,w,t,ht,hT => by
    rw [term]; apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
    let A := ‖(1:E)‖*(∏ i, c (Fin.tail w i))/(n.factorial:ℝ)
    calc _ ≤ ∫ s in (0:ℝ)..t, (c (w 0)*A)*s^n := by
              apply intervalIntegral.integral_mono_on ht
                (((hc _).mul (continuous_term K hc n _)).norm.intervalIntegrable ..)
                ((continuous_const.mul (continuous_pow n)).intervalIntegrable ..)
              intro s hs; rw [mul_assoc]
              exact (norm_mul_le ..).trans (mul_le_mul (size _ s ⟨hs.1,hs.2.trans hT⟩)
                (term_bound K hc c pos size n _ s hs.1 (hs.2.trans hT)) (norm_nonneg _) (pos _))
         _ = _ := by
              rw [intervalIntegral.integral_const_mul,integral_pow,Fin.prod_univ_succ]
              simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
                Nat.cast_succ,div_eq_mul_inv,_root_.mul_inv_rev,A,Fin.tail]
              ring

theorem weight_sum (c : J → ℝ) : ∀ n, (∑ w : Fin n → J, ∏ i, c (w i))=(∑ j, c j)^n
  | 0 => by simp
  | n+1 => by
    simp_rw [Fin.prod_univ_succ]
    change (∑ w : Fin (n+1) → J, c (w 0) * ∏ i, c (Fin.tail w i)) = _
    rw [head_sum n (fun j u => c j * ∏ i, c (u i))]
    simp [← mul_sum,weight_sum c n,← sum_mul,pow_succ']

theorem absolute (K : J → ℝ → E) (hc : ∀ j, Continuous (K j)) {t : ℝ} (ht : 0≤t) :
    Summable (fun w : History J => ‖term K w.1 w.2 t‖) := by
  choose a ha hmax using fun j => isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) (hc j).norm.continuousOn
  let c := fun j => ‖K j (a j)‖
  have bound := term_bound K hc c (fun j => norm_nonneg _) (fun j s hs => isMaxOn_iff.mp (hmax j) s hs)
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  apply Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun _ => norm_nonneg _)) _
    ((NormedSpace.expSeries_div_hasSum_exp ℝ ((∑ j, c j)*t)).summable.mul_left ‖(1:E)‖)
  intro n; rw [tsum_fintype]
  apply (sum_le_sum (fun w _ => bound n w t ht le_rfl)).trans_eq
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum,weight_sum,mul_pow]; ring

variable [CompleteSpace E]
def translated (A : E) (B : J → E) (j : J) (s : ℝ) := prop (-A) s*B j*prop A s
omit [Fintype J] in
theorem translated_cont (A : E) (B : J → E) (j : J) : Continuous (translated A B j) :=
  ((prop_cont _).mul continuous_const).mul (prop_cont _)

theorem interaction_sum (A : E) (B : J → E) {t : ℝ} (ht : 0≤t) :
    HasSum (fun w : History J => term (translated A B) w.1 w.2 t)
      (prop (-A) t * prop (A+∑ j, B j) t) := by
  let K := translated A B
  have h := (absolute K (translated_cont A B) ht).of_norm
  apply h.hasSum_iff.mpr
  rw [h.tsum_sigma]
  simp only [tsum_fintype,collect K (translated_cont A B)]
  simp only [K,translated,← sum_mul,← mul_sum]
  exact (duhamel A (∑ j, B j) t ht).tsum_eq

end
end MemoryProofs.LabelledDyson

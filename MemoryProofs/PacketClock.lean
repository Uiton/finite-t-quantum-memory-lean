import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic

namespace MemoryProofs.PacketClock
open scoped BigOperators
noncomputable section

open Real in
/-- Exponential tilting bounds the time-ordered path tail uniformly in the
volume of the interaction graph once its branching rate is supplied. -/
theorem path_tail {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ) (r : ℕ) :
    (∑' k : ℕ, if r ≤ k then x^k/(k.factorial:ℝ) else 0) ≤
      exp (-μ*(r:ℝ)) * exp (x*exp μ) := by
  have hg := (NormedSpace.expSeries_div_hasSum_exp ℝ (x*exp μ)).mul_left (exp (-μ*(r:ℝ)))
  have bound (k : ℕ) : (if r ≤ k then x^k/(k.factorial:ℝ) else 0) ≤
      exp (-μ*(r:ℝ)) * ((x*exp μ)^k/(k.factorial:ℝ)) := by
    split_ifs with h
    · have hkr : (r:ℝ) ≤ k := by exact_mod_cast h
      have he : 1 ≤ exp (-μ*(r:ℝ)) * (exp μ)^k := by
        rw [← exp_nat_mul,← exp_add, one_le_exp_iff]
        nlinarith [mul_nonneg hμ (sub_nonneg.mpr hkr)]
      calc _ ≤ (exp (-μ*(r:ℝ)) * (exp μ)^k) * (x^k/(k.factorial:ℝ)) := by
                  simpa only [one_mul] using mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ x^k/(k.factorial:ℝ))
           _ = _ := by rw [mul_pow]; ring
    · positivity
  have hs := Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) bound hg.summable
  simpa only [exp_eq_exp_ℝ] using (hs.tsum_le_tsum bound hg.summable).trans_eq hg.tsum_eq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem triangle (a b c : E) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

/-- Summing the cubic support cost against the tails of the reference observable. -/
theorem shell_defect (T : E →L[ℝ] E) (f : ℕ → E) {h : E} (hf : HasSum f h)
    {c B d H η : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hη : 0 ≤ η) (hr : d^3 * η < 1)
    (sizes : ∀ i, ‖f i‖ ≤ H * η^i)
    (localBound : ∀ i, ‖T (f i)‖ ≤ c * (B * d^i)^3 * ‖f i‖) :
    ‖T h‖ ≤ c * B^3 * H * (1 - d^3 * η)⁻¹ := by
  have hg := (hasSum_geometric_of_lt_one (mul_nonneg (pow_nonneg hd 3) hη) hr).mul_left
    (c * B^3 * H)
  have hb (i : ℕ) : ‖T (f i)‖ ≤ c * B^3 * H * (d^3 * η)^i := by
    refine (localBound i).trans ((mul_le_mul_of_nonneg_left (sizes i) (by positivity)).trans_eq ?_)
    simp only [mul_pow, ← pow_mul, Nat.mul_comm i 3]; ring
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hg.summable
  rw [← (T.hasSum hf).tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb hg.summable).trans_eq hg.tsum_eq)

omit [NormedSpace ℝ E] in
/-- Only one-step discrepancies on the reference trajectory enter the iteration. -/
theorem telescope (U : E → E) (y : ℕ → E) (contract : ∀ a b, ‖U a - U b‖ ≤ ‖a-b‖)
    (L : ℕ) (δ : ℝ) (step : ∀ i < L, ‖U (y i) - y (i+1)‖ ≤ δ) :
    ‖U^[L] (y 0) - y L‖ ≤ (L:ℝ) * δ := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul]
    exact (triangle _ (U (y k)) _).trans (add_le_add
      ((contract _ _).trans (ih (fun i hi => step i (Nat.lt_succ_of_lt hi))))
      (step k (Nat.lt_succ_self k)))

theorem rounded_time {t z : ℝ} (ht : 0 ≤ t) (hz : 0 < z) :
    t ≤ (⌈t/z⌉₊:ℝ)*z ∧ (⌈t/z⌉₊:ℝ)*z ≤ t+z := by
  constructor
  · exact (div_le_iff₀ hz).mp (Nat.le_ceil _)
  · have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht hz.le)).le hz.le
    rwa [add_mul,div_mul_cancel₀ _ hz.ne',one_mul] at h

omit [NormedSpace ℝ E] in
/-- Rounded collision clock with a Lipschitz cost only at the endpoint.
The defect and endpoint-speed constants may be chosen per local check. -/
theorem endpoint (U : E → E) (y : ℝ → E)
    (contract : ∀ a b, ‖U a - U b‖ ≤ ‖a-b‖)
    {t α G B : ℝ} (ht : 0 ≤ t) (ha : 0 < α) (ha1 : α ≤ 1)
    (hG : 0 ≤ G) (hB : 0 ≤ B)
    (step : ∀ i : ℕ, i < ⌈t / α^2⌉₊ →
      ‖U (y (i*α^2)) - y (((i+1:ℕ):ℝ)*α^2)‖ ≤ G*(α^3+α^4))
    (speed : ∀ s, t ≤ s → s ≤ t+α^2 → ‖y s-y t‖ ≤ B*(s-t)) :
    ‖U^[⌈t / α^2⌉₊] (y 0) - y t‖ ≤ (2*(t+1)*G+B)*α := by
  let L := ⌈t/α^2⌉₊
  obtain ⟨lo,hi⟩ := rounded_time ht (sq_pos_of_pos ha)
  have h₁ := telescope U (fun i : ℕ => y (i*α^2)) contract L _ step
  simp only [Nat.cast_zero,zero_mul] at h₁
  have h₂ := speed _ lo hi
  have hα : α^2 ≤ α := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have hsmall : α^4 ≤ α^3 := by nlinarith [mul_nonneg (pow_nonneg ha.le 3) (sub_nonneg.mpr ha1)]
  have bound : (L:ℝ) * (G*(α^3+α^4)) ≤ (2*(t+1)*G)*α := calc
    _ ≤ (L:ℝ) * (G*(α^3+α^3)) := by gcongr
    _ = ((L:ℝ)*α^2)*(2*G*α) := by ring
    _ ≤ (t+1)*(2*G*α) := by gcongr; exact hi.trans (by linarith)
    _ = _ := by ring
  apply (triangle _ (y ((L:ℝ)*α^2)) _).trans
  have hb : (L:ℝ)*α^2-t ≤ α := by dsimp [L]; linarith
  exact (add_le_add (h₁.trans bound) (h₂.trans (mul_le_mul_of_nonneg_left hb hB))).trans_eq (by ring)

/-- Composition for a single reference check. The shells can change at every
step. There is no supremum over arbitrary global observables in the hypotheses. -/
theorem local_endpoint (U R : E →L[ℝ] E) (y : ℝ → E)
    (contract : ∀ a b, ‖U a - U b‖ ≤ ‖a-b‖)
    {t α C B d H η V : ℝ} (ht : 0 ≤ t) (ha : 0 < α) (ha1 : α ≤ 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 ≤ d) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (ratio : d^3*η < 1) (hV : 0 ≤ V)
    (shell : ℕ → ℕ → E)
    (expand : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → HasSum (shell i) (y (i*α^2)))
    (decay : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ‖shell i k‖ ≤ H*η^k)
    (defect : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k,
      ‖(U-R) (shell i k)‖ ≤ (C*(α^3+α^4)) * (B*d^k)^3 * ‖shell i k‖)
    (refStep : ∀ i : ℕ, i < ⌈t/α^2⌉₊ →
      R (y (i*α^2)) = y (((i+1:ℕ):ℝ)*α^2))
    (speed : ∀ s, t ≤ s → s ≤ t+α^2 → ‖y s-y t‖ ≤ V*(s-t)) :
    ‖U^[⌈t/α^2⌉₊] (y 0)-y t‖ ≤
      (2*(t+1)*(C*B^3*H*(1-d^3*η)⁻¹)+V)*α := by
  have hden : 0 < 1-d^3*η := sub_pos.mpr ratio
  apply endpoint U y contract ht ha ha1 (by positivity) hV _ speed
  intro i hi
  rw [← refStep i hi]
  have est := shell_defect (U-R) (shell i) (expand i hi)
    (c := C*(α^3+α^4)) (by positivity) hB hd hη ratio (decay i hi) (defect i hi)
  exact est.trans_eq (by ring)

end
end MemoryProofs.PacketClock

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

set_option maxHeartbeats 1100000
namespace MemoryProofs.Dyson
open MeasureTheory Filter NormedSpace
open scoped Topology BigOperators
noncomputable section
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- Nested, time-ordered Bochner integrals. The latest insertion is on the left. -/
def iter (A f : ℝ → E) : ℕ → ℝ → E
  | 0,t => f t
  | n+1,t => ∫ s in (0:ℝ)..t, A s * iter A f n s

theorem continuous_iter {A f : ℝ → E} (ha : Continuous A) (hf : Continuous f) :
    ∀ n, Continuous (iter A f n)
  | 0 => hf
  | n+1 => intervalIntegral.continuous_primitive (fun a b => (ha.mul (continuous_iter ha hf n)).intervalIntegrable a b) 0

theorem iter_bound {A f : ℝ → E} (ha : Continuous A) (hf : Continuous f) {T a b : ℝ}
    (hA : ∀ t∈Set.Icc 0 T, ‖A t‖≤a) (hF : ∀ t∈Set.Icc 0 T, ‖f t‖≤b) (hp : 0≤a) :
    ∀ n t, 0≤t → t≤T → ‖iter A f n t‖ ≤ (b*a^n/(n.factorial:ℝ))*t^n
  | 0,t,ht,hT => by simpa [iter] using hF t ⟨ht,hT⟩
  | n+1,t,ht,hT => by
    rw [iter]
    apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
    calc _ ≤ ∫ s in (0:ℝ)..t, (a*(b*a^n/(n.factorial:ℝ)))*s^n := by
              apply intervalIntegral.integral_mono_on ht ((ha.mul (continuous_iter ha hf n)).norm.intervalIntegrable ..)
                ((continuous_const.mul (continuous_pow n)).intervalIntegrable ..)
              intro s hs
              apply (norm_mul_le _ _).trans
              rw [mul_assoc]
              exact mul_le_mul (hA s ⟨hs.1,hs.2.trans hT⟩) (iter_bound ha hf hA hF hp n s hs.1 (hs.2.trans hT)) (norm_nonneg _) hp
         _ = _ := by
              rw [intervalIntegral.integral_const_mul,integral_pow]
              simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ a]
              simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem iterate_step {A F : ℝ → E} (ha : Continuous A) (hf : Continuous F)
    (eqn : ∀ t, F t=1+iter A F 1 t) : ∀ n t,
    iter A F n t=iter A (fun _ => 1) n t+iter A F (n+1) t
  | 0,t => eqn t
  | n+1,t => by
    change (∫ s in (0:ℝ)..t, A s*iter A F n s) = (∫ s in (0:ℝ)..t, A s*iter A (fun _ => 1) n s)+(∫ s in (0:ℝ)..t, A s*iter A F (n+1) s)
    rw [← intervalIntegral.integral_add ((ha.mul (continuous_iter ha continuous_const n)).intervalIntegrable ..)
       ((ha.mul (continuous_iter ha hf (n+1))).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro s _; dsimp only; rw [iterate_step ha hf eqn n s,mul_add]

theorem truncated {A F : ℝ → E} (ha : Continuous A) (hf : Continuous F)
    (eqn : ∀ t, F t=1+iter A F 1 t) (t : ℝ) : ∀ n,
    F t = (∑ k ∈ Finset.range n, iter A (fun _ => 1) k t) + iter A F n t
  | 0 => by simp [iter]
  | n+1 => by
    calc F t = _ := truncated ha hf eqn t n
         _ = _ := by rw [Finset.sum_range_succ,iterate_step ha hf eqn n t,add_assoc]

/-- Exact Dyson expansion, with factorial remainder, for a continuous bounded-generator orbit. -/
theorem expansion {A F : ℝ → E} (ha : Continuous A) (hf : Continuous F)
    (eqn : ∀ t, F t=1+iter A F 1 t) {t : ℝ} (ht : 0≤t) :
    HasSum (fun k => iter A (fun _ => 1) k t) (F t) := by
  obtain ⟨a,ma,ba⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) ha.norm.continuousOn
  obtain ⟨b,mb,bb⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) hf.norm.continuousOn
  have remainder (n : ℕ) := iter_bound ha hf (fun s hs => isMaxOn_iff.mp ba s hs) (fun s hs => isMaxOn_iff.mp bb s hs) (norm_nonneg _) n t ht le_rfl
  have zero : Tendsto (fun n => ‖F b‖*((‖A a‖*t)^n/(n.factorial:ℝ))) atTop (𝓝 0) := by
    simpa using ((expSeries_div_hasSum_exp ℝ (‖A a‖*t)).summable.tendsto_atTop_zero).const_mul ‖F b‖
  have vanish : Tendsto (fun n => iter A F n t) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ zero; intro n
    simpa only [mul_pow,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using remainder n
  have absSum : Summable (fun n => ‖iter A (fun _ => (1:E)) n t‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((expSeries_div_hasSum_exp ℝ (‖A a‖*t)).summable.mul_left ‖(1:E)‖)
    intro n
    simpa only [mul_pow,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
      iter_bound ha continuous_const (fun s hs => isMaxOn_iff.mp ba s hs) (fun _ _ => le_rfl) (norm_nonneg _) n t ht le_rfl (f := fun _ => (1:E))
  apply (hasSum_iff_tendsto_nat_of_summable_norm absSum).mpr
  have hh := (tendsto_const_nhds (x := F t)).sub vanish
  simpa using hh.congr' (Eventually.of_forall fun n => sub_eq_iff_eq_add.mpr (truncated ha hf eqn t n))

variable [CompleteSpace E]

def prop (H : E) (t : ℝ) := exp ℝ (t • H)

theorem prop_cont (H : E) : Continuous (prop H) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_exp_smul_const H t).continuousAt)

theorem cancel_prop (A : E) (t : ℝ) : prop A t*prop (-A) t=1 := by
  unfold prop; rw [smul_neg,← exp_add_of_commute ((Commute.refl _).neg_right),add_neg_cancel,exp_zero]

/-- Interaction picture for an actual pair of noncommuting generators, including finite matrices. -/
theorem duhamel (A B : E) (t : ℝ) (ht : 0≤t) :
    HasSum (fun k => iter (fun s => prop (-A) s*B*prop A s) (fun _ => 1) k t)
      (prop (-A) t*prop (A+B) t) := by
  let D := fun s => prop (-A) s*B*prop A s
  let F := fun s => prop (-A) s*prop (A+B) s
  have hd : Continuous D := ((prop_cont _).mul continuous_const).mul (prop_cont _)
  have hf : Continuous F := (prop_cont _).mul (prop_cont _)
  apply expansion hd hf _ ht
  intro u
  have der (s : ℝ) : HasDerivAt F (D s*F s) s := by
    have eq : D s*F s=prop (-A) s*(-A)*prop (A+B) s+prop (-A) s*((A+B)*prop (A+B) s) := by
      dsimp only [D,F]
      calc _ = prop (-A) s*B*(prop A s*prop (-A) s)*prop (A+B) s := by simp only [mul_assoc]
           _ = _ := by rw [cancel_prop,mul_one]; noncomm_ring
    rw [eq]
    exact (hasDerivAt_exp_smul_const (-A) s).mul (hasDerivAt_exp_smul_const' (A+B) s)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u) (fun s _ => der s)
    ((hd.mul hf).intervalIntegrable ..)
  have f0 : F 0=1 := by simp [F,prop]
  rw [f0] at h
  change F u=1+∫ s in (0:ℝ)..u, D s*F s
  rw [h]; abel

end
end MemoryProofs.Dyson

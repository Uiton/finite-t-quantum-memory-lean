import MemoryProofs.LogisticSemigroup
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace MemoryProofs.LogisticReturn
open Finset MemoryProofs.LogisticSemigroup
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {S P : Type*} [Fintype S] [Fintype P]

abbrev Operator (S : Type*) [Fintype S] := Obs S →L[ℝ] Obs S

def semigroup (A : Operator S) (t : ℝ) : Operator S := NormedSpace.exp ℝ (t • A)

theorem semigroup_derivative (A : Operator S) (f : Obs S) (s : ℝ) :
    HasDerivAt (fun t => semigroup A t f) (semigroup A s (A f)) s :=
  (ContinuousLinearMap.apply ℝ (Obs S) f).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_exp_smul_const A s)

theorem semigroup_comm (A : Operator S) (t : ℝ) : Commute A (semigroup A t) :=
  ((Commute.refl A).smul_right t).exp_right ℝ

/-- Positive uniformization. Adding a scalar holding rate and restoring
it outside the exponential leaves the original exact semigroup. -/
theorem semigroup_shift (A : Operator S) (c t : ℝ) (f : Obs S) :
    semigroup A t f = Real.exp (-t*c) • semigroup (A+c • 1) t f := by
  have split : t • A=t • (A+c • 1)+(-t*c) • (1:Operator S) := by
    simp only [smul_add,smul_smul]
    module
  have comm : Commute (t • (A+c • 1)) ((-t*c) • (1:Operator S)) :=
    (Commute.one_right _).smul_right _
  have scal : NormedSpace.exp ℝ ((-t*c) • (1:Operator S)) =
      Real.exp (-t*c) • (1:Operator S) := by
    rw [← Algebra.algebraMap_eq_smul_one,← NormedSpace.algebraMap_exp_comm,← Real.exp_eq_exp_ℝ,
      Algebra.algebraMap_eq_smul_one]
  unfold semigroup
  rw [split,NormedSpace.exp_add_of_commute comm,scal]
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,map_smul]

/-- A positive uniformization generator gives an order-preserving
semigroup at all nonnegative times. -/
theorem semigroup_positive (A : Operator S) (c : ℝ)
    (positive : ∀ f : Obs S, 0 ≤ f → 0 ≤ (A+c • 1) f)
    (t : ℝ) (ht : 0 ≤ t) (f : Obs S) (hf : 0 ≤ f) :
    0 ≤ semigroup A t f := by
  rw [semigroup_shift A c]
  intro x
  change 0 ≤ Real.exp (-t*c) * semigroup (A+c • 1) t f x
  apply mul_nonneg (Real.exp_pos _).le
  let B := t • (A+c • 1)
  let eval : Operator S →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj x).comp (ContinuousLinearMap.apply ℝ (Obs S) f)
  have powers (n : ℕ) : 0 ≤ (B^n) f := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact fun y => mul_nonneg ht (positive _ ih y)
  have sum := eval.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  change 0 ≤ eval (NormedSpace.exp ℝ B)
  rw [← sum.tsum_eq]
  apply tsum_nonneg
  intro n
  change 0 ≤ (↑n.factorial:ℝ)⁻¹ * (B^n) f x
  exact mul_nonneg (by positivity) (powers n x)

theorem semigroup_mono (A : Operator S) (c : ℝ)
    (positive : ∀ f : Obs S, 0 ≤ f → 0 ≤ (A+c • 1) f)
    (t : ℝ) (ht : 0 ≤ t) {f g : Obs S} (h : f ≤ g) :
    semigroup A t f ≤ semigroup A t g := by
  simpa only [map_sub,sub_nonneg] using semigroup_positive A c positive t ht (g-f) (sub_nonneg.mpr h)

theorem generator_plus_holding (e : S → ℝ) (dest : P → S → S) (β : ℝ)
    (f : Obs S) (x : S) :
    (generator e dest β+(Fintype.card P:ℝ) • 1) f x =
      ((Fintype.card P:ℝ)-∑ p, rate e dest β p x)*f x+
      ∑ p, rate e dest β p x*f (dest p x) := by
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.one_apply,generator_apply,
    mul_sub,sum_sub_distrib,← sum_mul]
  ring

theorem holding_positive (e : S → ℝ) (dest : P → S → S) (β : ℝ)
    (f : Obs S) (hf : 0 ≤ f) :
    0 ≤ (generator e dest β+(Fintype.card P:ℝ) • 1) f := by
  intro x
  rw [generator_plus_holding]
  have h : (∑ p, rate e dest β p x) ≤ (Fintype.card P:ℝ) := by
    simpa using (sum_le_sum (fun p _ => rate_le_one e dest β p x) :
      (∑ p, rate e dest β p x) ≤ ∑ _p : P, (1:ℝ))
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h) (hf x))
    (sum_nonneg fun p _ => mul_nonneg (rate_nonneg e dest β p x) (hf (dest p x)))

theorem clock_mono (e : S → ℝ) (dest : P → S → S) (β t : ℝ) (ht : 0 ≤ t)
    {f g : Obs S} (h : f ≤ g) :
    clock e dest β t f ≤ clock e dest β t g :=
  semigroup_mono _ (Fintype.card P:ℝ) (holding_positive e dest β) t ht h

theorem clock_one (e : S → ℝ) (dest : P → S → S) (β t : ℝ) :
    clock e dest β t (1:Obs S)=1 := by
  have hK : generator e dest β (1:Obs S)=0 := by
    funext x
    simp [generator_apply]
  have deriv (s : ℝ) : HasDerivAt (fun t => clock e dest β t (1:Obs S)) 0 s := by
    simpa only [hK,map_zero] using clock_derivative e dest β (1:Obs S) s
  rw [is_const_of_deriv_eq_zero (fun s => (deriv s).differentiableAt)
    (fun s => (deriv s).deriv) t 0,clock_zero]

/-- Unnormalized Gibbs weights. All pointwise transition estimates use
the ratio of these weights, so no lower bound on the partition function
is needed. -/
def weight (e : S → ℝ) (β : ℝ) (x : S) : ℝ := Real.exp (-β*e x)

omit [Fintype S] [Fintype P] in
theorem weight_pos (e : S → ℝ) (β : ℝ) (x : S) : 0 < weight e β x := Real.exp_pos _

omit [Fintype S] [Fintype P] in
theorem rate_balance (e : S → ℝ) (dest : P → S → S)
    (inv : ∀ p, Function.Involutive (dest p)) (β : ℝ) (p : P) (x : S) :
    weight e β x * rate e dest β p x =
      weight e β (dest p x)*rate e dest β p (dest p x) := by
  unfold weight rate
  rw [inv p x]
  exact logistic_balance β _ _

omit [Fintype P] in
private theorem sum_involution (dest : P → S → S) (inv : ∀ p, Function.Involutive (dest p))
    (p : P) (f : S → ℝ) : (∑ x, f (dest p x))=∑ x, f x :=
  Fintype.sum_equiv (inv p).toPerm (f ∘ dest p) f (fun _ => rfl)

theorem generator_stationary (e : S → ℝ) (dest : P → S → S)
    (inv : ∀ p, Function.Involutive (dest p)) (β : ℝ) (f : Obs S) :
    (∑ x, weight e β x*generator e dest β f x)=0 := by
  simp only [generator_apply,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro p _
  simp only [mul_sub,← mul_assoc,sum_sub_distrib]
  rw [sub_eq_zero]
  calc
    _ = ∑ x, (weight e β (dest p x)*rate e dest β p (dest p x))*f (dest p x) :=
      sum_congr rfl fun x _ => by rw [rate_balance e dest inv β p x]
    _ = _ := sum_involution dest inv p (fun x => (weight e β x*rate e dest β p x)*f x)

theorem clock_stationary (e : S → ℝ) (dest : P → S → S)
    (inv : ∀ p, Function.Involutive (dest p)) (β t : ℝ) (f : Obs S) :
    (∑ x, weight e β x*clock e dest β t f x)=∑ x, weight e β x*f x := by
  let A := generator e dest β
  let eval : Obs S →L[ℝ] ℝ := ∑ x, weight e β x • ContinuousLinearMap.proj x
  have form (g : Obs S) : eval g=∑ x, weight e β x*g x := by
    simp [eval,ContinuousLinearMap.sum_apply]
  have derivative (s : ℝ) :
      HasDerivAt (fun t => eval (semigroup A t f)) 0 s := by
    have h := eval.hasFDerivAt.comp_hasDerivAt s (semigroup_derivative A f s)
    have comm := congrArg (fun Q : Operator S => Q f) (semigroup_comm A s).eq
    change A (semigroup A s f)=semigroup A s (A f) at comm
    rw [← comm,form,generator_stationary e dest inv β] at h
    exact h
  have eq := is_const_of_deriv_eq_zero (fun s => (derivative s).differentiableAt)
    (fun s => (derivative s).deriv) t 0
  change eval (clock e dest β t f)=eval (clock e dest β 0 f) at eq
  rwa [form,form,clock_zero] at eq

/-- Domination of a row by the Gibbs measure. For any nonnegative
observable, the expectation from one state is bounded by its Gibbs
mass divided by the weight of that state. -/
theorem gibbs_domination (e : S → ℝ) (dest : P → S → S)
    (inv : ∀ p, Function.Involutive (dest p)) (β t : ℝ) (ht : 0 ≤ t)
    (f : Obs S) (hf : 0 ≤ f) (x : S) :
    clock e dest β t f x ≤ (∑ y, weight e β y*f y)/weight e β x := by
  have pos : 0 ≤ clock e dest β t f :=
    semigroup_positive _ (Fintype.card P:ℝ) (holding_positive e dest β) t ht f hf
  have term : weight e β x*clock e dest β t f x ≤ ∑ y, weight e β y*clock e dest β t f y :=
    single_le_sum (f := fun y => weight e β y*clock e dest β t f y)
      (fun y _ => mul_nonneg (weight_pos e β y).le (pos y)) (mem_univ x)
  rwa [le_div_iff₀ (weight_pos e β x),mul_comm,← clock_stationary e dest inv β t f]

end
end MemoryProofs.LogisticReturn

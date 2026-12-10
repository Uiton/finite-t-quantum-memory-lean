import MemoryProofs.JointGibbs
import Mathlib.Data.Nat.Choose.Bounds

namespace MemoryProofs.EntireWeights
open Finset Filter MemoryProofs.MomentEstimates
open scoped BigOperators Topology
noncomputable section

def weight (a : ℝ) (n : ℕ) := a^n * (n.factorial:ℝ)
theorem nonneg {a : ℝ} (ha : 0≤a) (n : ℕ) : 0≤weight a n := mul_nonneg (pow_nonneg ha n) (Nat.cast_nonneg _)

theorem gaussian {v a : ℝ} (hv : 0≤v) (ha : 0<a) (n : ℕ) :
    Wick.moment v n ≤ Real.exp (v*(a⁻¹)^2/2)*weight a n := by
  have h := Wick.gaussian_sum v a⁻¹
  have b := sum_le_hasSum ({n} : Finset ℕ) (fun i _ => mul_nonneg (by positivity)
    (show 0≤Wick.moment v i from mixed_nonneg hv hv 0 i)) h
  rw [sum_singleton] at b
  have pos : 0<weight a n := mul_pos (pow_pos ha _) (Nat.cast_pos.mpr n.factorial_pos)
  have e : (a⁻¹)^n/(n.factorial:ℝ)=(weight a n)⁻¹ := by simp [weight,div_eq_mul_inv,mul_comm]
  rw [e,← div_eq_inv_mul] at b
  exact (div_le_iff₀ pos).mp b

theorem add {a : ℝ} (ha : 0≤a) (p n : ℕ) :
    weight a (p+n)≤weight (2*a) p*weight (2*a) n := by
  have fact : ((p+n).factorial:ℝ)≤2^(p+n)*(p.factorial:ℝ)*(n.factorial:ℝ) := by
    have choose : (p+n).choose n≤2^(p+n) := by
      by_cases h : 0<p+n
      · exact (Nat.choose_le_two_pow _ _ h).le
      · have h₁ : p=0 := by omega
        have h₂ : n=0 := by omega
        simp [h₁,h₂]
    have f := Nat.mul_le_mul_right n.factorial (Nat.mul_le_mul_right p.factorial choose)
    rw [Nat.add_choose_mul_factorial_mul_factorial] at f
    exact_mod_cast f
  exact (mul_le_mul_of_nonneg_left fact (pow_nonneg ha _)).trans_eq (by simp only [weight,mul_pow,pow_add]; ring)

theorem radius {a b : ℝ} (ha : 0<a) (hb : 0≤b) :
    ∃ u : ℝ, 0<u ∧ 2*u≤a ∧ b*(2*u)≤1/2 := by
  let u := min (a/2) ((1/4)/(1+b))
  have d : 0<1+b := by linarith
  refine ⟨u,lt_min (by positivity) (by positivity),by linarith [min_le_left (a/2) ((1/4)/(1+b))],?_⟩
  have e : u*(1+b)≤1/4 := (le_div_iff₀ d).mp (min_le_right ..)
  have pos : 0≤u := le_min (by positivity) (by positivity)
  nlinarith

/-- Absolute volume of one further ordered branch, after summing all its
labels. The scale in the number of external fields can be kept arbitrary. -/
theorem branch {a u b : ℝ} (hu : 0≤u) (hb : 0≤b) (small : 2*u≤a) (geo : b*(2*u)≤1/2) (p n : ℕ) :
    coeff b n*weight u (p+n)≤weight a p*(1/2:ℝ)^n := by
  have q := mul_le_mul_of_nonneg_left (add hu p n) (show 0≤coeff b n by unfold coeff; positivity)
  apply q.trans
  have e : coeff b n*(weight (2*u) p*weight (2*u) n)=weight (2*u) p*(b*(2*u))^n := by
    unfold coeff weight; simp only [mul_pow]; field_simp; ring
  rw [e]
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) geo n) (by positivity) (nonneg ((mul_nonneg (by norm_num) hu).trans small) p)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) small p) (Nat.cast_nonneg _)

theorem geometric : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1) using 1
  norm_num

end
end MemoryProofs.EntireWeights

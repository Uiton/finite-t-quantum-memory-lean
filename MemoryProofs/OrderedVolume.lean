import MemoryProofs.PhysicalMoments
import Mathlib.Data.Nat.Choose.Cast
namespace MemoryProofs.OrderedVolume
open MemoryProofs.MomentEstimates MemoryProofs.Dyson MemoryProofs.Thermal
open Finset MeasureTheory Matrix
open scoped BigOperators Matrix.L2OpNorm
noncomputable section

/-- Integrating over the actual ordered simplex gives its factorial volume. -/
theorem simplex : ∀ n (t : ℝ), iter (fun _ : ℝ => (1:ℝ)) (fun _ => 1) n t=coeff t n
  | 0,t => by simp [iter,coeff]
  | n+1,t => by
    simp only [iter,one_mul,simplex n,coeff]
    rw [intervalIntegral.integral_div,integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,div_eq_mul_inv,_root_.mul_inv_rev]
    ring

theorem interleavings (s x : ℝ) (n k : ℕ) (hk : k≤n) :
    (n.choose k:ℝ)*s^k*x^(n-k)/(n.factorial:ℝ)=coeff s k*coeff x (n-k) := by
  rw [Nat.cast_choose ℝ hk]; unfold coeff
  field_simp
  ring

theorem join_branches (s x : ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), coeff s k*coeff x (n-k))=coeff (s+x) n := by
  unfold coeff
  rw [add_pow,Finset.sum_div]
  apply sum_congr rfl; intro k hk
  have h := interleavings s x n k (Nat.le_of_lt_succ (mem_range.mp hk))
  simpa only [coeff,mul_comm,mul_assoc,mul_left_comm] using h.symm

def branches : List ℝ → ℕ → ℝ
  | [],n => coeff 0 n
  | t::ts,n => ∑ k ∈ range (n+1), coeff t k*branches ts (n-k)

theorem contour_volume (lengths : List ℝ) (n : ℕ) : branches lengths n=coeff lengths.sum n := by
  induction lengths generalizing n with
  | nil => rfl
  | cons s xs ih => simp only [branches,ih,join_branches,List.sum_cons]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem entry_le_norm (A : Mat I) (i j : I) : ‖A i j‖≤‖A‖ := by
  let e := EuclideanSpace.single j (1:ℂ)
  let y : EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm (A *ᵥ e)
  have a : ‖y i‖≤‖y‖ := PiLp.norm_apply_le y i
  have b := Matrix.l2_opNorm_mulVec A e
  have yi : y i=A i j := by
    change (∑ l, A i l*EuclideanSpace.single j (1:ℂ) l)=A i j
    simp [EuclideanSpace.single_apply,mul_ite]
  rw [yi] at a
  simpa [e] using a.trans b

theorem trace_bound (A : Mat I) : ‖A.trace‖≤Fintype.card I*‖A‖ := by
  apply (norm_sum_le _ _).trans
  calc (∑ i, ‖A i i‖) ≤ ∑ _ : I, ‖A‖ := sum_le_sum fun i _ => entry_le_norm A i i
       _ = _ := by simp

theorem spin_trace (ops : List (Mat I)) : ‖ops.prod.trace‖≤Fintype.card I*(ops.map (fun a => ‖a‖)).prod := by
  apply (trace_bound _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  induction ops with
  | nil =>
    exact MemoryProofs.Diagonal.norm_unitary_le (G := (1:Mat I)) (by simp)
  | cons a t ih =>
    exact (Matrix.l2_opNorm_mul a t.prod).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg a))

end
end MemoryProofs.OrderedVolume

import MemoryProofs.PinnedWick
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic
namespace MemoryProofs.GaussianMoments
open MemoryProofs.PinnedWick ProbabilityTheory MeasureTheory
open scoped NNReal
noncomputable section

theorem shift_succ (v μ : ℝ) (n : ℕ) :
    shifted v μ (n+1)=(n:ℝ)*v*shifted v μ (n-1)+μ*shifted v μ n := by
  cases n <;> simp [shifted]

theorem shift_derivative (v : ℝ) : ∀ n μ, HasDerivAt (fun y => shifted v y n)
    ((n:ℝ)*shifted v μ (n-1)) μ
  | 0,μ => by simpa [shifted] using hasDerivAt_const μ (1:ℝ)
  | 1,μ => by simpa [shifted] using hasDerivAt_id μ
  | n+2,μ => by
    have a := (shift_derivative v n μ).const_mul ((n+1:ℝ)*v)
    have b := (hasDerivAt_id μ).mul (shift_derivative v (n+1) μ)
    convert a.add b using 1
    · push_cast; simp only [id_eq,Nat.add_sub_cancel]
      have h := shift_succ v μ n
      rw [h]; ring

theorem exp_derivative (μ v : ℝ) : ∀ n,
    iteratedDeriv n (fun t => Real.exp (μ*t+v*t^2/2)) =
    fun t => shifted v (μ+v*t) n*Real.exp (μ*t+v*t^2/2)
  | 0 => by simp [shifted]
  | n+1 => by
    rw [iteratedDeriv_succ,exp_derivative μ v n]
    funext t
    have aff : HasDerivAt (fun t : ℝ => μ+v*t) v t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_add μ
    have quad : HasDerivAt (fun t : ℝ => μ*t+v*t^2/2) (μ+v*t) t := by
      convert (((hasDerivAt_id t).const_mul μ).add (((hasDerivAt_pow 2 t).const_mul v).div_const 2)) using 1; ring
    have f := (((shift_derivative v n (μ+v*t)).comp t aff).mul quad.exp).deriv
    simp only [Function.comp_apply] at f
    rw [f,shift_succ]
    ring

/-- Identification of every pinned polynomial with a Lebesgue Gaussian moment,
including zero variance. No formal differentiation under an unverified integral. -/
theorem gaussian_tilt (μ : ℝ) (v : ℝ≥0) (t : ℝ) (p : ℕ) :
    (∫ x : ℝ, x^p*Real.exp (t*x) ∂gaussianReal μ v) =
      shifted v (μ+v*t) p * Real.exp (μ*t+v*t^2/2) := by
  have mg : mgf id (gaussianReal μ v) = fun t => Real.exp (μ*t+v*t^2/2) := by
    funext s; exact mgf_gaussianReal (by simp) s
  have all : integrableExpSet id (gaussianReal μ v) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro s
    by_contra bad
    have zero : mgf id (gaussianReal μ v) s=0 := integral_undef bad
    rw [mg] at zero
    exact (Real.exp_pos _).ne' zero
  have ht : t∈interior (integrableExpSet id (gaussianReal μ v)) := by simp [all]
  simpa [mg,exp_derivative] using (iteratedDeriv_mgf ht p).symm

theorem actual_moment (μ : ℝ) (v : ℝ≥0) (p : ℕ) :
    (∫ x : ℝ, x^p ∂gaussianReal μ v) = shifted v μ p := by simpa using gaussian_tilt μ v 0 p

end
end MemoryProofs.GaussianMoments

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

namespace MemoryProofs.Diagonal
open Matrix
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]
noncomputable section
def realDiag (e : n → ℝ) : Matrix n n ℂ := Matrix.diagonal fun i => (e i : ℂ)

theorem diag_norm_le (v : n → ℂ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖v i‖ ≤ c) :
    ‖Matrix.diagonal v‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  let y : EuclideanSpace ℂ n := (WithLp.equiv 2 _).symm (fun i => v i * x i)
  change ‖(WithLp.equiv 2 _).symm ((Matrix.diagonal v) *ᵥ fun i => x i)‖ ≤ c*‖x‖
  have eq : (Matrix.diagonal v) *ᵥ (fun i => x i) = fun i => v i * x i := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [eq]
  change ‖y‖ ≤ c*‖x‖
  have sq (z : EuclideanSpace ℂ n) : ‖z‖^2 = ∑ i, ‖z i‖^2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt]; positivity
  have hb : ‖y‖^2 ≤ (c*‖x‖)^2 := calc
    _ = ∑ i, ‖v i * x i‖^2 := sq y
    _ ≤ ∑ i, c^2 * ‖x i‖^2 := by
      apply Finset.sum_le_sum; intro i _
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) _) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_pow, sq]
  nlinarith [mul_nonneg hc (norm_nonneg x),norm_nonneg y]

theorem realDiag_mono {e f : n → ℝ} (h : ∀ i, e i ≤ f i) :
    (realDiag f - realDiag e).PosSemidef := by
  unfold realDiag
  rw [Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ (f i : ℂ) - (e i : ℂ)
  exact sub_nonneg.mpr (by exact_mod_cast h i)

theorem exp_realDiag (a : ℝ) (e : n → ℝ) :
    NormedSpace.exp ℂ ((a : ℂ) • realDiag e) = realDiag (fun i => Real.exp (a*e i)) := by
  unfold realDiag
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  apply congrArg Matrix.diagonal
  funext i
  change NormedSpace.exp ℂ ((a : ℂ) * (e i : ℂ)) = (Real.exp (a*e i) : ℂ)
  rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp, Complex.ofReal_mul]

theorem norm_unitary_le {G : Matrix n n ℂ} (hu : Gᴴ*G=1) : ‖G‖ ≤ 1 := by
  have hid : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    simpa only [Matrix.diagonal_one] using
      (diag_norm_le (fun _ : n => (1 : ℂ)) (c := 1) zero_le_one (fun _ => by simp))
  have he := Matrix.l2_opNorm_conjTranspose_mul_self G
  rw [hu] at he
  nlinarith [norm_nonneg G]

end
end MemoryProofs.Diagonal

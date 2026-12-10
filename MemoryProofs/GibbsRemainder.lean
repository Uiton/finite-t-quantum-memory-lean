import MemoryProofs.DisorderedPartition

namespace MemoryProofs.GibbsRemainder
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.MomentEstimates
open MemoryProofs.GibbsQuadrature MemoryProofs.GibbsExhaustion
open scoped BigOperators Topology Matrix.L2OpNorm
noncomputable section

/-- Pairing the even coefficients gives the ordinary exponential Taylor
polynomial; the centered field has no odd coefficients. -/
theorem paired_prefix (x v : ℝ) (p : ℕ) :
    (∑ n ∈ range (2*p), coeff x n*Wick.moment v n)=∑ q ∈ range p, coeff (v*x^2/2) q := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ,show 2*p+2=(2*p+1)+1 by omega,sum_range_succ,sum_range_succ,ih,Wick.odd_moment,mul_zero,add_zero,sum_range_succ]
    rw [coeff,Wick.even_coeff]; rfl

theorem remainder (a : ℕ → ℂ) (d v x : ℝ)
    (bound : ∀ n, ‖a n‖≤d*(coeff x n*Wick.moment v n)) (p : ℕ) :
    Summable (fun n => ‖a n‖) ∧ (∀ l, a (2*l+1)=0) ∧
      ‖(∑' n, a n)-∑ n ∈ range (2*p), a n‖ ≤
        d*(Real.exp (v*x^2/2)-∑ l ∈ range p, coeff (v*x^2/2) l) := by
  let f (n : ℕ) := d*(coeff x n*Wick.moment v n)
  have g : HasSum f (d*Real.exp (v*x^2/2)) := (Wick.gaussian_sum v x).mul_left d
  have h := Summable.of_nonneg_of_le (fun n => norm_nonneg (a n)) bound g.summable
  refine ⟨h,fun l => norm_le_zero_iff.mp (by simpa only [Wick.odd_moment,mul_zero] using bound (2*l+1)),?_⟩
  let t := 2*p
  have tail₁ : Summable (fun n => ‖a (n+t)‖) := (summable_nat_add_iff t).2 h
  have tail₂ : Summable (fun n => f (n+t)) := (summable_nat_add_iff t).2 g.summable
  have split := h.of_norm.sum_add_tsum_nat_add t
  have total := g.summable.sum_add_tsum_nat_add t
  rw [g.tsum_eq] at total
  have pre : (∑ n ∈ range t, f n)=d*∑ l ∈ range p, coeff (v*x^2/2) l := by
    unfold f t; rw [← mul_sum,paired_prefix]
  rw [pre] at total
  rw [← split,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm tail₁).trans ((tail₁.tsum_le_tsum (fun n => bound (n+t)) tail₂).trans_eq (by linarith))

variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

/-- Certified truncation error for the interacting continuum partition series,
in terms of the number of retained pairs. Only the physical model bounds enter. -/
theorem continuum (K : Mat S) (hk : K.IsHermitian) (A : J → Mat S) (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β v δ g : ℝ} (hp : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v)
    (support : ∀ j, ∀ᵐ u ∂μ j, 0<u) (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g)
    (size : ∀ j, ‖A j‖≤g) (j₀ : J) (p : ℕ) :
    let a := grade K A (GibbsQuadrature.continuum μ β) β
    let y := (Fintype.card J*v)*(β*g)^2/2
    Summable (fun n => ‖a n‖) ∧ (∀ l, a (2*l+1)=0) ∧
      ‖series K A (GibbsQuadrature.continuum μ β) β-∑ n ∈ range (2*p), a n‖≤
        (Fintype.card S*Real.exp (β*δ))*(Real.exp y-∑ l ∈ range p, coeff y l) := by
  apply remainder
  intro n
  have h := integral_limits K A μ hk hp hv mass support floor hg size j₀ n
  have b := ForwardGibbs.order K hk A μ hp hv mass floor hg size j₀
  have mlim : Tendsto (fun m => grade K A (mesh μ β m) β n) atTop (𝓝 (grade K A (GibbsQuadrature.continuum μ β) β n)) :=
    tendsto_finset_sum univ (fun w _ => (h w).2)
  apply le_of_tendsto mlim.norm; apply Eventually.of_forall; intro m
  have klim := tendsto_finset_sum univ (fun (w : Fin n → J) _ => (h w).1 m)
  exact le_of_tendsto klim.norm (Eventually.of_forall (fun k => b m k n))

end
end MemoryProofs.GibbsRemainder

import MemoryProofs.ReverseQuadrature

namespace MemoryProofs.ReverseExhaustion
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.BranchExpansion
open MemoryProofs.ReverseWords MemoryProofs.ReverseGibbs MemoryProofs.OrderedIntegrals MemoryProofs.MomentEstimates
open MemoryProofs.GibbsQuadrature (mesh continuum)
open scoped Matrix.L2OpNorm BigOperators Topology
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

def grade (K Q : Mat S) (A : J → Mat S) (C : J → ℂ → ℂ → ℂ) (β : ℝ) (n : ℕ) :=
  ∑ w : Fin n → J, simplex n (ReverseQuadrature.value K Q A C β w) β

def series (K Q : Mat S) (A : J → Mat S) (C : J → ℂ → ℂ → ℂ) (β : ℝ) := ∑' n, grade K Q A C β n

def relative (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) :=
  (weight Q β m k*heat (GibbsExhaustion.joint K A μ β m k) (β:ℂ)).trace/(bathHeat J β m k).trace

theorem normalization_ne (J : Type*) [Fintype J] {β : ℝ} (hp : 0<β) (m : ℕ) :
    PhysicalBank.rawFactor J β m≠0 := by
  apply pow_ne_zero; apply prod_ne_zero_iff.mpr; intro j _
  have lt : GridBath.boltz β m j<1 := Real.exp_lt_one_iff.mpr (by have := GridBath.freq_pos m j; nlinarith)
  exact_mod_cast sub_ne_zero.mpr lt.ne'

variable {H V Q : Mat S} {A : J → Mat S} (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
variable {β d a v : ℝ} (b : Bath μ β v) (c : Control H V Q A β d a) (j₀ : J)

include b c j₀

theorem raw_limits :
    (∀ m, Tendsto (raw (H+V) Q A μ β m) atTop (𝓝 (series (H+V) Q A (mesh μ β m) β))) ∧
    Tendsto (fun m => series (H+V) Q A (mesh μ β m) β) atTop (𝓝 (series (H+V) Q A (continuum μ β) β)) := by
  let cost (n : ℕ) := prefactor Q d β*(coeff (β*a) n*Wick.moment (Fintype.card J*v) n)
  let box (m k n : ℕ) := ∑ w : Fin n → J, coefficient (H+V) Q A μ β b.beta.le m k n w
  have summ : Summable cost := ((Wick.gaussian_sum (Fintype.card J*v) (β*a)).mul_left (prefactor Q d β)).summable
  have cap (m k n : ℕ) : ‖box m k n‖≤cost n := order μ b c j₀ m k n
  have ord := ReverseQuadrature.integral_limits Q A μ b c j₀
  have num (m n : ℕ) : Tendsto (fun k => box m k n) atTop (𝓝 (grade (H+V) Q A (mesh μ β m) β n)) :=
    tendsto_finset_sum univ (fun w _ => (ord n w).1 m)
  have grid (n : ℕ) : Tendsto (fun m => grade (H+V) Q A (mesh μ β m) β n) atTop (𝓝 (grade (H+V) Q A (continuum μ β) β n)) :=
    tendsto_finset_sum univ (fun w _ => (ord n w).2)
  constructor
  · intro m; exact (tendsto_tsum_of_dominated_convergence summ (num m)
      (Eventually.of_forall (fun k n => cap m k n))).congr (fun k => (raw_series (H+V) Q A μ β b.beta.le m k).symm)
  · exact tendsto_tsum_of_dominated_convergence summ grid (Eventually.of_forall (fun m n =>
      le_of_tendsto (num m n).norm (Eventually.of_forall (fun k => cap m k n))))

/-- Remove the number cutoff with the finite free bath's own partition
function, then refine the frequency grid at fixed chip volume. -/
theorem physical_limits :
    (∀ m, Tendsto (relative (H+V) Q A μ β m) atTop (𝓝 (series (H+V) Q A (mesh μ β m) β))) ∧
    Tendsto (fun m => series (H+V) Q A (mesh μ β m) β) atTop (𝓝 (series (H+V) Q A (continuum μ β) β)) := by
  have r := raw_limits μ b c j₀
  refine ⟨fun m => ?_,r.2⟩
  have f := (r.1 m).div (GibbsExhaustion.free_limit (J := J) b.beta m) one_ne_zero
  rw [div_one] at f
  exact f.congr (fun k => mul_div_mul_left _ _ (normalization_ne J b.beta m))

theorem continuum_upper :
    ‖series (H+V) Q A (continuum μ β) β‖≤prefactor Q d β*Real.exp ((Fintype.card J*v)*(β*a)^2/2) := by
  have r := raw_limits μ b c j₀
  exact le_of_tendsto r.2.norm (Eventually.of_forall (fun m => le_of_tendsto (r.1 m).norm
    (Eventually.of_forall (fun k => upper μ b c j₀ m k))))

end
end MemoryProofs.ReverseExhaustion

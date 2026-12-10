import MemoryProofs.ThermalTests

namespace MemoryProofs.ContourBranch
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.ThermalTests
open MemoryProofs.LabelledDyson MemoryProofs.OrderedIntegrals MemoryProofs.BranchExpansion
open scoped Matrix.L2OpNorm BigOperators Topology Kronecker
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

structure Branch (S J : Type*) [Fintype S] [DecidableEq S] where
  spin : J → ℝ → Mat S
  time : ℝ → ℂ
  duration : ℝ
  duration_nonneg : 0≤duration
  spin_cont : ∀ j, Continuous (spin j)
  time_cont : Continuous time

variable (b : Branch S J)

def fields {n : ℕ} (l : Fin n → J) (s : Fin n → ℝ) : Word J := List.ofFn (fun i => (l i,b.time (s i)))
def spins {n : ℕ} (l : Fin n → J) (s : Fin n → ℝ) := (List.ofFn (fun i => b.spin (l i) (s i))).prod
def letter (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (j : J) (t : ℝ) : Mat (S × Box J d) :=
  b.spin j t ⊗ₖ PhysicalBank.insertion μ β d.1 (d.2+1) j (b.time t)
def dyson (μ : J → Measure ℝ) (β : ℝ) (d : Cut) :=
  ∑' q : History J, term (letter b μ β d) q.1 q.2 b.duration

def integrate (v : Value S J) : Value S J := fun X w =>
  ∑' n, ∑ l : Fin n → J, simplex n (fun s => v (X*spins b l s) (w++fields b l s)) b.duration

theorem heat_cont {D : Type*} [Fintype D] [DecidableEq D] (K : Mat D) : Continuous (heat K) := by
  unfold heat; exact (NormedSpace.exp_continuous (𝕂 := ℂ)).comp (continuous_id.smul continuous_const)

theorem continuous_letter (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (j : J) : Continuous (letter b μ β d j) := by
  let F := PhysicalBank.free J d.1 (d.2+1)
  have rotated : Continuous (fun t => PhysicalBank.insertion μ β d.1 (d.2+1) j (b.time t)) := by
    simp_rw [← PhysicalBank.rotate μ β d.1 (d.2+1) j (b.time _)]
    exact (((heat_cont F).comp b.time_cont).mul continuous_const).mul ((heat_cont F).comp b.time_cont.neg)
  apply continuous_matrix; intro i k
  exact ((continuous_apply_apply ..).comp (b.spin_cont j)).mul ((continuous_apply_apply ..).comp rotated)

theorem tensor_word (μ : J → Measure ℝ) (β : ℝ) (d : Cut) {n : ℕ} (l : Fin n → J) (s : Fin n → ℝ) :
    (List.ofFn (fun i => letter b μ β d (l i) (s i))).prod=
      spins b l s ⊗ₖ PhysicalBank.product μ β d.1 (d.2+1) (fields b l s) := by
  let ops := List.ofFn (fun i => (b.spin (l i) (s i),PhysicalBank.insertion μ β d.1 (d.2+1) (l i) (b.time (s i))))
  simpa only [ops,List.map_ofFn,Function.comp_def,letter,spins,fields,PhysicalBank.product] using TensorDynamics.word ops

def tester (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (X : Mat S) (w : Word J) (R : Family S J) :=
  (evalMap μ β d X w).comp ((ContinuousLinearMap.mul ℝ (Mat (S × Box J d))).flip (R d))

theorem sample (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (X : Mat S) (w : Word J) (R : Family S J)
    {n : ℕ} (l : Fin n → J) (s : Fin n → ℝ) :
    tester μ β d X w R (List.ofFn (fun i => letter b μ β d (l i) (s i))).prod =
      evalBox μ β d (X*spins b l s) (w++fields b l s) (R d) := by
  rw [tensor_word,← ThermalTests.insert μ β d X (spins b l s) w (fields b l s) (R d)]
  exact evalMap_apply μ β d X w ((spins b l s ⊗ₖ PhysicalBank.product μ β d.1 (d.2+1) (fields b l s))*R d)

theorem continuous_sample (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (X : Mat S) (w : Word J) (R : Family S J)
    (n : ℕ) (l : Fin n → J) :
    Continuous (fun s => evalBox μ β d (X*spins b l s) (w++fields b l s) (R d)) := by
  simp_rw [← sample b μ β d X w R l]
  exact (tester μ β d X w R).continuous.comp
    (ReverseGibbs.finite_product n _ (fun i => (continuous_letter b μ β d (l i)).comp (continuous_apply i)))

theorem exact_series (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (X : Mat S) (w : Word J) (R : Family S J) :
    evalBox μ β d X w (dyson b μ β d*R d)=integrate b (fun X w => evalBox μ β d X w (R d)) X w := by
  let f := tester μ β d X w R
  let K := letter b μ β d
  have hc := continuous_letter b μ β d
  have conv := ((absolute K hc b.duration_nonneg).of_norm.hasSum).mapL f
  rw [← evalMap_apply]; change f (∑' q : History J, term K q.1 q.2 b.duration)=_
  rw [← conv.tsum_eq,conv.summable.tsum_sigma]
  unfold integrate
  apply tsum_congr; intro n; rw [tsum_fintype]
  apply sum_congr rfl; intro l _
  exact (tested K hc n l b.duration f).trans
    (congrArg (fun g => simplex n g b.duration) (funext (sample b μ β d X w R l)))

omit [Fintype J] [DecidableEq J] in
theorem spin_bound {g : ℝ} (hg : 0≤g) (h : ∀ j t, t∈Set.Icc 0 b.duration → ‖b.spin j t‖≤g)
    (n : ℕ) (l : Fin n → J) (s : Fin n → ℝ) (range : ∀ i, s i∈Set.Icc 0 b.duration) :
    ‖spins b l s‖≤g^n := by
  induction n with
  | zero => simpa [spins] using (Diagonal.norm_unitary_le (G := (1:Mat S)) (by simp))
  | succ n ih =>
    rw [spins,List.ofFn_succ,List.prod_cons,pow_succ']
    exact (norm_mul_le ..).trans (mul_le_mul (h _ _ (range 0))
      (ih (Fin.tail l) (Fin.tail s) (fun i => range i.succ)) (norm_nonneg _) hg)

end
end MemoryProofs.ContourBranch

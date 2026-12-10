import MemoryProofs.GibbsQuadrature
import MemoryProofs.ProtocolMoments

namespace MemoryProofs.GibbsExhaustion
open Finset Filter Matrix MeasureTheory MemoryProofs.Thermal MemoryProofs.BranchExpansion MemoryProofs.LabelledDyson
open MemoryProofs.ForwardGibbs MemoryProofs.OrderedIntegrals MemoryProofs.GibbsQuadrature MemoryProofs.MomentEstimates
open scoped BigOperators Matrix.L2OpNorm Topology
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

def joint (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) :=
  base K m k+∑ j, coupling A μ β m k j

def relative (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) :=
  (heat (joint K A μ β m k) (-(β:ℂ))).trace / (heat (PhysicalBank.free J m k) (-(β:ℂ))).trace

def raw (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) :=
  PhysicalBank.rawFactor J β m*(heat (joint K A μ β m k) (-(β:ℂ))).trace

def grade (K : Mat S) (A : J → Mat S) (C : J → ℂ → ℂ → ℂ) (β : ℝ) (n : ℕ) :=
  ∑ w : Fin n → J, simplex n (GibbsQuadrature.value K A C β w) β

def series (K : Mat S) (A : J → Mat S) (C : J → ℂ → ℂ → ℂ) (β : ℝ) := ∑' n, grade K A C β n

theorem raw_series (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (hp : 0≤β) (m k : ℕ) :
    raw K A μ β m k=∑' n, ∑ w : Fin n → J,
      PhysicalBank.rawFactor J β m*((expansion K A μ β hp m k).term ⟨n,w⟩).trace := by
  let E := expansion K A μ β hp m k
  let c := PhysicalBank.rawFactor J β m
  let f : Mat (S × PhysicalBank.Config J m k) →L[ℝ] ℂ := c • ContourIntegrals.traceMap
  have h : HasSum (fun q : History J => c*(E.term q).trace) (raw K A μ β m k) := by
    simpa only [raw,joint,mul_neg_one] using E.identity.mapL f
  rw [← h.tsum_eq,h.summable.tsum_sigma]
  simp only [tsum_fintype,E,c]

variable (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]

theorem raw_limits (hk : K.IsHermitian) {β v δ g : ℝ} (hp : 0<β) (hv : 0≤v)
    (mass : ∀ j, (μ j).real Set.univ≤v) (support : ∀ j, ∀ᵐ u ∂μ j, 0<u)
    (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (size : ∀ j, ‖A j‖≤g) (j₀ : J) :
    (∀ m, Tendsto (raw K A μ β m) atTop (𝓝 (series K A (mesh μ β m) β))) ∧
    Tendsto (fun m => series K A (mesh μ β m) β) atTop (𝓝 (series K A (continuum μ β) β)) := by
  let cost (n : ℕ) := (Fintype.card S*Real.exp (β*δ))*(coeff (β*g) n*Wick.moment (Fintype.card J*v) n)
  let box (m k n : ℕ) := ∑ w : Fin n → J, PhysicalBank.rawFactor J β m*((expansion K A μ β hp.le m k).term ⟨n,w⟩).trace
  have summ : Summable cost := ((Wick.gaussian_sum (Fintype.card J*v) (β*g)).mul_left (Fintype.card S*Real.exp (β*δ))).summable
  have b (m k n : ℕ) : ‖box m k n‖≤cost n := ForwardGibbs.order K hk A μ hp hv mass floor hg size j₀ m k n
  have ord := integral_limits K A μ hk hp hv mass support floor hg size j₀
  have num (m n : ℕ) : Tendsto (fun k => box m k n) atTop (𝓝 (grade K A (mesh μ β m) β n)) :=
    tendsto_finset_sum univ (fun w _ => (ord n w).1 m)
  have grid (n : ℕ) : Tendsto (fun m => grade K A (mesh μ β m) β n) atTop (𝓝 (grade K A (continuum μ β) β n)) :=
    tendsto_finset_sum univ (fun w _ => (ord n w).2)
  constructor
  · intro m; exact (tendsto_tsum_of_dominated_convergence summ (num m)
      (Eventually.of_forall (fun k n => b m k n))).congr (fun k => (raw_series K A μ β hp.le m k).symm)
  · exact tendsto_tsum_of_dominated_convergence summ grid (Eventually.of_forall (fun m n =>
      le_of_tendsto (num m n).norm (Eventually.of_forall (fun k => b m k n))))

/-- The full-free normalization of the empty matrix word tends to one at
fixed mesh. This cancels the free normalization exactly in the relative trace. -/
theorem free_limit {β : ℝ} (hp : 0<β) (m : ℕ) :
    Tendsto (fun k => PhysicalBank.rawFactor J β m*(heat (PhysicalBank.free J m k) (-(β:ℂ))).trace) atTop (𝓝 1) := by
  let empty := fun _ : J => (0 : Measure ℝ)
  have hw (k : ℕ) := PhysicalBank.raw empty β m k []
  have h := TensorReservoir.tensor_word_limit empty β id hp m ([] : List (J × ℂ))
  simp only [PhysicalBank.product,List.map_nil,List.prod_nil,Matrix.mul_one] at hw
  simpa only [WickLists.eval,Wick.word,List.length_nil] using h.congr (fun k => (hw k).symm)

theorem physical_limits (hk : K.IsHermitian) {β v δ g : ℝ} (hp : 0<β) (hv : 0≤v)
    (mass : ∀ j, (μ j).real Set.univ≤v) (support : ∀ j, ∀ᵐ u ∂μ j, 0<u)
    (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (size : ∀ j, ‖A j‖≤g) (j₀ : J) :
    (∀ m, Tendsto (relative K A μ β m) atTop (𝓝 (series K A (mesh μ β m) β))) ∧
    Tendsto (fun m => series K A (mesh μ β m) β) atTop (𝓝 (series K A (continuum μ β) β)) := by
  have h := raw_limits K A μ hk hp hv mass support floor hg size j₀
  refine ⟨fun m => ?_,h.2⟩
  have nz : PhysicalBank.rawFactor J β m≠0 := by
    apply pow_ne_zero; apply prod_ne_zero_iff.mpr; intro j _
    have lt : GridBath.boltz β m j<1 := Real.exp_lt_one_iff.mpr (by have := GridBath.freq_pos m j; nlinarith)
    exact_mod_cast sub_ne_zero.mpr lt.ne'
  have byfree := (h.1 m).div (free_limit (J := J) hp m) (by exact one_ne_zero)
  rw [div_one] at byfree
  exact byfree.congr (fun k => mul_div_mul_left _ _ nz)

omit [∀ j, IsFiniteMeasure (μ j)] in
theorem finite_lower (hk : K.IsHermitian) (ha : ∀ j, (A j)ᴴ=A j) (β : ℝ) (m k : ℕ) :
    (∑ a, Real.exp (-β*hk.eigenvalues a))≤(relative K A μ β m (k+1)).re := by
  let E := PhysicalBank.energy (J := J) m (k+1)
  let F := fun j => PhysicalBank.insertion μ β m (k+1) j 0
  have hh := SpinPartition.joint_hermitian K E A F hk ha (PhysicalBank.bare_hermitian μ β m (k+1))
  have h := SpinPartition.lower K E A F hk hh (fun j b => PhysicalBank.centered μ β m (k+1) j 0 b) β
  have z : (heat (PhysicalBank.free J m (k+1)) (-(β:ℂ))).trace=(SpinPartition.bathZ E β:ℂ) := by
    rw [PhysicalBank.free,BoxOscillator.diagonal_heat,Matrix.trace_diagonal]
    unfold SpinPartition.bathZ; rw [Complex.ofReal_sum]
    apply sum_congr rfl; intro b _; rw [Complex.ofReal_exp]; push_cast; rfl
  unfold relative; rw [z,ProtocolMoments.divided_re]
  exact (le_div_iff₀ (SpinPartition.bathZ_pos E β)).2 h

/-- The physical relative Gibbs partition converges in the number-then-mesh
order. Its continuum value inherits both the Peierls lower bound and the
volume-extensive forward Gaussian estimate directly from the coupled matrices. -/
theorem continuum_bounds (hk : K.IsHermitian) (ha : ∀ j, (A j)ᴴ=A j) {β v δ g : ℝ}
    (hp : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v) (support : ∀ j, ∀ᵐ u ∂μ j, 0<u)
    (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (size : ∀ j, ‖A j‖≤g) (j₀ : J) :
    let z := series K A (continuum μ β) β
    (∑ a, Real.exp (-β*hk.eigenvalues a))≤z.re ∧
      ‖z‖≤(Fintype.card S*Real.exp (β*δ))*Real.exp ((Fintype.card J*v)*(β*g)^2/2) := by
  have h := physical_limits K A μ hk hp hv mass support floor hg size j₀
  have r := raw_limits K A μ hk hp hv mass support floor hg size j₀
  constructor
  · apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h.2)
    apply Eventually.of_forall; intro m
    have p := ((h.1 m).comp (tendsto_add_atTop_nat 1))
    exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp p)
      (Eventually.of_forall (fun k => finite_lower K A μ hk ha β m k))
  · apply le_of_tendsto r.2.norm
    exact Eventually.of_forall (fun m => le_of_tendsto (r.1 m).norm
      (Eventually.of_forall (fun k => partition_upper K hk A μ hp hv mass floor hg size j₀ m k)))

end
end MemoryProofs.GibbsExhaustion

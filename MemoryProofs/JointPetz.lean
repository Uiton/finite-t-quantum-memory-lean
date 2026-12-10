import MemoryProofs.JointGibbs
import MemoryProofs.CleanRegister

namespace MemoryProofs.JointPetz
open Matrix MeasureTheory Filter Finset MemoryProofs.Thermal MemoryProofs.ReverseWords
open MemoryProofs.GibbsQuadrature (continuum)
open scoped Matrix.L2OpNorm BigOperators Topology ComplexOrder
noncomputable section
variable {S I J L : Type*} [Fintype S] [DecidableEq S] [Fintype I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

structure Estimate (K η : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β C : ℝ) : Prop where
  finite : ∀ m k, CleanPetz.moment K η A μ β m (k+1)≤C
  joint : Tendsto (fun p : ℕ × ℕ => CleanPetz.moment K η A μ β p.1 (p.2+1)) atTop
    (𝓝 (CleanPetz.value K η A (continuum μ β) β))

theorem continuum_upper {K η : Mat S} {A : J → Mat S} {μ : J → Measure ℝ} {β C : ℝ}
    (h : Estimate K η A μ β C) : CleanPetz.value K η A (continuum μ β) β≤C :=
  le_of_tendsto h.joint (Eventually.of_forall (fun p => h.finite p.1 p.2))

private theorem along {X : Type*} [TopologicalSpace X] (f : ℕ × ℕ → X) (x : X) (h : Tendsto f atTop (𝓝 x))
    (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => f (m i,k i)) atTop (𝓝 x) := by
  have pair : Tendsto (fun i => (m i,k i)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact hm.prodMk hk
  exact h.comp pair

theorem cofinal {K η : Mat S} {A : J → Mat S} {μ : J → Measure ℝ} {β C : ℝ}
    (h : Estimate K η A μ β C) (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => CleanPetz.moment K η A μ β (m i) (k i+1)) atTop (𝓝 (CleanPetz.value K η A (continuum μ β) β)) := by
  exact along (fun p => CleanPetz.moment K η A μ β p.1 (p.2+1)) _ h.joint m k hm hk

variable [Nonempty S]

theorem microscopic {H V η : Mat S} {A : J → Mat S} (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β d a vr vf δ g : ℝ} (b : Bath μ β vr) (c : Control H V (η^2) A β d a)
    (hk : (H+V).IsHermitian) (ha : ∀ j, (A j)ᴴ=A j) (hv : 0≤vf) (mass : ∀ j, (μ j).real Set.univ≤vf)
    (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (field : ∀ j, ‖A j‖≤g) (j₀ : J) :
    Estimate (H+V) η A μ β (CleanPetz.envelope (Fintype.card S) (Fintype.card J) (η^2).trace.re β δ d g a vf vr) := by
  have f := JointGibbs.partition (H+V) hk A μ b.beta hv mass b.support floor hg field j₀
  have r := JointGibbs.clean_trace μ b c j₀
  constructor
  · intro m k; rw [CleanPetz.factorization (H+V) η A μ hk ha β m k]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul (f.1 m k) (r.1 m k) (norm_nonneg _) (by positivity)
  · exact (Complex.continuous_re.continuousAt.tendsto.comp (f.2.mul r.2)).congr
      (fun p => (CleanPetz.factorization (H+V) η A μ hk ha β p.1 p.2).symm)

variable {q ε g β vf vr : ℝ} (P : CleanHardware.Model S I J L q ε g) (μ : J → Measure ℝ)
variable [∀ j, IsFiniteMeasure (μ j)] (bath : Bath μ β vr) (hv : 0≤vf) (forward : ∀ j, (μ j).real Set.univ≤vf)
variable (hg : 0≤g) (j₀ : J)
include bath hv forward hg j₀

/-- Uniform finite-box estimate and genuine product-filter convergence at
fixed volume. The site and field incidences are those of the microscopic chip. -/
theorem hardware (η : Mat S) (hη : η.IsHermitian) (clean : η*CleanHardware.bare P=0) :
    Estimate (CleanHardware.spin P) η P.interaction μ β
      (Fintype.card S*(η^2).trace.re*Real.exp (CleanHardware.exponent (Fintype.card I) (Fintype.card J) β q ε g vf vr)) := by
  have pos : (CleanHardware.bare P).PosSemidef := ReverseLocality.sum_positive P.check P.positive univ
  have hd : (CleanHardware.disorder P).IsHermitian := by
    change (∑ i, P.drift i)ᴴ=∑ i, P.drift i
    rw [Matrix.conjTranspose_sum]; simp only [P.driftHerm]
  have hk := pos.isHermitian.add hd
  have size := DisorderedPartition.sum_norm P.drift P.driftSize
  have floor (i : S) : -(Fintype.card I*ε)≤hk.eigenvalues i :=
    (neg_le_neg size).trans (DisorderedPartition.spectral_floor (CleanHardware.bare P) (CleanHardware.disorder P) pos hk i)
  rw [← CleanHardware.envelope_eq]
  exact microscopic μ bath (CleanHardware.control P η hη clean β hg) hk P.fieldHerm hv forward floor hg P.fieldSize j₀

variable (dim : Fintype.card S=2^Fintype.card I) (channels : Fintype.card J=3*Fintype.card I)
include dim channels

theorem any_density (η : Mat S) (pos : η.PosSemidef) (one : η.trace.re=1) (clean : η*CleanHardware.bare P=0) :
    Estimate (CleanHardware.spin P) η P.interaction μ β
      (Real.exp (Fintype.card I*MomentEstimates.ellClean β ε (Real.exp (β*q)) g vf vr)) := by
  have h := hardware P μ bath hv forward hg j₀ η pos.isHermitian clean
  refine ⟨fun m k => ?_,h.joint⟩
  have b := (h.finite m k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (CodeWeights.purity η pos one) (Nat.cast_nonneg (Fintype.card S))) (Real.exp_pos _).le)
  rw [dim,channels,Nat.cast_pow,Nat.cast_ofNat,mul_one] at b
  have e := CleanRegister.qubit_factor (Fintype.card I) 0 β q ε g vf vr
  simp only [pow_zero,div_one,Nat.cast_zero,zero_mul,sub_zero] at e
  rwa [e] at b

theorem mixed_register (proj : Mat S) (hp : proj.IsHermitian) (idemp : proj^2=proj) (clean : proj*CleanHardware.bare P=0)
    (k : ℕ) (rank : proj.trace.re=(2:ℝ)^k) :
    let η := (((2:ℝ)^k:ℝ):ℂ)⁻¹ • proj
    Estimate (CleanHardware.spin P) η P.interaction μ β
      (Real.exp (Fintype.card I*MomentEstimates.ellClean β ε (Real.exp (β*q)) g vf vr-k*Real.log 2)) := by
  let D := (2:ℝ)^k
  let η := (D:ℂ)⁻¹ • proj
  have herm : η.IsHermitian := by
    change ((D:ℂ)⁻¹ • proj)ᴴ=_
    rw [Matrix.conjTranspose_smul,show projᴴ=proj from hp]; simp [Complex.star_def,η]
  have zero : η*CleanHardware.bare P=0 := by
    rw [show η=(D:ℂ)⁻¹ • proj by rfl,Matrix.smul_mul,clean,smul_zero]
  have h := hardware P μ bath hv forward hg j₀ η herm zero
  have p : (η^2).trace.re=D⁻¹ := CodeWeights.mixed proj idemp rank (by positivity)
  rw [p,←div_eq_mul_inv,dim,channels,Nat.cast_pow,Nat.cast_ofNat] at h
  dsimp only [D] at h
  rwa [CleanRegister.qubit_factor] at h

end
end MemoryProofs.JointPetz

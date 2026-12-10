import MemoryProofs.ReverseExhaustion
import MemoryProofs.DisorderedPartition

namespace MemoryProofs.CleanPetz
open Matrix Finset MeasureTheory Filter MemoryProofs.Thermal MemoryProofs.BranchExpansion MemoryProofs.ReverseWords
open MemoryProofs.GibbsQuadrature (mesh continuum)
open scoped Matrix.L2OpNorm Kronecker BigOperators Topology
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

def freeZ (J : Type*) [Fintype J] [DecidableEq J] (β : ℝ) (m k : ℕ) :=
  SpinPartition.bathZ (PhysicalBank.energy (J := J) m k) β

theorem free_trace (J : Type*) [Fintype J] [DecidableEq J] (β : ℝ) (m k : ℕ) :
    (bathHeat J β m k).trace=(freeZ J β m k:ℂ) := by
  rw [bathHeat,PhysicalBank.free,BoxOscillator.diagonal_heat,Matrix.trace_diagonal]
  unfold freeZ SpinPartition.bathZ; rw [Complex.ofReal_sum]
  apply sum_congr rfl; intro i _; rw [Complex.ofReal_exp]; push_cast; rfl

def prepared (η : Mat S) (β : ℝ) (m k : ℕ) :=
  ((freeZ J β m k:ℂ)⁻¹) • (η ⊗ₖ bathHeat J β m k)

theorem prepared_square (η : Mat S) (β : ℝ) (m k : ℕ) :
    (prepared (J := J) η β m k)^2=((freeZ J β m k:ℂ)⁻¹)^2 • weight (J := J) (η^2) β m k := by
  simp only [prepared,weight,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_kronecker_mul]

def moment (K η : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) :=
  let H := GibbsExhaustion.joint K A μ β m k
  Thermal.expect ((prepared (J := J) η β m k)^2) (Gibbs.equilibrium H β (heat H (-(β:ℂ))).trace.re)⁻¹

def value (K η : Mat S) (A : J → Mat S) (C : J → ℂ → ℂ → ℂ) (β : ℝ) :=
  (GibbsExhaustion.series K A C β*ReverseExhaustion.series K (η^2) A C β).re

private theorem real_partition {I : Type*} [Fintype I] [DecidableEq I] (H : Mat I) (h : H.IsHermitian) (β : ℝ) :
    ((heat H (-(β:ℂ))).trace.re:ℂ)=(heat H (-(β:ℂ))).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star _=_
  rw [← Matrix.trace_conjTranspose,heat,← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,show Hᴴ=H from h]
  simp [Complex.star_def]

/-- Both factors use the same finite bath and the same physical partition.
A positive number of occupation levels makes each free normalization nonzero. -/
theorem factorization [Nonempty S] (K η : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (hk : K.IsHermitian)
    (ha : ∀ j, (A j)ᴴ=A j) (β : ℝ) (m k : ℕ) :
    moment K η A μ β m (k+1)=(GibbsExhaustion.relative K A μ β m (k+1)*
      ReverseExhaustion.relative K (η^2) A μ β m (k+1)).re := by
  let H := GibbsExhaustion.joint K A μ β m (k+1)
  let Z := (heat H (-(β:ℂ))).trace.re
  let B := freeZ J β m (k+1)
  have hh : H.IsHermitian := SpinPartition.joint_hermitian K (PhysicalBank.energy m (k+1)) A _
    hk ha (PhysicalBank.bare_hermitian μ β m (k+1))
  have pos : 0<Z := by
    rw [show Z=∑ i, Real.exp (-β*hh.eigenvalues i) from DisorderedPartition.spin_trace H hh β]
    exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have eqZ : (Z:ℂ)=(heat H (-(β:ℂ))).trace := real_partition H hh β
  change Thermal.expect ((prepared (J := J) η β m (k+1))^2) (Gibbs.equilibrium H β Z)⁻¹=_
  rw [TraceEstimates.inverse_gibbs H β Z pos.ne',prepared_square,Thermal.expect,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.trace_smul,smul_eq_mul]
  apply congrArg Complex.re
  change ((B:ℂ)⁻¹^2*(Z:ℂ))*(weight (η^2) β m (k+1)*heat H (β:ℂ)).trace=
    ((heat H (-(β:ℂ))).trace/(bathHeat J β m (k+1)).trace)*
    ((weight (η^2) β m (k+1)*heat H (β:ℂ)).trace/(bathHeat J β m (k+1)).trace)
  rw [eqZ,free_trace]; dsimp only [B]; ring

omit [DecidableEq S] in
theorem prepared_trace (η : Mat S) (β : ℝ) (m k : ℕ) :
    (prepared (J := J) η β m (k+1)).trace=η.trace := by
  have b : (freeZ J β m (k+1):ℂ)≠0 := by exact_mod_cast (SpinPartition.bathZ_pos (PhysicalBank.energy (J := J) m (k+1)) β).ne'
  rw [prepared,Matrix.trace_smul,smul_eq_mul,Matrix.trace_kronecker,free_trace]; field_simp

omit [Fintype S] [DecidableEq S] in
theorem prepared_hermitian (η : Mat S) (hη : η.IsHermitian) (β : ℝ) (m k : ℕ) :
    (prepared (J := J) η β m k).IsHermitian := by
  have h : (bathHeat J β m k)ᴴ=bathHeat J β m k := by
    have free : (PhysicalBank.free J m k)ᴴ=PhysicalBank.free J m k := by
      ext i j; by_cases e : i=j <;> simp [PhysicalBank.free,Diagonal.realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply,e,Ne.symm,Complex.star_def]
    rw [bathHeat,heat,← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,free]; simp [Complex.star_def]
  change (prepared η β m k)ᴴ=prepared η β m k
  rw [prepared,Matrix.conjTranspose_smul,CarrierSwap.adj_tensor,h,show ηᴴ=η from hη]
  simp [Complex.star_def]

/-- The real Petz moment equals the full complex trace on a Hermitian
preparation. Trace cyclicity removes any imaginary part of the product. -/
theorem complex_trace (K η : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (hk : K.IsHermitian)
    (ha : ∀ j, (A j)ᴴ=A j) (hη : η.IsHermitian) (β : ℝ) (m k : ℕ) :
    let H := GibbsExhaustion.joint K A μ β m k
    (moment K η A μ β m k:ℂ)=
      (((prepared (J := J) η β m k)^2)*(Gibbs.equilibrium H β (heat H (-(β:ℂ))).trace.re)⁻¹).trace := by
  let H := GibbsExhaustion.joint K A μ β m k
  let Z := (heat H (-(β:ℂ))).trace.re
  let σ := Gibbs.equilibrium H β Z
  have hh : H.IsHermitian := SpinPartition.joint_hermitian K (PhysicalBank.energy m k) A _
    hk ha (PhysicalBank.bare_hermitian μ β m k)
  have sh : σ.IsHermitian := by
    change ((Z:ℂ)⁻¹ • NormedSpace.exp ℂ ((-β:ℂ) • H))ᴴ=_
    rw [Matrix.conjTranspose_smul,← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,hh.eq]
    simp [Complex.star_def,σ,Gibbs.equilibrium]
  have ph := (prepared_hermitian (J := J) η hη β m k).pow 2
  apply Complex.conj_eq_iff_re.mp
  change star (((prepared (J := J) η β m k)^2)*σ⁻¹).trace=_
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,sh.inv.eq,ph.eq,Matrix.trace_mul_comm]

/-- Normalization gives the lower endpoint 1 by the same Hilbert--Schmidt
comparison used in the physical hold estimates. -/
theorem finite_lower [Nonempty S] (K η : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (hk : K.IsHermitian)
    (ha : ∀ j, (A j)ᴴ=A j) (hη : η.IsHermitian) (unit : η.trace.re=1) (β : ℝ) (m k : ℕ) :
    1≤moment K η A μ β m (k+1) := by
  let H := GibbsExhaustion.joint K A μ β m (k+1)
  let Z := (heat H (-(β:ℂ))).trace.re
  let T := prepared (J := J) η β m (k+1)
  have hh : H.IsHermitian := SpinPartition.joint_hermitian K (PhysicalBank.energy m (k+1)) A _
    hk ha (PhysicalBank.bare_hermitian μ β m (k+1))
  have zpos : 0<Z := by
    rw [show Z=∑ i, Real.exp (-β*hh.eigenvalues i) from DisorderedPartition.spin_trace H hh β]
    exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have zn : (Z:ℂ)≠0 := by exact_mod_cast zpos.ne'
  obtain ⟨U,eq⟩ := Gibbs.gibbs_factor H hh β Z zpos
  have tu : (state U).trace=1 := by
    rw [eq,Gibbs.equilibrium,Matrix.trace_smul,smul_eq_mul]
    change (Z:ℂ)⁻¹*(heat H (-(β:ℂ))).trace=1
    rw [← real_partition H hh β]; exact inv_mul_cancel₀ zn
  have tk : T.trace.re=1 := (congrArg Complex.re (prepared_trace (J := J) η β m k)).trans unit
  have bound := Thermal.weighted_cs U T 1 Matrix.conjTranspose_one
  simp only [Thermal.expect,Matrix.mul_one,one_pow,tk,tu,Complex.one_re,mul_one] at bound
  change 1≤Thermal.expect (T^2) (Gibbs.equilibrium H β Z)⁻¹
  rw [←eq,Matrix.inv_eq_right_inv (state_inverse U),←petz_trace U T (prepared_hermitian (J := J) η hη β m (k+1))]
  exact bound

def correction (J : Type*) [Fintype J] [DecidableEq J] (β : ℝ) (m k : ℕ) :=
  ‖PhysicalBank.rawFactor J β m*(bathHeat J β m k).trace‖⁻¹

/-- Full free geometric partition at a finite set of frequencies. -/
def fullFreeZ (J : Type*) [Fintype J] (β : ℝ) (m : ℕ) :=
  ((∏ b, (1-GridBath.boltz β m b))^(Fintype.card J))⁻¹

theorem correction_ratio (J : Type*) [Fintype J] [DecidableEq J] {β : ℝ} (hp : 0<β) (m k : ℕ) :
    correction J β m (k+1)=fullFreeZ J β m/freeZ J β m (k+1) := by
  let f := (∏ b, (1-GridBath.boltz β m b))^(Fintype.card J)
  have eq : PhysicalBank.rawFactor J β m=(f:ℂ) := by simp only [f,PhysicalBank.rawFactor,Complex.ofReal_pow,Complex.ofReal_prod]
  have pos : 0<f := by
    apply pow_pos; apply prod_pos; intro i _
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := GridBath.freq_pos m i; nlinarith))
  have zb : 0<freeZ J β m (k+1) := SpinPartition.bathZ_pos _ _
  rw [correction,eq,free_trace,← Complex.ofReal_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg pos.le zb.le)]
  simp only [_root_.mul_inv_rev,fullFreeZ,div_eq_mul_inv,f,mul_comm]

theorem correction_limit (J : Type*) [Fintype J] [DecidableEq J] {β : ℝ} (b : 0<β) (m : ℕ) :
    Tendsto (correction J β m) atTop (𝓝 1) := by
  have h := (GibbsExhaustion.free_limit (J := J) b m).norm
  simp only [norm_one] at h
  simpa only [inv_one] using h.inv₀ one_ne_zero

variable [Nonempty S] {H V η : Mat S} {A : J → Mat S} (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
variable {β d a vr vf δ g : ℝ} (b : Bath μ β vr) (c : Control H V (η^2) A β d a)
variable (hk : (H+V).IsHermitian) (ha : ∀ j, (A j)ᴴ=A j) (hv : 0≤vf) (mass : ∀ j, (μ j).real Set.univ≤vf)
variable (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (fields : ∀ j, ‖A j‖≤g) (j₀ : J)

def envelope (dim n : ℕ) (purity β δ d g a vf vr : ℝ) :=
  (dim*Real.exp (β*δ)*Real.exp ((n*vf)*(β*g)^2/2))*(purity*Real.exp (d*β)*Real.exp ((n*vr)*(β*a)^2/2))

include b c hk ha hv mass floor hg fields j₀

theorem finite_upper (m k : ℕ) :
    moment (H+V) η A μ β m (k+1)≤
      envelope (Fintype.card S) (Fintype.card J) (η^2).trace.re β δ d g a vf vr*(correction J β m (k+1))^2 := by
  let K := H+V
  let r := k+1
  let F := (heat (GibbsExhaustion.joint K A μ β m r) (-(β:ℂ))).trace
  let R := (weight (η^2) β m r*heat (GibbsExhaustion.joint K A μ β m r) (β:ℂ)).trace
  let z := (bathHeat J β m r).trace
  let u := PhysicalBank.rawFactor J β m
  have un : u≠0 := ReverseExhaustion.normalization_ne J b.beta m
  have scale : (F/z)*(R/z)=(u*F)*(u*R)/(u*z)^2 := by
    calc (F/z)*(R/z) = ((u*F)/(u*z))*((u*R)/(u*z)) := by rw [mul_div_mul_left _ _ un,mul_div_mul_left _ _ un]
         _ = _ := by rw [div_mul_div_comm,pow_two]
  have f := ForwardGibbs.partition_upper K hk A μ b.beta hv mass floor hg fields j₀ m r
  have rev := ReverseGibbs.upper μ b c j₀ m r
  have fpos : 0≤Fintype.card S*Real.exp (β*δ)*Real.exp ((Fintype.card J*vf)*(β*g)^2/2) := by positivity
  have both := mul_le_mul f rev (norm_nonneg _) fpos
  rw [factorization K η A μ hk ha β m k]
  apply (Complex.re_le_norm _).trans
  change ‖F/z*(R/z)‖≤_
  rw [scale,norm_div,norm_pow,div_eq_mul_inv,← inv_pow,norm_mul (u*F) (u*R)]
  exact mul_le_mul_of_nonneg_right both (sq_nonneg _)

theorem physical_limits :
    (∀ m, Tendsto (fun k => moment (H+V) η A μ β m (k+1)) atTop (𝓝 (value (H+V) η A (mesh μ β m) β))) ∧
    Tendsto (fun m => value (H+V) η A (mesh μ β m) β) atTop (𝓝 (value (H+V) η A (continuum μ β) β)) := by
  have f := GibbsExhaustion.physical_limits (H+V) A μ hk b.beta hv mass b.support floor hg fields j₀
  have r := ReverseExhaustion.physical_limits μ b c j₀
  refine ⟨fun m => ?_,Complex.continuous_re.continuousAt.tendsto.comp (f.2.mul r.2)⟩
  exact ((Complex.continuous_re.continuousAt.tendsto.comp ((f.1 m).mul (r.1 m))).comp
    (tendsto_add_atTop_nat 1)).congr (fun k => (factorization (H+V) η A μ hk ha β m k).symm)

theorem continuum_upper :
    value (H+V) η A (continuum μ β) β≤
      envelope (Fintype.card S) (Fintype.card J) (η^2).trace.re β δ d g a vf vr := by
  have lim := physical_limits μ b c hk ha hv mass floor hg fields j₀
  apply le_of_tendsto lim.2; apply Eventually.of_forall; intro m
  let C := envelope (Fintype.card S) (Fintype.card J) (η^2).trace.re β δ d g a vf vr
  have unit := (correction_limit J b.beta m).comp (tendsto_add_atTop_nat 1)
  have bound : Tendsto (fun k => C*(correction J β m (k+1))^2) atTop (𝓝 C) := by
    simpa only [one_pow,mul_one] using (tendsto_const_nhds (x := C)).mul (unit.pow 2)
  exact le_of_tendsto_of_tendsto' (lim.1 m) bound (fun k => finite_upper μ b c hk ha hv mass floor hg fields j₀ m k)

theorem continuum_lower (hη : η.IsHermitian) (unit : η.trace.re=1) :
    1≤value (H+V) η A (continuum μ β) β := by
  have lim := physical_limits μ b c hk ha hv mass floor hg fields j₀
  exact ge_of_tendsto lim.2 (Eventually.of_forall (fun m => ge_of_tendsto (lim.1 m)
    (Eventually.of_forall (fun k => finite_lower (H+V) η A μ hk ha hη unit β m k))))

end
end MemoryProofs.CleanPetz

import MemoryProofs.CleanPetz
import MemoryProofs.ReverseLocality

namespace MemoryProofs.CleanHardware
open Finset Matrix Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.ReverseWords
open MemoryProofs.GibbsQuadrature (mesh continuum)
open scoped Matrix.L2OpNorm BigOperators Topology ComplexOrder
noncomputable section
variable {S I J L : Type*} [Fintype S] [DecidableEq S] [Fintype I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

/-- Incidences are allowed to overestimate the set of noncommuting checks. -/
structure Model (S I J L : Type*) [Fintype S] [DecidableEq S] [DecidableEq L] (q ε g : ℝ) where
  check : L → Mat S
  positive : ∀ l, (check l).PosSemidef
  unit : ∀ l, ‖check l‖≤1
  commute : ∀ l h, Commute (check l) (check h)
  drift : I → Mat S
  interaction : J → Mat S
  driftHerm : ∀ i, (drift i)ᴴ=drift i
  fieldHerm : ∀ j, (interaction j)ᴴ=interaction j
  driftSize : ∀ i, ‖drift i‖≤ε
  fieldSize : ∀ j, ‖interaction j‖≤g
  driftChecks : I → Finset L
  fieldChecks : J → Finset L
  driftWidth : ∀ i, ((driftChecks i).card:ℝ)≤q
  fieldWidth : ∀ j, ((fieldChecks j).card:ℝ)≤q
  driftOff : ∀ i l, l∉driftChecks i → Commute (check l) (drift i)
  fieldOff : ∀ j l, l∉fieldChecks j → Commute (check l) (interaction j)

variable {q ε g : ℝ} (P : Model S I J L q ε g)
def bare := ∑ l, P.check l
def disorder := ∑ i, P.drift i
def spin := bare P+disorder P

omit [Fintype J] [DecidableEq J] in
theorem control (η : Mat S) (hη : η.IsHermitian) (clean : η*bare P=0) (β : ℝ) (hg : 0≤g) :
    Control (bare P) (disorder P) (η^2) P.interaction β
      (Fintype.card I*(Real.exp (β*q)*ε)) (Real.exp (β*q)*g) := by
  have pos := (Real.exp_pos (β*q)).le
  refine ⟨CodeWeights.square_psd η hη,?_,mul_nonneg pos hg,?_,?_⟩
  · rw [pow_two,Matrix.mul_assoc,clean,Matrix.mul_zero]
  · intro t ht
    apply ReverseLocality.summed_drift; intro i
    exact (ReverseLocality.checks P.check P.positive P.unit P.commute _ _ (P.driftOff i)
      (P.driftWidth i) ht).trans (mul_le_mul_of_nonneg_left (P.driftSize i) pos)
  · intro j t ht
    exact (ReverseLocality.checks P.check P.positive P.unit P.commute _ _ (P.fieldOff j)
      (P.fieldWidth j) ht).trans (mul_le_mul_of_nonneg_left (P.fieldSize j) pos)

structure Estimate (K η : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β C : ℝ) : Prop where
  finite : ∀ m k, CleanPetz.moment K η A μ β m (k+1)≤C*(CleanPetz.correction J β m (k+1))^2
  occupations : ∀ m, Tendsto (fun k => CleanPetz.moment K η A μ β m (k+1)) atTop
    (𝓝 (CleanPetz.value K η A (mesh μ β m) β))
  frequencies : Tendsto (fun m => CleanPetz.value K η A (mesh μ β m) β) atTop
    (𝓝 (CleanPetz.value K η A (continuum μ β) β))
  upper : CleanPetz.value K η A (continuum μ β) β≤C

def exponent (M F : ℕ) (β q ε g vf vr : ℝ) :=
  β*M*ε*(1+Real.exp (β*q)) + F*(β*g)^2/2*(vf+Real.exp (β*q)^2*vr)

theorem envelope_eq (D M F : ℕ) (p β q ε g vf vr : ℝ) :
    CleanPetz.envelope D F p β (M*ε) (M*(Real.exp (β*q)*ε)) g (Real.exp (β*q)*g) vf vr=
      D*p*Real.exp (exponent M F β q ε g vf vr) := by
  unfold CleanPetz.envelope exponent
  set a := Real.exp (β*q)
  rw [show β*↑M*ε*(1+a)+↑F*(β*g)^2/2*(vf+a^2*vr)=
    β*(↑M*ε)+(↑F*vf)*(β*g)^2/2+(↑M*(a*ε))*β+(↑F*vr)*(β*(a*g))^2/2 by ring]
  simp only [Real.exp_add]; ring

variable [Nonempty S] (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] {β vf vr : ℝ}
variable (bath : Bath μ β vr) (hv : 0≤vf) (forward : ∀ j, (μ j).real Set.univ≤vf) (hg : 0≤g) (j₀ : J)
include bath hv forward hg j₀

/-- Clean Gaussian Petz estimate from microscopic data. Both noncommuting site
disorder and independent linear oscillator fields can occupy every site. -/
theorem certify (η : Mat S) (hη : η.IsHermitian) (clean : η*bare P=0) :
    Estimate (spin P) η P.interaction μ β
      (Fintype.card S*(η^2).trace.re*Real.exp (exponent (Fintype.card I) (Fintype.card J) β q ε g vf vr)) := by
  have pos : (bare P).PosSemidef := ReverseLocality.sum_positive P.check P.positive univ
  have hd : (disorder P).IsHermitian := by
    change (∑ i, P.drift i)ᴴ=∑ i, P.drift i
    rw [Matrix.conjTranspose_sum]; simp only [P.driftHerm]
  have hk := pos.isHermitian.add hd
  have size := DisorderedPartition.sum_norm P.drift P.driftSize
  have floor (i : S) : -(Fintype.card I*ε)≤hk.eigenvalues i :=
    (neg_le_neg size).trans (DisorderedPartition.spectral_floor (bare P) (disorder P) pos hk i)
  have cap := control P η hη clean β hg
  have args := CleanPetz.physical_limits μ bath cap hk P.fieldHerm hv forward floor hg P.fieldSize j₀
  rw [← envelope_eq]
  exact ⟨CleanPetz.finite_upper μ bath cap hk P.fieldHerm hv forward floor hg P.fieldSize j₀,
    args.1,args.2,CleanPetz.continuum_upper μ bath cap hk P.fieldHerm hv forward floor hg P.fieldSize j₀⟩

/-- For η=Π/D, the purity contributes exactly 1/D. The hypotheses on Π
identify a nonempty code subspace in the bare ground space. -/
theorem mixed_code (proj : Mat S) (hp : proj.IsHermitian) (idemp : proj^2=proj) (clean : proj*bare P=0)
    {D : ℝ} (tr : proj.trace.re=D) (pos : 0<D) :
    let η := (D:ℂ)⁻¹ • proj
    Estimate (spin P) η P.interaction μ β
      ((Fintype.card S/D)*Real.exp (exponent (Fintype.card I) (Fintype.card J) β q ε g vf vr)) := by
  let η := (D:ℂ)⁻¹ • proj
  have herm : η.IsHermitian := by
    change ((D:ℂ)⁻¹ • proj)ᴴ=_
    rw [Matrix.conjTranspose_smul,show projᴴ=proj from hp]; simp [Complex.star_def,η]
  have zero : η*bare P=0 := by rw [show η=(D:ℂ)⁻¹ • proj by rfl,Matrix.smul_mul,clean,smul_zero]
  have b := certify P μ bath hv forward hg j₀ η herm zero
  have p : (η^2).trace.re=D⁻¹ := CodeWeights.mixed proj idemp tr pos
  rw [p,← div_eq_mul_inv] at b; exact b

end
end MemoryProofs.CleanHardware

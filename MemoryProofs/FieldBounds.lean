import MemoryProofs.SpectralQuadrature
import Mathlib.Analysis.Calculus.Deriv.MeanValue
namespace MemoryProofs.FieldBounds
open MeasureTheory Filter MemoryProofs.SpectralQuadrature
open scoped Topology BigOperators
noncomputable section

private theorem scalar_ir {x : ℝ} (hx : 0≤x) :
    2*(1-Real.exp (-x)) ≤ x*(1+Real.exp (-x)) := by
  let f := fun x : ℝ => x*(1+Real.exp (-x))-2*(1-Real.exp (-x))
  have der (t : ℝ) : HasDerivAt f (1-(1+t)*Real.exp (-t)) t := by
    have e := ((hasDerivAt_id t).neg.exp)
    convert (((hasDerivAt_id t).mul (e.const_add 1)).sub ((e.const_sub 1).const_mul 2)) using 1; simp [id,f]; ring
  have mono : Monotone f := monotone_of_deriv_nonneg (fun t => (der t).differentiableAt) (fun t => by
    rw [(der t).deriv]; have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h; linarith)
  have m := mono hx; simpa [f] using m

theorem infrared_pointwise {β w : ℝ} (hp : 0<β) (hw : 0<w) :
    1/w≤β/2*(2*occupation β w+1) := by
  let r := Real.exp (-β*w)
  have hr : r<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h : 2*(1-r)≤β*w*(1+r) := by simpa [r,neg_mul] using scalar_ir (mul_nonneg hp.le hw.le)
  change 1/w≤β/2*(2*(r/(1-r))+1)
  have ratio : 2*(r/(1-r))+1=(1+r)/(1-r) := by field_simp [sub_ne_zero.mpr hr.ne']; ring
  rw [ratio]
  apply (div_le_iff₀ hw).mpr
  rw [show β/2*((1+r)/(1-r))*w=(β*w*(1+r)/2)/(1-r) by ring,le_div_iff₀ (sub_pos.mpr hr)]
  linarith

/-- Actual spectral integrals giving the infrared relative field bound. -/
theorem form_factor {β : ℝ} (hp : 0<β) (μ : Measure ℝ) (support : ∀ᵐ w ∂μ, 0<w)
    (thermalMass : Integrable (fun w => 2*occupation β w+1) μ) :
    Integrable (fun w : ℝ => 1/w) μ ∧
    (∫ w : ℝ, 1/w ∂μ)≤β/2*(∫ w, 2*occupation β w+1 ∂μ) ∧
    Integrable (fun _ : ℝ => (1:ℝ)) μ ∧
    (∫ _ : ℝ, (1:ℝ) ∂μ)≤∫ w, 2*occupation β w+1 ∂μ := by
  have low := support.mono (fun _ hw => infrared_pointwise hp hw)
  have one : ∀ᵐ w ∂μ, 1≤2*occupation β w+1 := support.mono fun w hw => by
    have h : Real.exp (-β*w)<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have pos : 0≤occupation β w := div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h.le)
    linarith
  have weight := thermalMass.const_mul (β/2)
  have integr : Integrable (fun w : ℝ => 1/w) μ := weight.mono' (measurable_const.div measurable_id).aestronglyMeasurable
    (support.and low |>.mono fun w h => by rw [Real.norm_of_nonneg (one_div_nonneg.mpr h.1.le)]; exact h.2)
  have i1 := thermalMass.mono' (aestronglyMeasurable_const (b := (1:ℝ))) (by simpa using one)
  exact ⟨integr,(integral_mono_ae integr weight low).trans_eq (integral_const_mul ..),i1,integral_mono_ae i1 thermalMass one⟩

/-- A positive lower bound on infinitely many orthonormal diagonal entries
excludes a finite Gibbs trace; this is the band argument after scalar Jensen. -/
theorem infinite_trace {d : ℕ → ℝ} {b : ℝ} (hb : 0<b) (lower : ∀ n, b≤d n) : ¬Summable d := by
  intro h
  have zero := h.tendsto_atTop_zero
  exact (not_le_of_gt hb) (ge_of_tendsto zero (Eventually.of_forall lower))

end
end MemoryProofs.FieldBounds

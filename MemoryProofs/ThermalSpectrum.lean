import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

namespace MemoryProofs.ThermalSpectrum
open Filter MeasureTheory Complex
open scoped Topology BigOperators
noncomputable section

/-- Covariance per unit thermal mass dν=(2nβ+1)dμ. This normalization has
a continuous extension to frequency zero. The measure used below lives on positive frequencies. -/
def kernel (β : ℝ) (z : ℂ) (w : ℝ) : ℂ :=
  (Complex.exp (-z*(w:ℂ)) + Complex.exp ((z-(β:ℂ))*(w:ℂ))) / ((1+Real.exp (-β*w):ℝ):ℂ)

private theorem den_ne (β w : ℝ) : (((1+Real.exp (-β*w)):ℝ):ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (by positivity : 0 < 1+Real.exp (-β*w)))

theorem kernel_continuous (β : ℝ) (z : ℂ) : Continuous (kernel β z) := by
  unfold kernel
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact den_ne β

private theorem norm_le_scalar (β : ℝ) (z : ℂ) (w : ℝ) :
    ‖kernel β z w‖ ≤ (Real.exp (-z.re*w)+Real.exp ((z.re-β)*w))/(1+Real.exp (-β*w)) := by
  unfold kernel
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [Complex.norm_exp,Complex.mul_re] using
    norm_add_le (Complex.exp (-z*(w:ℂ))) (Complex.exp ((z-(β:ℂ))*(w:ℂ)))

theorem forward_strip {β w : ℝ} {z : ℂ} (hw : 0≤w) (hu : 0≤z.re) (hβ : z.re≤β) :
    ‖kernel β z w‖ ≤ 1 := by
  apply (norm_le_scalar β z w).trans
  rw [div_le_one (by positivity)]
  let a := Real.exp (-z.re*w)
  let b := Real.exp ((z.re-β)*w)
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw)
  have hb : b ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw)
  have ab : a*b=Real.exp (-β*w) := by dsimp [a,b]; rw [← Real.exp_add]; congr 1; ring
  change a+b ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem reverse_strip {β D w : ℝ} {z : ℂ} (hw : 0≤w) (hlo : -D≤z.re) (hhi : z.re≤D) :
    ‖kernel β z w‖ ≤ Real.exp (D*w) := by
  apply (norm_le_scalar β z w).trans
  rw [div_le_iff₀ (by positivity)]
  have a : Real.exp (-z.re*w) ≤ Real.exp (D*w) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hw)
  have b : Real.exp ((z.re-β)*w) ≤ Real.exp (D*w)*Real.exp (-β*w) := by
    rw [← Real.exp_add, ← add_mul]
    apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hw)
  linarith

/-- On a mesh of width 1/(n+1), use the left endpoint. Only cells with a
strictly positive representative and frequency ≤ n contribute. -/
def sample (n : ℕ) (w : ℝ) : ℝ := (⌊w*(n+1:ℝ)⌋₊ : ℝ)/(n+1:ℝ)
def active (n : ℕ) : Set ℝ := {w | 0<sample n w ∧ w≤n}
def cellValue {E : Type*} [Zero E] (f : ℝ → E) (n : ℕ) (w : ℝ) : E :=
  if 0<sample n w ∧ w≤n then f (sample n w) else 0

theorem sample_measurable (n : ℕ) : Measurable (sample n) := by
  unfold sample
  exact ((measurable_of_countable (f := fun k : ℕ => (k:ℝ))).comp ((measurable_id.mul_const ((n:ℝ)+1)).nat_floor)).div_const _
theorem active_measurable (n : ℕ) : MeasurableSet (active n) :=
  (measurableSet_lt measurable_const (sample_measurable n)).inter measurableSet_Iic

theorem sample_bounds (n : ℕ) {w : ℝ} (hw : 0≤w) :
    0 ≤ sample n w ∧ sample n w ≤ w ∧ w < sample n w + (n+1:ℝ)⁻¹ := by
  have hn : (0:ℝ)<n+1 := by positivity
  have lo := Nat.floor_le (mul_nonneg hw hn.le)
  have hi := Nat.lt_floor_add_one (w*(n+1:ℝ))
  unfold sample
  refine ⟨by positivity,(div_le_iff₀ hn).mpr lo,?_⟩
  rw [← one_div,← add_div,lt_div_iff₀ hn]; exact hi

theorem sample_tendsto {w : ℝ} (hw : 0≤w) : Tendsto (fun n => sample n w) atTop (𝓝 w) := by
  have hinv : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun _ : ℕ => w)
    (g := fun n : ℕ => w-((n:ℝ)+1)⁻¹)
    (by simpa using (tendsto_const_nhds (x := w)).sub hinv) tendsto_const_nhds
  · intro n; linarith [(sample_bounds n hw).2.2]
  · intro n; exact (sample_bounds n hw).2.1

theorem cell_tendsto {E : Type*} [TopologicalSpace E] [Zero E] {f : ℝ → E}
    (hf : Continuous f) {w : ℝ} (hw : 0<w) :
    Tendsto (fun n => cellValue f n w) atTop (𝓝 (f w)) := by
  have lim := sample_tendsto hw.le
  have pos := lim.eventually (lt_mem_nhds hw)
  have big : ∀ᶠ n : ℕ in atTop, w≤(n:ℝ) := tendsto_atTop.1 tendsto_natCast_atTop_atTop w
  apply (hf.continuousAt.tendsto.comp lim).congr'
  filter_upwards [pos,big] with n h₁ h₂ using (if_pos (And.intro h₁ h₂)).symm

theorem cell_measurable {f : ℝ → ℂ} (hf : Continuous f) (n : ℕ) :
    Measurable (cellValue f n) :=
  (hf.measurable.comp (sample_measurable n)).ite (active_measurable n) measurable_const

def covariance (ν : Measure ℝ) (β : ℝ) (z : ℂ) := ∫ w, kernel β z w ∂ν
def quadrature (ν : Measure ℝ) (β : ℝ) (z : ℂ) (n : ℕ) := ∫ w, cellValue (kernel β z) n w ∂ν

theorem quadrature_reverse (ν : Measure ℝ) (β D : ℝ) (z : ℂ) (hd : 0≤D)
    (hlo : -D≤z.re) (hhi : z.re≤D) (pos : ∀ᵐ w ∂ν, 0<w)
    (moment : Integrable (fun w => Real.exp (D*w)) ν) :
    Tendsto (quadrature ν β z) atTop (𝓝 (covariance ν β z)) := by
  apply tendsto_integral_of_dominated_convergence (fun w => Real.exp (D*w))
    (fun n => (cell_measurable (kernel_continuous β z) n).aestronglyMeasurable) moment
  · intro n
    filter_upwards [pos] with w hw
    unfold cellValue
    split_ifs
    · exact (reverse_strip (sample_bounds n hw.le).1 hlo hhi).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sample_bounds n hw.le).2.1 hd))
    · simp [le_of_lt (Real.exp_pos _)]
  · filter_upwards [pos] with w hw using cell_tendsto (kernel_continuous β z) hw

theorem quadrature_forward (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) (z : ℂ)
    (lo : 0≤z.re) (hi : z.re≤β) (pos : ∀ᵐ w ∂ν, 0<w) :
    Tendsto (quadrature ν β z) atTop (𝓝 (covariance ν β z)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (cell_measurable (kernel_continuous β z) n).aestronglyMeasurable) (integrable_const 1)
  · intro n
    filter_upwards [pos] with w hw
    unfold cellValue
    split_ifs
    · exact forward_strip (sample_bounds n hw.le).1 lo hi
    · simp
  · filter_upwards [pos] with w hw using cell_tendsto (kernel_continuous β z) hw

end
end MemoryProofs.ThermalSpectrum

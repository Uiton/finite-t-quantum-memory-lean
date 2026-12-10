import MemoryProofs.ThermalHistories
import Mathlib.MeasureTheory.Function.L2Space

namespace MemoryProofs.DoubledSpectrum
open MeasureTheory Filter Complex MemoryProofs.RealProgram MemoryProofs.ThermalHistories
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

def occupation (β w : ℝ) := Real.exp (-β*w)
def density (β : ℝ) (lower : Bool) (w : ℝ) : ℝ :=
  (if lower then occupation β w else 1)/(1+occupation β w)
def wave (β : ℝ) (lower : Bool) (t w : ℝ) : ℂ :=
  (Real.sqrt (density β lower w):ℂ)*Complex.exp (phase ((if lower then -t else t)*w))

theorem detailed_balance (β w : ℝ) : density β true w=Real.exp (-β*w)*density β false w := by
  simp [density,occupation,div_eq_mul_inv]

theorem kms_reflection (β : ℝ) (z : ℂ) (w : ℝ) :
    ThermalSpectrum.kernel β ((β:ℂ)-z) w=ThermalSpectrum.kernel β z w := by
  unfold ThermalSpectrum.kernel
  rw [show (-((β:ℂ)-z))*(w:ℂ)=(z-(β:ℂ))*(w:ℂ) by ring,
    show ((β:ℂ)-z-(β:ℂ))*(w:ℂ)= -z*(w:ℂ) by ring,add_comm (Complex.exp ((z-(β:ℂ))*(w:ℂ)))]

theorem density_range (β : ℝ) (lower : Bool) (w : ℝ) : density β lower w∈Set.Icc (0:ℝ) 1 := by
  have q : 0<occupation β w := Real.exp_pos _
  cases lower <;> constructor <;> simp only [density,Bool.false_eq_true,if_false,if_true] <;>
    first | positivity | exact (div_le_one (by linarith)).mpr (by linarith)

theorem wave_cont (β : ℝ) (lower : Bool) : Continuous (fun p : ℝ×ℝ => wave β lower p.1 p.2) := by
  have e : Continuous (occupation β) := by unfold occupation; fun_prop
  have pos (w : ℝ) : 1+occupation β w≠0 := ne_of_gt (by dsimp [occupation]; positivity)
  have w0 : Continuous (density β lower) := by cases lower <;> apply Continuous.div _ (continuous_const.add e) pos <;> first | exact e | exact continuous_const
  cases lower <;> unfold wave phase <;> simp only [if_true,if_false,Bool.false_eq_true] <;> fun_prop (disch := assumption)

theorem wave_norm (β : ℝ) (lower : Bool) (t w : ℝ) : ‖wave β lower t w‖≤1 := by
  rw [wave,norm_mul,Complex.norm_exp,phase_re,Real.exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt (density_range β lower w).2).trans_eq Real.sqrt_one

theorem wave_mem (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) (g : Bool) (t : ℝ) :
    MemLp (wave β g t) 2 ν := MemLp.of_bound
      ((wave_cont β g).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable 1
      (Eventually.of_forall (wave_norm β g t))

def mode (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) (g : Bool) (t : ℝ) : Lp ℂ 2 ν :=
  (wave_mem ν β g t).toLp (wave β g t)

theorem scalar (β s t w : ℝ) :
    inner (𝕜 := ℂ) (wave β false s w) (wave β false t w)+inner (𝕜 := ℂ) (wave β true s w) (wave β true t w)
      =ThermalSpectrum.kernel β (phase s-phase t) w := by
  have sm (g : Bool) : (Real.sqrt (density β g w):ℂ)*(Real.sqrt (density β g w):ℂ)=((density β g w:ℝ):ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (density_range β g w).1
  have e (g : Bool) : inner (𝕜 := ℂ) (wave β g s w) (wave β g t w)=
      ((density β g w:ℝ):ℂ)*Complex.exp (phase ((if g then -t else t)*w)-phase ((if g then -s else s)*w)) := by
    have c (x : ℝ) : conj (phase x)= -phase x := star_phase x
    rw [RCLike.inner_apply',wave,wave,map_mul,Complex.conj_ofReal,← Complex.exp_conj,c,sub_eq_add_neg,Complex.exp_add,← sm g]; ring
  rw [e,e]; simp only [Bool.false_eq_true,if_false,if_true]
  have p : phase (t*w)-phase (s*w)= -(phase s-phase t)*(w:ℂ) := by simp [phase]; ring
  have q : phase (-t*w)-phase (-s*w)=(phase s-phase t)*(w:ℂ) := by simp [phase]; ring
  rw [p,q,ThermalSpectrum.kernel,show (phase s-phase t-(β:ℂ))*(w:ℂ)=(phase s-phase t)*(w:ℂ)+((-β*w:ℝ):ℂ) by push_cast; ring,
    Complex.exp_add,← Complex.ofReal_exp]
  simp only [density,occupation,Bool.false_eq_true,if_false,if_true,Complex.ofReal_div,Complex.ofReal_one]
  ring

/-- The two actual square-integrable frequency waves give the thermal contraction.
The measure is the thermal mass; its two summands have weights 1/(1+r) and r/(1+r). -/
theorem covariance (ν : Measure ℝ) [IsFiniteMeasure ν] (β s t : ℝ) :
    inner (𝕜 := ℂ) (mode ν β false s) (mode ν β false t)+inner (𝕜 := ℂ) (mode ν β true s) (mode ν β true t)=
      ThermalSpectrum.covariance ν β (phase s-phase t) := by
  rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner (𝕜 := ℂ) _ _) (L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_congr_ae
  filter_upwards [(wave_mem ν β false s).coeFn_toLp,(wave_mem ν β false t).coeFn_toLp,
    (wave_mem ν β true s).coeFn_toLp,(wave_mem ν β true t).coeFn_toLp] with w hs ht hs' ht'
  change inner (𝕜 := ℂ) (mode ν β false s w) (mode ν β false t w)+inner (𝕜 := ℂ) (mode ν β true s w) (mode ν β true t w)=_
  change _=_ at hs ht hs' ht'
  exact (congrArg₂ (·+·) (congrArg₂ (inner (𝕜 := ℂ)) hs ht) (congrArg₂ (inner (𝕜 := ℂ)) hs' ht')).trans (scalar β s t w)

theorem continuous_time (ν : Measure ℝ) [IsFiniteMeasure ν] {β : ℝ} (hb : 0≤β) (pos : ∀ᵐ w ∂ν, 0<w) :
    Continuous fun t : ℝ => ThermalSpectrum.covariance ν β (phase t) := by
  rw [continuous_iff_continuousAt]; intro t
  apply tendsto_iff_seq_tendsto.mpr; intro u hu
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun i => (ThermalSpectrum.kernel_continuous β (phase (u i))).aestronglyMeasurable) (integrable_const 1)
  · intro i; filter_upwards [pos] with w hw
    exact ThermalSpectrum.forward_strip hw.le (by rw [phase_re]) (by rwa [phase_re])
  · apply Eventually.of_forall; intro w
    have c : Continuous (fun x : ℝ => ThermalSpectrum.kernel β (phase x) w) := by
      unfold ThermalSpectrum.kernel phase; fun_prop (disch := positivity)
    exact c.continuousAt.tendsto.comp hu

end
end MemoryProofs.DoubledSpectrum

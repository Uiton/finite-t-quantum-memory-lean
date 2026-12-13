import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Data.Complex.Trigonometric

namespace MemoryProofs.PacketSmoothPhase
open MeasureTheory Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Centering the detuning phase arc gives the first-order lower bound
for any nonnegative continuous pulse envelope. -/
theorem centered_arc (g : ℝ → ℝ) (ω t : ℝ) (cont : Continuous g)
    (gpos : ∀ s ∈ Icc 0 t, 0≤g s) (hw : 0≤ω) (ht : 0≤t) (arc : ω*t≤Real.pi) :
    (∫ s in (0:ℝ)..t, g s)*Real.cos (ω*t) ≤
      ‖∫ s in (0:ℝ)..t, (g s:ℂ)*Complex.exp ((ω*(2*s-t):ℝ)*Complex.I)‖ := by
  let f (s : ℝ) := (g s:ℂ)*Complex.exp ((ω*(2*s-t):ℝ)*Complex.I)
  have fc : Continuous f := by unfold f; fun_prop
  have re (s : ℝ) : (f s).re=g s*Real.cos (ω*(2*s-t)) := by
    change ((g s:ℂ)*Complex.exp ((ω*(2*s-t):ℝ)*Complex.I)).re=_
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]
  have intRe : (∫ s in (0:ℝ)..t, f s).re =
      ∫ s in (0:ℝ)..t, g s*Real.cos (ω*(2*s-t)) := by
    rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    have h := integral_re ((fc.intervalIntegrable (μ := volume) (0:ℝ) t).1)
    change (∫ s in Ioc 0 t, (f s).re)=(∫ s in Ioc 0 t, f s).re at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall re)
  have bound (s : ℝ) (hs : s ∈ Icc 0 t) : Real.cos (ω*t) ≤ Real.cos (ω*(2*s-t)) := by
    rw [← Real.cos_abs (ω*(2*s-t))]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) arc
    rw [abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩) hw
  calc
    _ = ∫ s in (0:ℝ)..t, g s*Real.cos (ω*t) := (intervalIntegral.integral_mul_const ..).symm
    _ ≤ ∫ s in (0:ℝ)..t, g s*Real.cos (ω*(2*s-t)) := by
      have hm : Continuous (fun s => g s*Real.cos (ω*(2*s-t))) := by fun_prop
      exact intervalIntegral.integral_mono_on ht ((cont.mul continuous_const).intervalIntegrable ..)
        (hm.intervalIntegrable ..) (fun s hs => mul_le_mul_of_nonneg_left (bound s hs) (gpos s hs))
    _ = (∫ s in (0:ℝ)..t, f s).re := intRe.symm
    _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

/-- If the exact parity-changing amplitude differs from the first Dyson
term by the stated odd-order remainder, the physical transition
probability obeys the lower bound used for the smooth counterexample. -/
theorem smooth_transition_floor (first actual : ℂ) (A phase remainder : ℝ)
    (firstOrder : A*Real.cos phase≤‖first‖) (rest : ‖first-actual‖≤remainder)
    (margin : 0≤A*Real.cos phase-remainder) :
    (A*Real.cos phase-remainder)^2≤‖actual‖^2 := by
  have h := (norm_sub_norm_le first actual).trans rest
  exact pow_le_pow_left₀ margin (by linarith) 2

end
end MemoryProofs.PacketSmoothPhase

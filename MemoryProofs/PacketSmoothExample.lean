import MemoryProofs.PacketSmoothRemainder
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace MemoryProofs.PacketSmoothExample

open Matrix MeasureTheory MemoryProofs.Thermal MemoryProofs.Dyson
open scoped Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The nonresonant example uses the explicitly switched sine-squared
envelope on one physical contact interval. -/
def envelope (g T u : ℝ) : ℝ := g*(Real.sin (Real.pi*u/T))^2

theorem area (g T : ℝ) (hT : 0<T) :
    (∫ u in (0:ℝ)..T, envelope g T u)=g*T/2 := by
  have hc : Real.pi/T≠0 := div_ne_zero Real.pi_ne_zero hT.ne'
  unfold envelope
  rw [intervalIntegral.integral_const_mul]
  have scaling (u : ℝ) : Real.pi*u/T=(Real.pi/T)*u := by ring
  simp_rw [scaling]
  rw [intervalIntegral.integral_comp_mul_left (f := fun u => (Real.sin u)^2) hc,
    mul_zero,div_mul_cancel₀ _ hT.ne',integral_sin_sq]
  simp only [Real.sin_zero,Real.sin_pi,zero_mul,sub_zero,zero_sub,neg_zero,zero_add,smul_eq_mul]
  field_simp

/-- The stated smooth envelope has a positive exact pair-creation
probability on the detuning range in S15. The unitary column solves
the actual Volterra equation in the centered phase frame. -/
theorem sine_squared_pair_creation (A F : ℝ → Mat Bool) (ha : Continuous A) (hf : Continuous F)
    (equation : ∀ u, F u=1+iter A F 1 u) (anti : ∀ t i, A t i i=0)
    (g T ω : ℝ) (gpos : 0<g) (Tpos : 0<T) (hw : 0≤ω)
    (angular : ω*T≤Real.pi/4) (weak : g*T/2≤1)
    (ma : ∀ u ∈ Set.Icc 0 T, ‖A u‖≤envelope g T u)
    (mf : ∀ u ∈ Set.Icc 0 T, ‖F u‖≤1)
    (phase : ℂ) (phaseNorm : ‖phase‖=1)
    (entry : ∀ s, A s false true=
      phase*((envelope g T s:ℂ)*Complex.exp ((ω*(2*s-T):ℝ)*Complex.I))) :
    let B := g*T/2
    0<(B*Real.cos (ω*T)-B^3/6)^2 ∧
      (B*Real.cos (ω*T)-B^3/6)^2≤‖F T false true‖^2 := by
  intro B
  let f := envelope g T
  let A₀ := fun t => ∫ u in (0:ℝ)..t, f u
  have cf : Continuous f := by unfold f envelope; fun_prop
  have der (t : ℝ) : HasDerivAt A₀ (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
      cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have ar : A₀ T=B := area g T Tpos
  have start : A₀ 0=0 := by simp [A₀]
  have pos : 0<A₀ T := by rw [ar]; dsimp [B]; positivity
  have small : A₀ T≤1 := ar.symm ▸ weak
  have out := PacketSmoothRemainder.smooth_pair_creation A F ha hf equation anti A₀ f start der cf
    ω T Tpos.le hw angular ma mf phase phaseNorm entry pos small
  rwa [ar] at out

end
end MemoryProofs.PacketSmoothExample

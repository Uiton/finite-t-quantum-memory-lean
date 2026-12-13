import MemoryProofs.OrderedVolume
import MemoryProofs.PacketSmoothPhase

namespace MemoryProofs.PacketSmoothRemainder
open MeasureTheory Matrix
open MemoryProofs.Dyson MemoryProofs.Thermal
open scoped Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

section Weighted
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- Time ordering controls the n-th generator insertion by the integrated
envelope rather than by its maximum. -/
theorem ordered_envelope {A F : ℝ → E} (ha : Continuous A) (hf : Continuous F)
    (a w : ℝ → ℝ) (h₀ : a 0=0) (der : ∀ u, HasDerivAt a (w u) u)
    (cw : Continuous w) {t : ℝ}
    (ma : ∀ u ∈ Set.Icc 0 t, ‖A u‖≤w u) (mf : ∀ u ∈ Set.Icc 0 t, ‖F u‖≤1)
    :
    ∀ n u, 0≤u → u≤t → ‖iter A F n u‖≤(a u)^n/(n.factorial:ℝ) := by
  intro n
  induction n with
  | zero =>
    intro u hu hU
    simpa [iter] using mf u ⟨hu,hU⟩
  | succ n ih =>
    intro u hu hU
    have ca : Continuous a := continuous_iff_continuousAt.mpr (fun s => (der s).continuousAt)
    have coeff : Continuous (fun s => w s*(a s)^n/(n.factorial:ℝ)) :=
      (cw.mul (ca.pow n)).div_const _
    rw [iter]
    apply (intervalIntegral.norm_integral_le_integral_norm hu).trans
    calc
      _ ≤ ∫ s in (0:ℝ)..u, w s*(a s)^n/(n.factorial:ℝ) := by
        apply intervalIntegral.integral_mono_on hu ((ha.mul (continuous_iter ha hf n)).norm.intervalIntegrable ..)
          (coeff.intervalIntegrable ..)
        intro s hs
        have hit : s ∈ Set.Icc 0 t := ⟨hs.1,hs.2.trans hU⟩
        have w₀ : 0≤w s := (norm_nonneg _).trans (ma s hit)
        have le := mul_le_mul (ma s hit) (ih s hs.1 (hs.2.trans hU)) (norm_nonneg _) w₀
        exact (norm_mul_le ..).trans (le.trans_eq (by ring))
      _ = _ := by
        let p (s : ℝ) := (a s)^(n+1)/((n+1).factorial:ℝ)
        have derivative (s : ℝ) : HasDerivAt p (w s*(a s)^n/(n.factorial:ℝ)) s := by
          unfold p
          convert ((der s).pow (n+1)).div_const (((n+1).factorial:ℕ):ℝ) using 1
          rw [Nat.factorial_succ,Nat.cast_mul]
          have nonzero : (((n+1:ℕ):ℝ))≠0 := by positivity
          have fact : (n.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero n)
          field_simp [nonzero,fact]
          ring
        have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => derivative s)
          (coeff.intervalIntegrable (μ := volume) (0:ℝ) u)
        simpa only [p,h₀,zero_pow (Nat.succ_ne_zero n),zero_div,sub_zero] using q
end Weighted

local instance : NormedAlgebra ℝ (Mat Bool) := NormedAlgebra.restrictScalars ℝ ℂ (Mat Bool)

private theorem entry_integral (f : ℝ → Mat Bool) (cont : Continuous f) (a b : ℝ) (i j : Bool) :
    (∫ s in a..b, f s) i j=∫ s in a..b, f s i j := by
  let E₀ : Mat Bool →ₗ[ℝ] ℂ := ⟨⟨fun A => A i j,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let E := E₀.toContinuousLinearMap
  exact (E.intervalIntegral_comp_comm (cont.intervalIntegrable a b)).symm

private theorem parity_first_second (A : ℝ → Mat Bool) (ha : Continuous A)
    (anti : ∀ t i, A t i i=0) (t : ℝ) :
    (iter A (fun _ => 1) 2 t) false true=0 := by
  rw [iter,entry_integral _ (ha.mul (continuous_iter ha continuous_const 1))]
  calc
    _ = ∫ s in (0:ℝ)..t, (0:ℂ) := by
      apply intervalIntegral.integral_congr
      intro s _
      change (A s * iter A (fun _ => 1) 1 s) false true=0
      rw [Matrix.mul_apply,Fintype.univ_bool,Finset.sum_insert (by simp),Finset.sum_singleton,
        anti s false,zero_mul,add_zero]
      suffices zz : (iter A (fun _ => 1) 1 s) true true=0 by rw [zz,mul_zero]
      rw [iter,entry_integral _ (ha.mul (continuous_iter ha continuous_const 0))]
      simp [anti,iter]
    _ = 0 := by simp

/-- For the two-level even block, the second Dyson term is diagonal.
Unitarity bounds every unexpanded factor, giving the cubic remainder
in the exact off-diagonal amplitude. -/
theorem first_order_remainder (A F : ℝ → Mat Bool) (ha : Continuous A) (hf : Continuous F)
    (equation : ∀ u, F u=1+iter A F 1 u) (anti : ∀ t i, A t i i=0)
    (a w : ℝ → ℝ) (h₀ : a 0=0) (der : ∀ u, HasDerivAt a (w u) u)
    (cw : Continuous w) {t : ℝ} (ht : 0≤t)
    (ma : ∀ u ∈ Set.Icc 0 t, ‖A u‖≤w u) (mf : ∀ u ∈ Set.Icc 0 t, ‖F u‖≤1) :
    ‖F t false true-(∫ s in (0:ℝ)..t, A s false true)‖≤(a t)^3/6 := by
  have bound := ordered_envelope ha hf a w h₀ der cw ma mf 3 t ht le_rfl
  have exp := congrFun (congrFun (truncated ha hf equation t 3) false) true
  have single : (iter A (fun _ => 1) 1 t) false true=∫ s in (0:ℝ)..t, A s false true := by
    rw [iter,entry_integral _ (ha.mul (continuous_iter ha continuous_const 0))]
    simp only [iter,Matrix.mul_one]
  have initial : (iter A (fun _ => 1) 0 t) false true=0 :=
    Matrix.one_apply_ne (by decide : false≠true)
  have v : F t false true=(∫ s in (0:ℝ)..t, A s false true)+(iter A F 3 t) false true := by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Matrix.sum_apply,
      Matrix.add_apply,initial,
      single,parity_first_second A ha anti t,add_zero] using exp
  rw [v,add_comm,add_sub_cancel_right]
  exact (MemoryProofs.OrderedVolume.entry_le_norm _ _ _).trans (by simpa using bound)

/-- The exact parity-changing amplitude has positive squared modulus
for a sufficiently small nonzero envelope integral. The first-order
detuning bound and the cubic Dyson remainder use the same phase frame. -/
theorem smooth_pair_creation (A F : ℝ → Mat Bool) (ha : Continuous A) (hf : Continuous F)
    (equation : ∀ u, F u=1+iter A F 1 u) (anti : ∀ t i, A t i i=0)
    (a g : ℝ → ℝ) (h₀ : a 0=0) (der : ∀ u, HasDerivAt a (g u) u)
    (cw : Continuous g) (ω t : ℝ) (ht : 0≤t) (hw : 0≤ω) (angular : ω*t≤Real.pi/4)
    (ma : ∀ u ∈ Set.Icc 0 t, ‖A u‖≤g u) (mf : ∀ u ∈ Set.Icc 0 t, ‖F u‖≤1)
    (phase : ℂ) (phaseNorm : ‖phase‖=1)
    (entry : ∀ s, A s false true=phase*((g s:ℂ)*Complex.exp ((ω*(2*s-t):ℝ)*Complex.I)))
    (positive : 0<a t) (small : a t≤1) :
    0<(a t*Real.cos (ω*t)-(a t)^3/6)^2 ∧
      (a t*Real.cos (ω*t)-(a t)^3/6)^2≤‖F t false true‖^2 := by
  have arc : ω*t≤Real.pi := angular.trans (by linarith [Real.pi_pos])
  have intA : (∫ s in (0:ℝ)..t, g s)=a t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s)
      (cw.intervalIntegrable (μ := volume) (0:ℝ) t)
    rwa [h₀,sub_zero] at h
  have firstBound : a t*Real.cos (ω*t)≤‖∫ s in (0:ℝ)..t, A s false true‖ := by
    have h := MemoryProofs.PacketSmoothPhase.centered_arc g ω t cw
      (fun s hs => (norm_nonneg _).trans (ma s hs)) hw ht arc
    rw [intA] at h
    simp_rw [entry]
    rw [intervalIntegral.integral_const_mul,norm_mul,phaseNorm,one_mul]
    exact h
  have rem := first_order_remainder A F ha hf equation anti a g h₀ der cw ht ma mf
  have cosine : (1/2:ℝ)≤Real.cos (ω*t) := by
    have c := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hw ht) (by linarith [Real.pi_pos]) angular
    rw [Real.cos_pi_div_four] at c
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  have cubic : (a t)^3≤a t := by
    calc
      (a t)^3=(a t)*(a t)^2 := by ring
      _≤(a t)*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ positive.le small) positive.le
      _=a t := mul_one _
  have m : 0<a t*Real.cos (ω*t)-(a t)^3/6 := by
    nlinarith [mul_le_mul_of_nonneg_left cosine positive.le]
  exact ⟨pow_pos m _,MemoryProofs.PacketSmoothPhase.smooth_transition_floor _ _ _ _ _
    firstBound ((norm_sub_rev _ _).le.trans rem) m.le⟩
end
end MemoryProofs.PacketSmoothRemainder

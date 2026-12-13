import MemoryProofs.SmoothBoundary

namespace MemoryProofs.BoundaryExposure
open Set MeasureTheory
open scoped Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

/-- A reciprocal weight distributes the cost between coupling and
occupation without changing the instantaneous flux. -/
theorem weighted_square {a b : ℝ} (hab : a≤b) (c o w : ℝ → ℝ)
    (cc : ContinuousOn c (Icc a b)) (co : ContinuousOn o (Icc a b))
    (cw : ContinuousOn w (Icc a b)) (hw : ∀ t∈Icc a b,w t≠0) :
    (∫ t in a..b,c t*o t)^2≤
      (∫ t in a..b,(c t*w t)^2)*(∫ t in a..b,(o t/w t)^2) := by
  have h := SmoothBoundary.integral_cauchy hab (fun t => c t*w t) (fun t => o t/w t)
    (cc.mul cw) (co.div cw hw)
  have e : (∫ t in a..b,(c t*w t)*(o t/w t))=(∫ t in a..b,c t*o t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t∈Icc a b := by rwa [uIcc_of_le hab] at ht
    field_simp [hw t ht']
    ring
  rw [e] at h
  exact h

theorem square_integral_le_set {a b : ℝ} (hab : a≤b) (f : ℝ → ℝ) (D : Set ℝ)
    (contains : Ioc a b ⊆ D) (integrable : IntegrableOn (fun t => (f t)^2) D) :
    (∫ t in a..b,(f t)^2)≤∫ t in D,(f t)^2 := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set integrable (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    contains.eventuallyLE

/-- A certificate may account for the whole window or a ray. Each
prefix reads both resources from the same measurable region. -/
theorem weighted_set_budget {a b : ℝ} (hab : a≤b)
    (c o w : ℝ → ℝ) (C O : ℝ) (D : Set ℝ)
    (contains : Ioc a b ⊆ D)
    (cc : ContinuousOn c (Icc a b)) (co : ContinuousOn o (Icc a b))
    (cw : ContinuousOn w (Icc a b)) (hw : ∀ t∈Icc a b,w t≠0)
    (ic : IntegrableOn (fun t => (c t*w t)^2) D)
    (io : IntegrableOn (fun t => (o t/w t)^2) D)
    (hC : (∫ t in D,(c t*w t)^2)≤C) (hO : (∫ t in D,(o t/w t)^2)≤O) :
    (∫ t in a..b,c t*o t)^2≤C*O := by
  have sc := (square_integral_le_set hab (fun t => c t*w t) D contains ic).trans hC
  have so := (square_integral_le_set hab (fun t => o t/w t) D contains io).trans hO
  have noch : 0≤∫ t in a..b,(o t/w t)^2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have nonC : 0≤C := (intervalIntegral.integral_nonneg hab (f:=fun t => (c t*w t)^2)
    (fun _ _ => sq_nonneg _)).trans sc
  exact (weighted_square hab c o w cc co cw hw).trans (mul_le_mul sc so noch nonC)

/-- Combine the given cumulative flux estimate and a certified
square budget. Both the general entrance and zero entrance retain
the original amplitude units. -/
theorem protected_endpoint {x y q C O : ℝ} (hx : 0≤x) (growth : x≤y+q) (cost : q^2≤C*O) :
    x≤y+Real.sqrt (C*O) ∧ (y=0 → x^2≤C*O) := by
  refine ⟨growth.trans (add_le_add_left (Real.le_sqrt_of_sq_le cost) y),?_⟩
  intro zero
  rw [zero,zero_add] at growth
  exact (pow_le_pow_left₀ hx growth 2).trans cost

end
end MemoryProofs.BoundaryExposure

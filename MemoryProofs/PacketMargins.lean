import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace MemoryProofs.PacketMargins
noncomputable section
set_option autoImplicit false

/-- The physical-prefix bound has two exponential costs. A fixed
energy buffer and a positive cold margin control both uniformly. -/
theorem uniform_collar (M : ℕ) (β θ b y y' h loss : ℝ)
    (first : 0 < θ*(y'-y-loss))
    (second : 0 < β*(y-b)-Real.log 2-θ*(loss+h-y')) :
    let c := min (θ*(y'-y-loss)) (β*(y-b)-Real.log 2-θ*(loss+h-y'))
    0 < c ∧
    Real.exp (θ*(loss*M+y*M-y'*M)) +
      (2:ℝ)^M*Real.exp (θ*(loss*M+h*M-y'*M)-β*(y*M-b*M)) ≤
      2*Real.exp (-c*M) := by
  intro c
  have c1 : c ≤ θ*(y'-y-loss) := min_le_left _ _
  have c2 : c ≤ β*(y-b)-Real.log 2-θ*(loss+h-y') := min_le_right _ _
  refine ⟨lt_min first second,?_⟩
  have one : Real.exp (θ*(loss*M+y*M-y'*M)) ≤ Real.exp (-c*M) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr c1) (show (0:ℝ) ≤ M from Nat.cast_nonneg M)]
  have two : (2:ℝ)^M*Real.exp (θ*(loss*M+h*M-y'*M)-β*(y*M-b*M)) ≤ Real.exp (-c*M) := by
    rw [← Real.exp_log (by norm_num : 0 < (2:ℝ)),← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr c2) (show (0:ℝ) ≤ M from Nat.cast_nonneg M)]
  linarith

end
end MemoryProofs.PacketMargins

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace MemoryProofs.PacketSharpBand
open Set
noncomputable section
set_option autoImplicit false

/-- With a constant positive spectral weight on a sharp finite band,
the scalar one-excitation equation has a root above the upper edge.
The positive residue is the explicit integral of the squared pole. -/
theorem root_with_residue (a b ω strength : ℝ) (band : a < b) (coupling : 0 < strength) :
    ∃ z : ℝ, b<z ∧ z-ω-strength*Real.log ((z-a)/(z-b))=0 ∧
      0 < (1+strength*(b-a)/((z-a)*(z-b)))⁻¹ := by
  let d := b-a
  let B := |b-ω|
  let k := (B+2)/strength
  let lo := min 1 (d*Real.exp (-k))
  let hi := 1+B+strength*d
  let f := fun s => b-ω+s-strength*Real.log (1+d/s)
  have dp : 0 < d := sub_pos.mpr band
  have bpos : 0 ≤ B := abs_nonneg _
  have lp : 0 < lo := lt_min (by norm_num) (mul_pos dp (Real.exp_pos _))
  have hp : 1 ≤ hi := by dsimp [hi]; nlinarith [mul_nonneg coupling.le dp.le]
  have lh : lo≤hi := (min_le_left _ _).trans hp
  have hlow : f lo ≤ 0 := by
    have le : lo ≤ d*Real.exp (-k) := min_le_right _ _
    have bound : Real.exp k ≤ d/lo := by
      apply (le_div_iff₀ lp).mpr
      calc
        _ ≤ Real.exp k * (d*Real.exp (-k)) := mul_le_mul_of_nonneg_left le (Real.exp_pos _).le
        _ = d := by rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    have log : k ≤ Real.log (1+d/lo) := by
      rw [← Real.log_exp k]
      exact Real.log_le_log (Real.exp_pos _) (bound.trans (le_add_of_nonneg_left zero_le_one))
    have c := mul_le_mul_of_nonneg_left log coupling.le
    have eq : strength*k=B+2 := by
      dsimp [k]
      field_simp [coupling.ne']
    rw [eq] at c
    have z : lo≤1 := min_le_left _ _
    have b₁ : b-ω≤B := le_abs_self _
    dsimp only [f]
    linarith
  have hhigh : 0 ≤ f hi := by
    have hip : 0 < hi := lt_of_lt_of_le zero_lt_one hp
    have ddiv : d/hi≤d := (div_le_iff₀ hip).mpr (by nlinarith [mul_nonneg dp.le (sub_nonneg.mpr hp)])
    have nonneg : 0 ≤ d/hi := div_nonneg dp.le hip.le
    have log := Real.log_le_sub_one_of_pos (by linarith : 0<1+d/hi)
    have le : Real.log (1+d/hi)≤d := by linarith
    have c := mul_le_mul_of_nonneg_left le coupling.le
    have b₁ : -B≤b-ω := neg_abs_le _
    dsimp only [f,hi]
    linarith
  have cont : ContinuousOn f (Icc lo hi) := by
    have div : ContinuousOn (fun s => d/s) (Icc lo hi) :=
      continuousOn_const.div continuousOn_id (fun s hs => (lt_of_lt_of_le lp hs.1).ne')
    have log : ContinuousOn (fun s => Real.log (1+d/s)) (Icc lo hi) := by
      apply (continuousOn_const.add div).log
      intro s hs
      have sp : 0 < s := lp.trans_le hs.1
      exact (show 0 < 1+d/s by positivity).ne'
    exact (continuousOn_const.add continuousOn_id).sub (continuousOn_const.mul log)
  obtain ⟨s,hs,zero⟩ := intermediate_value_Icc lh cont ⟨hlow,hhigh⟩
  have sp : 0 < s := lp.trans_le hs.1
  have diff : 0 < b+s-a := by linarith
  refine ⟨b+s,by linarith,?_,?_⟩
  · have ratio : (b+s-a)/(b+s-b)=1+d/s := by
      dsimp [d]
      field_simp [sp.ne']
      ring
    rw [ratio]
    convert zero using 1
    dsimp only [f]
    ring
  · have ds : 0 < b+s-b := by linarith
    positivity

end
end MemoryProofs.PacketSharpBand

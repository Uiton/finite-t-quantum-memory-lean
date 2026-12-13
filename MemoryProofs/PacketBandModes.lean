import MemoryProofs.PacketSharpBand
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace MemoryProofs.PacketBandModes
open MeasureTheory intervalIntegral Set
noncomputable section
set_option autoImplicit false

/-- The sharp positive band has a nonzero emitter component in the
explicit one-excitation eigenfunction. The scalar and continuum
coordinate equations both use the same root above the upper edge. -/
theorem eigenfunction (a b ω κ : ℝ) (band : a<b) (coupling : 0<κ) :
    ∃ z : ℝ, b<z ∧ ∃ f : ℝ → ℝ, ContinuousOn f (Icc a b) ∧
      ω+κ*(∫ x in a..b, f x)=z ∧
      (∀ x ∈ Icc a b, x*f x+κ=z*f x) ∧
      0 < (1+(∫ x in a..b, (f x)^2))⁻¹ := by
  obtain ⟨z,hz,zero,_⟩ := PacketSharpBand.root_with_residue a b ω (κ^2) band (pow_pos coupling _)
  let f := fun x => κ/(z-x)
  have right : 0<z-b := sub_pos.mpr hz
  have left : 0<z-a := sub_pos.mpr (band.trans hz)
  have nz (x : ℝ) (hx : x ∈ Icc a b) : z-x≠0 :=
    (sub_pos.mpr (hx.2.trans_lt hz)).ne'
  have fc : ContinuousOn f (Icc a b) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) nz
  have inv : (∫ x in a..b, (z-x)⁻¹)=Real.log ((z-a)/(z-b)) := by
    rw [integral_comp_sub_left (fun x : ℝ => x⁻¹) z]
    exact integral_inv_of_pos right left
  refine ⟨z,hz,f,fc,?_,?_,?_⟩
  · change ω+κ*(∫ x in a..b, κ*(z-x)⁻¹)=z
    rw [intervalIntegral.integral_const_mul,inv]
    nlinarith [zero]
  · intro x hx
    change x*(κ/(z-x))+κ=z*(κ/(z-x))
    field_simp [nz x hx]
    ring
  · have nn : 0 ≤ (∫ x in a..b, (f x)^2) :=
      intervalIntegral.integral_nonneg band.le (fun x _ => sq_nonneg (f x))
    exact inv_pos.mpr (by linarith)

end
end MemoryProofs.PacketBandModes

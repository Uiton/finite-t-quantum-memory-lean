import MemoryProofs.PacketBandModes

namespace MemoryProofs.PacketPoleResidue
open MeasureTheory intervalIntegral Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- The continuum coefficient of the bound state is square integrable
with the exact normalization appearing in the emitter residue. -/
theorem pole_norm (a b z κ : ℝ) (band : a<b) (edge : b<z) :
    (∫ x in a..b, (κ/(z-x))^2)=κ^2*(b-a)/((z-a)*(z-b)) := by
  have left : 0<z-b := sub_pos.mpr edge
  have right : 0<z-a := sub_pos.mpr (band.trans edge)
  have ordered : z-b≤z-a := by linarith
  have away : (0:ℝ) ∉ uIcc (z-b) (z-a) := by
    rw [uIcc_of_le ordered]
    exact fun h => (not_le_of_gt left) h.1
  have int : (∫ x in z-b..z-a, x ^ (-2:ℤ))=((z-b)⁻¹-(z-a)⁻¹) := by
    rw [integral_zpow (n := -2) (Or.inr ⟨by norm_num,away⟩)]
    norm_num
    ring
  have integrand (x : ℝ) : (κ/(z-x))^2 = κ^2*(z-x)^(-2:ℤ) := by
    rw [div_pow,zpow_neg,zpow_ofNat]
    exact div_eq_mul_inv .. 
  simp_rw [integrand]
  rw [intervalIntegral.integral_const_mul,integral_comp_sub_left (fun x : ℝ => x^(-2:ℤ)) z,int]
  field_simp [left.ne',right.ne']
  ring_nf
  simp

end
end MemoryProofs.PacketPoleResidue

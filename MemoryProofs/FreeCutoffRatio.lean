import MemoryProofs.CleanPetz
import MemoryProofs.OccupationMajorant

namespace MemoryProofs.FreeCutoffRatio
open Finset Filter MemoryProofs.GridBath MemoryProofs.NumberCutoff MemoryProofs.SpectralQuadrature
open scoped BigOperators Topology
noncomputable section

/-- Exact retained fraction of the free oscillator partition. -/
theorem product_formula (J : Type*) [Fintype J] [DecidableEq J] {β : ℝ} (hb : 0<β) (m k : ℕ) :
    CleanPetz.correction J β m k = ((∏ j : ModesAt m, (1-(boltz β m j)^k))^Fintype.card J)⁻¹ := by
  have small (j : ModesAt m) : boltz β m j<1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) (freq_pos m j))
  have h : PhysicalBank.rawFactor J β m*(ReverseWords.bathHeat J β m k).trace =
      (((∏ j : ModesAt m, (1-(boltz β m j)^k))^Fintype.card J:ℝ):ℂ) := by
    simp only [PhysicalBank.rawFactor,ReverseWords.bathHeat,PhysicalBank.gibbs,ModeTensor.trace,BathMatrices.weight_trace,prod_const,card_univ]
    rw [← mul_pow,← prod_mul_distrib,Complex.ofReal_pow,Complex.ofReal_prod]
    apply congrArg (fun x : ℂ => x^Fintype.card J)
    apply prod_congr rfl; intro j _
    rw [← Complex.ofReal_mul,OccupationMajorant.partition_eq]
  have pos : 0≤(∏ j : ModesAt m, (1-(boltz β m j)^k))^Fintype.card J := by
    apply pow_nonneg; apply prod_nonneg; intro j _
    exact sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le (small j).le)
  rw [CleanPetz.correction,h,Complex.norm_real,Real.norm_of_nonneg pos]

/-- The lowest mesh frequency alone leaves a constant missing fraction
when the number cutoff is the reciprocal frequency spacing. -/
theorem diagonal_lower {β : ℝ} (hb : 0<β) (m : ℕ) :
    (1-Real.exp (-β))⁻¹ ≤ CleanPetz.correction Unit β (m+1) (m+2) := by
  let first : ModesAt (m+1) := ⟨0, by positivity⟩
  let f (j : ModesAt (m+1)) := 1-(boltz β (m+1) j)^(m+2)
  have small (j : ModesAt (m+1)) : boltz β (m+1) j<1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) (freq_pos _ j))
  have pos (j) : 0<f j := sub_pos.mpr (pow_lt_one₀ (Real.exp_pos _).le (small j) (by omega : m+2≠0))
  have leone (j) : f j≤1 := sub_le_self _ (pow_nonneg (Real.exp_pos _).le _)
  have first_pow : (boltz β (m+1) first)^(m+2)=Real.exp (-β) := by
    rw [boltz,← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp [freq,point,first]
    field_simp
    ring
  have bound : ∏ j, f j≤1-Real.exp (-β) := by
    rw [← mul_prod_erase univ f (mem_univ first)]
    have rest : ∏ j ∈ univ.erase first, f j≤1 := prod_le_one (fun j _ => (pos j).le) (fun j _ => leone j)
    calc f first * ∏ j ∈ univ.erase first, f j ≤ f first * 1 := mul_le_mul_of_nonneg_left rest (pos first).le
         _ = _ := by simp only [mul_one,f,first_pow]
  rw [product_formula Unit hb,Fintype.card_unit,pow_one]
  exact inv_anti₀ (prod_pos (fun j _ => pos j)) bound

theorem diagonal_fails {β : ℝ} (hb : 0<β) :
    ¬Tendsto (fun m => CleanPetz.correction Unit β (m+1) (m+2)) atTop (𝓝 1) := by
  intro h
  have small := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
  have large : 1<(1-Real.exp (-β))⁻¹ := (one_lt_inv₀ (sub_pos.mpr small)).mpr (by linarith [Real.exp_pos (-β)])
  exact (not_le_of_gt large) (ge_of_tendsto h (Eventually.of_forall (diagonal_lower hb)))

end
end MemoryProofs.FreeCutoffRatio

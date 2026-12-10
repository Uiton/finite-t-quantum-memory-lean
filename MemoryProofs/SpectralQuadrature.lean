import MemoryProofs.ThermalSpectrum
namespace MemoryProofs.SpectralQuadrature
open MemoryProofs.ThermalSpectrum MeasureTheory Finset Filter
open scoped Topology BigOperators
noncomputable section

def cell (n k : ℕ) : Set ℝ := active n ∩ {w | ⌊w*(n+1:ℝ)⌋₊=k}
def point (n k : ℕ) : ℝ := k/(n+1:ℝ)
theorem cell_meas (n k : ℕ) : MeasurableSet (cell n k) :=
  (active_measurable n).inter (((measurable_id.mul_const ((n:ℝ)+1)).nat_floor) (measurableSet_singleton k))

theorem finite_cells (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) (z : ℂ) (n : ℕ) :
    quadrature ν β z n =
      ∑ k ∈ range (n*(n+1)+1), (ν.real (cell n k)) • kernel β z (point n k) := by
  classical
  let S := range (n*(n+1)+1)
  let f := kernel β z
  have repr (w : ℝ) : cellValue f n w =
      ∑ k ∈ S, (cell n k).indicator (fun _ => f (point n k)) w := by
    by_cases h : w∈active n
    · have hi : ⌊w*(n+1:ℝ)⌋₊ ≤ n*(n+1) := by
        have x := Nat.floor_mono (mul_le_mul_of_nonneg_right h.2 (show (0:ℝ)≤n+1 by positivity))
        rw [show (n:ℝ)*((n:ℝ)+1) = ((n*(n+1):ℕ):ℝ) by push_cast; rfl,Nat.floor_natCast] at x
        exact x
      simp only [cell,Set.indicator_apply,Set.mem_inter_iff,Set.mem_setOf_eq,h,true_and]
      rw [sum_ite_eq]
      rw [if_pos (show ⌊w*(n+1:ℝ)⌋₊ ∈ S from mem_range.mpr (by omega)),cellValue,if_pos (show 0<sample n w ∧ w≤n from h)]
      rfl
    · have hn : ¬(0<sample n w ∧ w≤n) := h
      simp [cellValue,hn,cell,Set.indicator_apply,h]
  change (∫ w, cellValue f n w ∂ν)=_
  simp_rw [repr]
  rw [integral_finset_sum]
  · apply sum_congr rfl; intro k _
    rw [integral_indicator (cell_meas n k),setIntegral_const]
  · intro k _; exact (integrable_const _).indicator (cell_meas n k)

theorem mesh_forward_bound (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) (z : ℂ)
    (lo : 0≤z.re) (hi : z.re≤β) (n : ℕ) : ‖quadrature ν β z n‖ ≤ ν.real Set.univ := by
  apply (norm_integral_le_of_norm_le_const (C := 1) _).trans_eq (one_mul _)
  apply ae_of_all; intro w
  unfold cellValue
  split_ifs with h
  · exact forward_strip h.1.le lo hi
  · simp

theorem mesh_reverse_bound (ν : Measure ℝ) (β D : ℝ) (z : ℂ) (hd : 0≤D)
    (lo : -D≤z.re) (hi : z.re≤D) (pos : ∀ᵐ w ∂ν, 0<w)
    (integ : Integrable (fun w => Real.exp (D*w)) ν) (n : ℕ) :
    ‖quadrature ν β z n‖ ≤ ∫ w, Real.exp (D*w) ∂ν := by
  apply norm_integral_le_of_norm_le integ
  filter_upwards [pos] with w hw
  unfold cellValue
  split_ifs with h
  · exact (reverse_strip h.1.le lo hi).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sample_bounds n hw.le).2.1 hd))
  · simp [(Real.exp_pos _).le]

theorem cutoff_moment (ν : Measure ℝ) [IsFiniteMeasure ν] {D Λ : ℝ}
    (hD : 0≤D) (support : ∀ᵐ w ∂ν, w≤Λ) :
    Integrable (fun w => Real.exp (D*w)) ν ∧
    (∫ w, Real.exp (D*w) ∂ν) ≤ ν.real Set.univ * Real.exp (D*Λ) := by
  have h : ∀ᵐ w ∂ν, Real.exp (D*w) ≤ Real.exp (D*Λ) :=
    support.mono fun _ hw => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hD)
  have int : Integrable (fun w : ℝ => Real.exp (D*w)) ν :=
    (integrable_const (Real.exp (D*Λ))).mono' (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using h)
  exact ⟨int,by simpa using integral_mono_ae int (integrable_const _) h⟩

def occupation (β w : ℝ) := Real.exp (-β*w)/(1-Real.exp (-β*w))
def bare (β : ℝ) (z : ℂ) (w : ℝ) :=
  ((occupation β w+1:ℝ):ℂ)*Complex.exp (-z*(w:ℂ)) +
  (occupation β w:ℂ)*Complex.exp (z*(w:ℂ))

/-- Dividing a cell's thermal mass by 2nβ+1 yields its squared oscillator form factor. -/
theorem bose_normalization {β w : ℝ} (hβ : 0<β) (hw : 0<w) (z : ℂ) :
    bare β z w = ((2*occupation β w+1:ℝ):ℂ)*kernel β z w := by
  let r := Real.exp (-β*w)
  have hr : r<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have a : (1:ℂ)-(r:ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hr.ne')
  have b : (1:ℂ)+(r:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (by dsimp [r]; positivity : 0<1+r))
  have factor : Complex.exp ((z-(β:ℂ))*(w:ℂ)) = (r:ℂ)*Complex.exp (z*(w:ℂ)) := by
    dsimp [r]; rw [Complex.ofReal_exp,← Complex.exp_add]; congr 1; push_cast; ring
  unfold bare kernel
  rw [factor]
  unfold occupation; rw [show Real.exp (-β*w)=r from rfl]
  push_cast; field_simp; ring

end
end MemoryProofs.SpectralQuadrature

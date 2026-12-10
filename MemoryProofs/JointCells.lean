import MemoryProofs.OccupationLoss
import MemoryProofs.SpectralQuadrature

namespace MemoryProofs.JointCells
open MeasureTheory Finset Filter MemoryProofs.ThermalSpectrum MemoryProofs.SpectralQuadrature
open MemoryProofs.OccupationLoss MemoryProofs.GridBath MemoryProofs.ReservoirSeries MemoryProofs.Modes
open scoped BigOperators Topology
noncomputable section

def gain (β : ℝ) (n k : ℕ) (ω : ℝ) := (1+loss n (Real.exp (-β*ω)) k)^2

theorem gain_range (β : ℝ) (n k : ℕ) (ω : ℝ) : 0≤gain β n k ω ∧ gain β n k ω≤9 := by
  have lo := loss_nonneg n k (Real.exp_pos (-β*ω)).le
  have hi := loss_le_two n (Real.exp (-β*ω)) k
  refine ⟨sq_nonneg _,?_⟩
  unfold gain; nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤4+loss n (Real.exp (-β*ω)) k by linarith)]

private theorem gain_cont (β : ℝ) (n k : ℕ) : Continuous (gain β n k) := by
  unfold gain loss
  fun_prop (disch := intro x; positivity)

def weighted (ν : Measure ℝ) (β : ℝ) (n : ℕ) (z : ℂ) (m k : ℕ) :=
  ∫ ω, cellValue (fun u => (gain β n k u:ℂ)*kernel β z u) m ω ∂ν

/-- The quadrature formula with an arbitrary cell function, including an
occupation-dependent gain. It uses exactly the cells of the physical grid. -/
theorem cells (ν : Measure ℝ) [IsFiniteMeasure ν] (f : ℝ → ℂ) (m : ℕ) :
    (∫ ω, cellValue f m ω ∂ν)=∑ j : ModesAt m, (ν.real (cell m (j.val+1))) • f (freq m j) := by
  let S := range (m*(m+1)+1)
  have repr (w : ℝ) : cellValue f m w=∑ i ∈ S, (cell m i).indicator (fun _ => f (point m i)) w := by
    by_cases h : w∈active m
    · have hi : ⌊w*(m+1:ℝ)⌋₊≤m*(m+1) := by
        have x := Nat.floor_mono (mul_le_mul_of_nonneg_right h.2 (show (0:ℝ)≤m+1 by positivity))
        rw [show (m:ℝ)*((m:ℝ)+1)=((m*(m+1):ℕ):ℝ) by push_cast; rfl,Nat.floor_natCast] at x
        exact x
      let j := ⌊w*(m+1:ℝ)⌋₊
      have member : j∈S := mem_range.mpr (by dsimp [j]; omega)
      rw [sum_eq_single j]
      · rw [Set.indicator_of_mem (show w∈cell m j from ⟨h,rfl⟩),cellValue,if_pos (show 0<sample m w ∧ w≤(m:ℝ) from h)]; rfl
      · intro i _ ne; exact Set.indicator_of_not_mem (fun h' : w∈cell m i => ne h'.2.symm) _
      · exact fun no => False.elim (no member)
    · have hn : ¬(0<sample m w ∧ w≤m) := h
      simp [cellValue,hn,cell,Set.indicator_apply,h]
  simp_rw [repr]
  rw [integral_finset_sum]
  · simp_rw [integral_indicator (cell_meas ..),setIntegral_const]
    dsimp only [S]; rw [sum_range_succ',empty_zero,measureReal_empty,zero_smul,add_zero]
    exact (Fin.sum_univ_eq_sum_range (fun i => ν.real (cell m (i+1)) • f (point m (i+1))) (m*(m+1))).symm
  · intro i _; exact (integrable_const _).indicator (cell_meas m i)

theorem weighted_pairs (ν : Measure ℝ) [IsFiniteMeasure ν] {β : ℝ} (hb : 0<β) (m k n : ℕ) (z t : ℂ) :
    (∑ j, (1+loss n (boltz β m j) k)^2*absPair (boltz β m j) (source ν β m j z) (source ν β m j t))=
      (weighted ν β n ((z.re:ℂ)-(t.re:ℂ)) m k).re := by
  rw [weighted,cells,Complex.re_sum]; apply sum_congr rfl; intro j _
  have c := cell_covariance hb (freq_pos m j) (measureReal_nonneg (μ := ν) (s := cell m (j.val+1))) (z.re:ℂ) (t.re:ℂ)
  change MemoryProofs.FreeOscillator.contraction (boltz β m j) (source ν β m j (z.re:ℂ)) (source ν β m j (t.re:ℂ))=_ at c
  rw [← abs_source ν β m j z,← abs_source ν β m j t,abs_pair] at c
  have e := congrArg Complex.re c
  simp only [Complex.ofReal_re,Complex.re_ofReal_mul] at e
  rw [e]; simp only [Complex.real_smul,Complex.re_ofReal_mul,gain,GridBath.boltz]; ring

private theorem weighted_limit (ν : Measure ℝ) {β : ℝ} (hb : 0<β) (n : ℕ) (z : ℂ)
    (pos : ∀ᵐ ω ∂ν, 0<ω) (B : ℝ → ℝ) (integr : Integrable B ν)
    (dom : ∀ ω, 0<ω → ∀ u∈Set.Icc 0 ω, ‖kernel β z u‖≤B ω)
    (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => weighted ν β n z (m i) (k i)) atTop (𝓝 (covariance ν β z)) := by
  have f (i : ℕ) : Continuous (fun u => (gain β n (k i) u:ℂ)*kernel β z u) :=
    (Complex.continuous_ofReal.comp (gain_cont ..)).mul (kernel_continuous ..)
  apply tendsto_integral_of_dominated_convergence (fun ω => 9*B ω)
    (fun i => (cell_measurable (f i) (m i)).aestronglyMeasurable) (integr.const_mul 9)
  · intro i; filter_upwards [pos] with ω hw
    have b := sample_bounds (m i) hw.le
    have d := dom ω hw _ ⟨b.1,b.2.1⟩
    unfold cellValue; split_ifs
    · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gain_range ..).1]
      exact mul_le_mul (gain_range ..).2 d (norm_nonneg _) (by norm_num)
    · rw [norm_zero]; exact mul_nonneg (by norm_num) ((norm_nonneg _).trans d)
  · filter_upwards [pos] with ω hw
    let u := fun i => sample (m i) ω
    have us : Tendsto u atTop (𝓝 ω) := (sample_tendsto hw.le).comp hm
    have r := Real.continuous_exp.continuousAt.tendsto.comp (us.const_mul (-β))
    have l := vanishes n r (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by nlinarith : -β*ω<0)) hk
    have a := ((tendsto_const_nhds (x := (1:ℝ))).add l).pow 2
    simp only [add_zero,one_pow] at a
    have cell := (cell_tendsto (kernel_continuous β z) hw).comp hm
    have prod := (Complex.continuous_ofReal.continuousAt.tendsto.comp a).mul cell
    simp only [Complex.ofReal_one,one_mul] at prod
    apply prod.congr; intro i
    dsimp only [Function.comp_apply]; unfold cellValue
    split_ifs <;> simp [gain,u]

theorem forward (ν : Measure ℝ) [IsFiniteMeasure ν] {β : ℝ} (hb : 0<β) (n : ℕ) (z : ℂ)
    (lo : 0≤z.re) (hi : z.re≤β) (pos : ∀ᵐ ω ∂ν, 0<ω) (m k : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => weighted ν β n z (m i) (k i)) atTop (𝓝 (covariance ν β z)) :=
  weighted_limit ν hb n z pos (fun _ => 1) (integrable_const _) (fun _ _ _ h => forward_strip h.1 lo hi) m k hm hk

theorem reverse (ν : Measure ℝ) {β D : ℝ} (hb : 0<β) (hd : 0≤D) (n : ℕ) (z : ℂ)
    (lo : -D≤z.re) (hi : z.re≤D) (pos : ∀ᵐ ω ∂ν, 0<ω) (int : Integrable (fun ω => Real.exp (D*ω)) ν)
    (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => weighted ν β n z (m i) (k i)) atTop (𝓝 (covariance ν β z)) :=
  weighted_limit ν hb n z pos _ int (fun _ _ _ h => (reverse_strip h.1 lo hi).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 hd))) m k hm hk

end
end MemoryProofs.JointCells

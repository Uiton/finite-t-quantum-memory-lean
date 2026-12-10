import MemoryProofs.OccupationAssignments
import MemoryProofs.JointCells

namespace MemoryProofs.JointWords
open Finset Filter MeasureTheory MemoryProofs.GridBath MemoryProofs.Modes MemoryProofs.ThermalSpectrum
open MemoryProofs.ReservoirSeries MemoryProofs.OccupationAssignments MemoryProofs.SpectralQuadrature
open scoped Topology BigOperators
noncomputable section

/-- A contracted pair either lies on the forward KMS strip or has an
integrable reverse-strip majorant for the particular thermal measure. -/
def Admissible (ν : Measure ℝ) (β : ℝ) (x : ℝ) : Prop :=
  (0≤x ∧ x≤β) ∨ ∃ D : ℝ, 0≤D ∧ -D≤x ∧ x≤D ∧ Integrable (fun ω => Real.exp (D*ω)) ν

theorem pair (ν : Measure ℝ) [IsFiniteMeasure ν] {β : ℝ} (hb : 0<β) (pos : ∀ᵐ ω ∂ν, 0<ω)
    (n : ℕ) (z : ℂ) (ok : Admissible ν β z.re) (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => quadrature ν β z (m i)) atTop (𝓝 (covariance ν β z)) ∧
    Tendsto (fun i => JointCells.weighted ν β n z (m i) (k i)) atTop (𝓝 (covariance ν β z)) := by
  rcases ok with ⟨lo,hi⟩ | ⟨D,hd,lo,hi,int⟩
  · exact ⟨(quadrature_forward ν β z lo hi pos).comp hm,JointCells.forward ν hb n z lo hi pos m k hm hk⟩
  · exact ⟨(quadrature_reverse ν β D z hd lo hi pos int).comp hm,JointCells.reverse ν hb hd n z lo hi pos int m k hm hk⟩

private theorem real_word_limit {A : Type*} (C : ℕ → A → A → ℝ) (D : A → A → ℝ) :
    ∀ n (w : Fin n → A), (∀ i j, i<j → Tendsto (fun t => C t (w i) (w j)) atTop (𝓝 (D (w i) (w j)))) →
      Tendsto (fun t => Wick.word (C t) n w) atTop (𝓝 (Wick.word D n w))
  | 0,_,_ => tendsto_const_nhds
  | 1,_,_ => tendsto_const_nhds
  | n+2,w,h => by
    simp only [Wick.word]; apply tendsto_finset_sum; intro j _
    exact (h 0 j.succ (Fin.succ_pos _)).mul (real_word_limit C D n _
      (fun i l ord => h _ _ (Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove j ord))))

private theorem small_boltz {β : ℝ} (hb : 0<β) (m : ℕ) (j : ModesAt m) : boltz β m j<1 :=
  Real.exp_lt_one_iff.mpr (by have h := freq_pos m j; nlinarith)

/-- Bound in the normalization of the physical finite box itself. -/
theorem finite_bound (ν : Measure ℝ) [IsFiniteMeasure ν] {β v : ℝ} (hb : 0<β) (hv : 0≤v) (m : ℕ)
    {k : ℕ} (hk : 0<k) (n : ℕ) (w : Fin n → ℂ)
    (cap : ∀ i j, i<j → (quadrature ν β ((w i).re-(w j).re : ℂ) m).re≤v) :
    ‖traceWord ν β m k n w‖≤Wick.moment v n := by
  have b := summed_bound (boltz β m) (source ν β m) (fun _ => Real.exp_pos _) (small_boltz hb m) hk n w
  apply b.trans; apply word_bound _ _ hv
  · intro i j h; rw [abs_grid ν β hb]; exact cap i j h
  · intro x y; exact sum_nonneg (fun j _ => abs_pair_nonneg (Real.exp_pos _).le (small_boltz hb m j).le ..)

/-- Both cutoffs may grow along arbitrary sequences. Pair contractions and
the finite-box Wick majorant have the same limit, including real-time phases. -/
theorem physical (ν : Measure ℝ) [IsFiniteMeasure ν] {β : ℝ} (hb : 0<β) (pos : ∀ᵐ ω ∂ν, 0<ω)
    (n : ℕ) (w : Fin n → ℂ) (ok : ∀ i j, i<j → Admissible ν β (w i-w j).re)
    (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => traceWord ν β (m i) (k i) n w) atTop (𝓝 (Wick.word (fun s t => covariance ν β (s-t)) n w)) := by
  let project := fun (s t : ℂ) => (s.re:ℂ)-(t.re:ℂ)
  let F i := Wick.word (fun s t : ℂ => quadrature ν β (s-t) (m i)) n w
  let B i := Wick.word (fun s t : ℂ => (quadrature ν β (project s t) (m i)).re) n w
  let C i := Wick.word (fun s t : ℂ => (JointCells.weighted ν β n (project s t) (m i) (k i)).re) n w
  let D := Wick.word (fun s t : ℂ => (covariance ν β (project s t)).re) n w
  have lf : Tendsto F atTop (𝓝 (Wick.word (fun s t => covariance ν β (s-t)) n w)) := by
    apply Wick.ordered_tendsto; intro i j h; exact (pair ν hb pos n _ (ok i j h) m k hm hk).1
  have proj (i j : Fin n) (h : i<j) : Admissible ν β (project (w i) (w j)).re := by
    simpa only [project,Complex.sub_re,Complex.ofReal_re] using ok i j h
  have lb : Tendsto B atTop (𝓝 D) := by
    apply real_word_limit; intro i j h
    exact Complex.continuous_re.continuousAt.tendsto.comp (pair ν hb pos n _ (proj i j h) m k hm hk).1
  have lc : Tendsto C atTop (𝓝 D) := by
    apply real_word_limit; intro i j h
    exact Complex.continuous_re.continuousAt.tendsto.comp (pair ν hb pos n _ (proj i j h) m k hm hk).2
  have upper := lc.sub lb
  rw [sub_self] at upper
  have diff : Tendsto (fun i => ‖traceWord ν β (m i) (k i) n w-F i‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper (Eventually.of_forall (fun _ => norm_nonneg _))
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
    have e := summed_error (boltz β (m i)) (source ν β (m i)) (fun _ => Real.exp_pos _) (small_boltz hb (m i)) hi n w
    simpa only [F,B,C,project,grid_kernel ν β hb,abs_grid ν β hb,JointCells.weighted_pairs ν hb,summedBox,box,subword,traceWord] using e
  have total := (tendsto_zero_iff_norm_tendsto_zero.mpr diff).add lf
  simpa only [sub_add_cancel,zero_add] using total

end
end MemoryProofs.JointWords

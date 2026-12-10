import MemoryProofs.Modes
import MemoryProofs.OperationalLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace MemoryProofs.CutoffLimit
open Filter Finset MemoryProofs.NumberCore MemoryProofs.FreeOscillator MemoryProofs.NumberCutoff
open MemoryProofs.Modes MemoryProofs.WickLists MemoryProofs.OperationalLimit
open scoped Topology BigOperators
noncomputable section

/-- Normalize by the full free partition function before the Tannery step. -/
def raw (r : ℝ) (k n : ℕ) (w : Fin n → Field) :=
  ((1-r:ℝ):ℂ) * ∑' i, (r:ℂ)^i*compressed k n w i i

theorem raw_bound {r : ℝ} (hr : 0<r) (hl : r<1) (k n : ℕ) (w : Fin n → Field) :
    ‖raw r k n w‖ ≤ ‖Wick.word (contraction r) n (absolute ∘ w)‖ := by
  let b := fun i => r^i*paths n w i i
  have e (i : ℕ) : diagWeight r (word n (absolute ∘ w)) i=(b i:ℂ) := by simp [diagWeight,absolute_paths,b]
  have nb (i : ℕ) : 0≤b i := mul_nonneg (pow_nonneg hr.le _) (paths_nonneg ..)
  have hs := (sum_weight hr hl (growth_word n (absolute ∘ w))).norm
  simp only [e,Complex.norm_real,Real.norm_of_nonneg (nb _)] at hs
  have bound (i : ℕ) : ‖(r:ℂ)^i*compressed k n w i i‖≤b i := by
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (path_domination ..) (pow_nonneg hr.le _)
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound hs
  rw [← oscillator_wick hr hl]; unfold raw thermal
  simp only [norm_mul,e,← Complex.ofReal_tsum,Complex.norm_real,Real.norm_of_nonneg (tsum_nonneg nb)]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum bound hs)) (norm_nonneg _)

theorem raw_limit {r : ℝ} (hr : 0<r) (hl : r<1) (n : ℕ) (w : Fin n → Field) :
    Tendsto (fun k => raw r k n w) atTop (𝓝 (Wick.word (contraction r) n w)) := by
  rw [← oscillator_wick hr hl]
  exact (trace_cutoff hr hl n w).const_mul _

variable {J A : Type*} [Fintype J] [DecidableEq J]

def rect (r : J → ℝ) (s : J → A → Field) (k : ℕ) (w : List (J × A)) :=
  ∏ j, raw (r j) k (letters w j).length (fun i => s j ((letters w j).get i).2)

theorem rect_bound (r : J → ℝ) (hr : ∀ j, 0<r j) (hl : ∀ j, r j<1)
    (s : J → A → Field) (k : ℕ) (w : List (J × A)) :
    ‖rect r s k w‖≤‖eval (oscillatorKernel r (fun j => absolute ∘ s j)) w‖ := by
  rw [oscillator_product r hr hl]; unfold rect
  simp only [norm_prod]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro j _; rw [oscillator_wick (hr j) (hl j)]
  exact raw_bound (hr j) (hl j) .. 

theorem rect_limit (r : J → ℝ) (hr : ∀ j, 0<r j) (hl : ∀ j, r j<1)
    (s : J → A → Field) (w : List (J × A)) :
    Tendsto (fun k => rect r s k w) atTop (𝓝 (eval (oscillatorKernel r s) w)) := by
  rw [oscillator_product r hr hl]; apply tendsto_finset_prod; intro j _
  rw [oscillator_wick (hr j) (hl j)]; exact raw_limit (hr j) (hl j) ..

omit [DecidableEq J] in
/-- The rectangle partition correction is independent of the word length. Its
square (the clean comparison) and all other fixed powers tend to one. -/
theorem partition_ratio (r : J → ℝ) (hr : ∀ j, 0<r j) (hl : ∀ j, r j<1) (p : ℕ) :
    Tendsto (fun k => (∏ j, (1-r j)⁻¹/partition (r j) k)^p) atTop (𝓝 1) := by
  have h (j : J) : Tendsto (fun k => (1-r j)⁻¹/partition (r j) k) atTop (𝓝 1) := by
    have ne := inv_ne_zero (sub_ne_zero.mpr (hl j).ne')
    simpa only [div_self ne] using (tendsto_const_nhds (x := (1-r j)⁻¹)).div (partition_limit (hr j) (hl j)) ne
  simpa using (tendsto_finset_prod univ (fun j _ => h j)).pow p

omit [DecidableEq J] in
/-- Remove the occupation cutoff *before* the frequency mesh. The raw words
can be non-Gaussian. Only their limits and a summable path majorant enter. -/
theorem remove_occupation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : J → ℝ) (hr : ∀ j, 0<r j) (hl : ∀ j, r j<1) (p : ℕ)
    (a : ℕ → ℕ → E) (b : ℕ → E) (major : ℕ → ℝ) (hs : Summable major)
    (bound : ∀ k n, ‖a k n‖≤major n)
    (limit : ∀ n, Tendsto (fun k => a k n) atTop (𝓝 (b n))) :
    Tendsto (fun k => (∏ j, (1-r j)⁻¹/partition (r j) k)^p • ∑' n, a k n) atTop (𝓝 (∑' n, b n)) := by
  have t := tendsto_tsum_of_dominated_convergence hs limit (Eventually.of_forall bound)
  simpa using (partition_ratio r hr hl p).smul t

/-- Fatou on squared number-core matrix entries. A uniform positive form bound
passes to all columns at once without an interchange of an uncontrolled trace. -/
theorem positive_form_limit {ι : Type*} (u : ℕ → ι → ℂ) (a : ι → ℂ) (C : ℝ)
    (lim : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (a i)))
    (bound : ∀ k (S : Finset ι), ∑ i ∈ S, ‖u k i‖^2≤C) :
    Summable (fun i => ‖a i‖^2) ∧ ∑' i, ‖a i‖^2≤C := by
  have h (S : Finset ι) : ∑ i ∈ S, ‖a i‖^2≤C := le_of_tendsto
    (tendsto_finset_sum S (fun i _ => (lim i).norm.pow 2)) (Eventually.of_forall fun k => bound k S)
  have s := summable_of_sum_le (fun i => sq_nonneg ‖a i‖) h
  exact ⟨s,s.tsum_le_of_sum_le h⟩

/-- Normalized continuum channel and inherited finite-volume operational bound.
The numerator and partition have independent limits. Fixed system size and time
are outside these limits, so the theorem also applies at any chosen t(M). -/
theorem channel_limit {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (N : ℕ → Channel I O) (A target : Channel I O) (Z : ℕ → ℂ) (z : ℂ) (hz : z≠0)
    (lim : ∀ i j a b, Tendsto (fun k => N k i j a b) atTop (𝓝 (A i j a b)))
    (part : Tendsto Z atTop (𝓝 z)) (bounds : ℕ → ℝ) (e : ℝ) (he : 0≤e)
    (rates : Tendsto bounds atTop (𝓝 e))
    (chan : ∀ k, CP (fun i j a b => N k i j a b/Z k) ∧ TP (fun i j a b => N k i j a b/Z k))
    (finite : ∀ k, diamond ((fun i j a b => N k i j a b/Z k)-target)≤bounds k) :
    let S := fun i j a b => A i j a b/z
    CP S ∧ TP S ∧
      Tendsto (fun k => diamond ((fun i j a b => N k i j a b/Z k)-S)) atTop (𝓝 0) ∧ diamond (S-target)≤e := by
  dsimp only
  let T := fun k i j a b => N k i j a b/Z k
  let S := fun i j a b => A i j a b/z
  have t i j a b : Tendsto (fun k => T k i j a b) atTop (𝓝 (S i j a b)) := (lim ..).div part hz
  obtain ⟨cp,tp⟩ := cptp_closed T S t chan
  refine ⟨cp,tp,diamond_converges T S t,?_⟩
  apply csSup_le ⟨_,Set.mem_insert _ _⟩
  rintro y (rfl | ⟨P,rfl⟩)
  · exact he
  · have a : Tendsto (fun k => evaluate (T k-target) P) atTop (𝓝 (evaluate (S-target) P)) :=
      tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun a _ =>
        tendsto_finset_sum _ fun b _ => ((t i j a b).sub_const _).mul_const _)
    exact le_of_tendsto_of_tendsto' a.norm rates (fun k => (test_le_diamond _ P).trans (finite k))

end
end MemoryProofs.CutoffLimit

import MemoryProofs.CutoffLimit
namespace MemoryProofs.GridBath
open MemoryProofs.NumberCore MemoryProofs.FreeOscillator MemoryProofs.Modes MemoryProofs.CutoffLimit
open MemoryProofs.ThermalSpectrum MemoryProofs.SpectralQuadrature MemoryProofs.WickLists
open MeasureTheory Finset Filter
open scoped BigOperators Topology
noncomputable section

abbrev ModesAt (m : ℕ) := Fin (m*(m+1))
def freq (m : ℕ) (j : ModesAt m) := point m (j.val+1)
def boltz (β : ℝ) (m : ℕ) (j : ModesAt m) := Real.exp (-β*freq m j)
def source (ν : Measure ℝ) (β : ℝ) (m : ℕ) (j : ModesAt m) :=
  cellField β (freq m j) (ν.real (cell m (j.val+1)))

theorem freq_pos (m : ℕ) (j : ModesAt m) : 0<freq m j := by unfold freq point; positivity

theorem empty_zero (m : ℕ) : cell m 0=∅ := by
  ext w
  simp only [cell,active,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_and]
  rintro ⟨pos,_⟩ zero
  simp only [sample,zero,Nat.cast_zero,zero_div,lt_irrefl] at pos

theorem grid_kernel (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) (hβ : 0<β) (m : ℕ) (z t : ℂ) :
    (∑ j, contraction (boltz β m j) (source ν β m j z) (source ν β m j t))=quadrature ν β (z-t) m := by
  have term (j : ModesAt m) : contraction (boltz β m j) (source ν β m j z) (source ν β m j t)=
      (ν.real (cell m (j.val+1))) • kernel β (z-t) (point m (j.val+1)) :=
    cell_covariance hβ (freq_pos ..) measureReal_nonneg z t
  simp_rw [term]
  rw [finite_cells,sum_range_succ',empty_zero,measureReal_empty,zero_smul,add_zero]
  exact Fin.sum_univ_eq_sum_range (fun i => ν.real (cell m (i+1)) • kernel β (z-t) (point m (i+1))) (m*(m+1))

/-- Actual rectangular occupation-cutoff product trace, summed over every
assignment in the expansion of a sum of independent linear oscillator fields. -/
def traceWord (ν : Measure ℝ) (β : ℝ) (m k n : ℕ) (w : Fin n → ℂ) : ℂ :=
  ∑ a : Fin n → ModesAt m,
    let u := List.ofFn (fun i => (a i,w i))
    ∏ j, finiteTrace (boltz β m j) k (letters u j).length
      (fun i => source ν β m j ((letters u j).get i).2)

theorem occupation_to_grid (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) (hβ : 0<β)
    (m n : ℕ) (w : Fin n → ℂ) :
    Tendsto (fun k => traceWord ν β m k n w) atTop
      (𝓝 (Wick.word (fun z t => quadrature ν β (z-t) m) n w)) := by
  let r := boltz β m
  let s := source ν β m
  have hr (j : ModesAt m) : 0<r j := Real.exp_pos _
  have hl (j : ModesAt m) : r j<1 := Real.exp_lt_one_iff.mpr (by have h := freq_pos m j; nlinarith)
  have iden : (fun z t => quadrature ν β (z-t) m) = fun z t => ∑ j, contraction (r j) (s j z) (s j t) :=
    funext fun z => funext fun t => (grid_kernel ν β hβ m z t).symm
  rw [iden,← sum_modes]
  apply tendsto_finset_sum; intro a _
  have h := rectangular_words r hr hl s (List.ofFn (fun i => (a i,w i)))
  rwa [eval_ofFn] at h

/-- An explicit iterated reservoir limit on every word and every time list
within a strip of finite exponential mass. There is no simultaneous-rate premise. -/
theorem reservoir_word (ν : Measure ℝ) [IsFiniteMeasure ν] (β D : ℝ) (hβ : 0<β) (hD : 0≤D)
    (support : ∀ᵐ u ∂ν, 0<u) (integ : Integrable (fun u => Real.exp (D*u)) ν)
    (n : ℕ) (w : Fin n → ℂ) (width : ∀ i j, -D≤(w i-w j).re ∧ (w i-w j).re≤D) :
    (∀ m, Tendsto (fun k => traceWord ν β m k n w) atTop
        (𝓝 (Wick.word (fun z t => quadrature ν β (z-t) m) n w))) ∧
    Tendsto (fun m => Wick.word (fun z t => quadrature ν β (z-t) m) n w) atTop
      (𝓝 (Wick.word (fun z t => covariance ν β (z-t)) n w)) := by
  refine ⟨fun m => occupation_to_grid ν β hβ m n w,?_⟩
  exact Wick.ordered_tendsto _ _ n w (fun i j _ => quadrature_reverse ν β D _ hD
    (width i j).1 (width i j).2 support integ)

/-- Forward thermal words only need finite thermal mass. Coincident slots are allowed. -/
theorem forward_reservoir_word (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) (hβ : 0<β)
    (support : ∀ᵐ u ∂ν, 0<u) (n : ℕ) (w : Fin n → ℂ)
    (strip : ∀ i j, i<j → 0≤(w i-w j).re ∧ (w i-w j).re≤β) :
    (∀ m, Tendsto (fun k => traceWord ν β m k n w) atTop
        (𝓝 (Wick.word (fun z t => quadrature ν β (z-t) m) n w))) ∧
    Tendsto (fun m => Wick.word (fun z t => quadrature ν β (z-t) m) n w) atTop
      (𝓝 (Wick.word (fun z t => covariance ν β (z-t)) n w)) :=
  ⟨fun m => occupation_to_grid ν β hβ m n w,
    Wick.ordered_tendsto _ _ n w (fun i j ord => quadrature_forward ν β _
        (strip i j ord).1 (strip i j ord).2 support)⟩

end
end MemoryProofs.GridBath

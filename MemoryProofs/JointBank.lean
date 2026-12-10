import MemoryProofs.JointWords
import MemoryProofs.ReverseWords

namespace MemoryProofs.JointBank
open Filter Finset MeasureTheory MemoryProofs.Modes MemoryProofs.TensorReservoir MemoryProofs.GridBath MemoryProofs.WickLists
open MemoryProofs.PinnedWick MemoryProofs.ContourLimit MemoryProofs.ThermalSpectrum MemoryProofs.SpectralQuadrature
open scoped Topology BigOperators
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]
variable (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]

theorem normalized_bound {β v : ℝ} (hb : 0<β) (hv : 0≤v) (m : ℕ) {k : ℕ} (hk : 0<k)
    (pin : J × ℂ) (p n : ℕ) (w : Fin n → J × ℂ)
    (cap : ∀ j (i l : Fin (letters (listWord pin p n w) j).length), i<l →
      let t := times id (listWord pin p n w) j
      (quadrature (μ j) β (((t i).re:ℂ)-((t l).re:ℂ)) m).re≤v) :
    ‖normalizedTensor μ β id m k (listWord pin p n w)‖≤pinned (Wick.equalLabel v) pin.1 p n (Prod.fst ∘ w) := by
  rw [← major_product v pin p n w,normalizedTensor,norm_prod]
  apply prod_le_prod (fun _ _ => norm_nonneg _); intro j _
  exact JointWords.finite_bound (μ j) hb hv m hk _ _ (cap j)

/-- All filtered subwords keep their own time ordering. Cutoffs may be
removed at any independent rates for every finite number of field labels. -/
theorem physical {β : ℝ} (hb : 0<β) (pos : ∀ j, ∀ᵐ ω ∂μ j, 0<ω) (w : List (J × ℂ))
    (ok : ∀ j (i l : Fin (letters w j).length), i<l →
      JointWords.Admissible (μ j) β ((times id w j i)-(times id w j l)).re)
    (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => normalizedTensor μ β id (m i) (k i) w) atTop (𝓝 (eval (independent (kernel μ β id)) w)) := by
  rw [split_kernels]; apply tendsto_finset_prod; intro j _
  exact JointWords.physical (μ j) hb (pos j) _ _ (ok j) m k hm hk

omit [Fintype J] in
theorem forward_times {β : ℝ} {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ)
    (ord : Antitone s) (range : ∀ i, s i∈Set.Icc 0 β) :
    let z := ForwardGibbs.slots w s
    ∀ j (i l : Fin (letters z j).length), i<l →
      0≤((times id z j i)-(times id z j l)).re ∧ ((times id z j i)-(times id z j l)).re≤β := by
  let z := ForwardGibbs.slots w s
  have sorted : z.Pairwise (fun (x y : J × ℂ) => y.2.re≤x.2.re) :=
    List.pairwise_ofFn.mpr (fun i j h => ord h.le)
  have ran (p : J × ℂ) (mem : p∈z) : p.2.re∈Set.Icc 0 β := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem; exact range i
  dsimp only
  intro j i l h
  have filtered : (letters z j).Pairwise (fun (x y : J × ℂ) => y.2.re≤x.2.re) := sorted.filter _
  have key := List.pairwise_iff_get.mp filtered i l h
  have bounds (i : Fin (letters z j).length) := ran _ (List.mem_of_mem_filter (List.get_mem _ i))
  change 0≤((letters z j).get i).2.re-((letters z j).get l).2.re ∧ _
  exact ⟨sub_nonneg.mpr key,by change ((letters z j).get i).2.re-((letters z j).get l).2.re≤β; linarith [(bounds i).2,(bounds l).1]⟩

omit [Fintype J] in
theorem reverse_times {β : ℝ} {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ)
    (range : ∀ i, s i∈Set.Icc 0 β) :
    let z := ReverseWords.slots w s
    ∀ j (i l : Fin (letters z j).length), i<l →
      (-β)≤((times id z j i)-(times id z j l)).re ∧ ((times id z j i)-(times id z j l)).re≤β := by
  let z := ReverseWords.slots w s
  have ran (p : J × ℂ) (mem : p∈z) : p.2.re∈Set.Icc (-β) 0 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem; exact ⟨neg_le_neg (range i).2,neg_nonpos.mpr (range i).1⟩
  dsimp only
  intro j i l _
  have bounds (i : Fin (letters z j).length) := ran _ (List.mem_of_mem_filter (List.get_mem _ i))
  change (-β)≤((letters z j).get i).2.re-((letters z j).get l).2.re ∧
    ((letters z j).get i).2.re-((letters z j).get l).2.re≤β
  constructor <;> linarith [(bounds i).1,(bounds i).2,(bounds l).1,(bounds l).2]

theorem forward_bound {β v : ℝ} (hb : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v)
    (j₀ : J) (m : ℕ) {k : ℕ} (hk : 0<k) (n : ℕ) (w : Fin n → J) (s : Fin n → ℝ)
    (ord : Antitone s) (range : ∀ i, s i∈Set.Icc 0 β) :
    ‖normalizedTensor μ β id m k (ForwardGibbs.slots w s)‖≤Wick.word (Wick.equalLabel v) n w := by
  let u := fun i => (w i,(s i:ℂ))
  have cond := forward_times w s ord range
  apply normalized_bound μ hb hv m hk (j₀,0) 0 n u
  intro j i l h
  obtain ⟨lo,hi⟩ := cond j i l h
  exact (Complex.re_le_norm _).trans ((mesh_forward_bound (μ j) β _ (by simpa [listWord,u,ForwardGibbs.slots] using lo)
    (by simpa [listWord,u,ForwardGibbs.slots] using hi) m).trans (mass j))

theorem reverse_bound {β v : ℝ} (b : ReverseWords.Bath μ β v) (j₀ : J) (m : ℕ) {k : ℕ} (hk : 0<k)
    (n : ℕ) (w : Fin n → J) (s : Fin n → ℝ) (range : ∀ i, s i∈Set.Icc 0 β) :
    ‖normalizedTensor μ β id m k (ReverseWords.slots w s)‖≤Wick.word (Wick.equalLabel v) n w := by
  let u := fun i => (w i,-(s i:ℂ))
  have cond := reverse_times w s range
  apply normalized_bound μ b.beta b.nonneg m hk (j₀,0) 0 n u
  intro j i l h
  obtain ⟨lo,hi⟩ := cond j i l h
  exact (Complex.re_le_norm _).trans ((mesh_reverse_bound (μ j) β β _ b.beta.le
    (by simpa [listWord,u,ReverseWords.slots] using lo) (by simpa [listWord,u,ReverseWords.slots] using hi)
    (b.support j) (b.integrable j) m).trans (b.mass j))

end
end MemoryProofs.JointBank

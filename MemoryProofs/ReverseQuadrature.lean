import MemoryProofs.ReverseGibbs

namespace MemoryProofs.ReverseQuadrature
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.LabelledDyson MemoryProofs.BranchExpansion
open MemoryProofs.ReverseWords MemoryProofs.ReverseGibbs MemoryProofs.ContourLimit MemoryProofs.OrderedIntegrals
open MemoryProofs.ThermalSpectrum MemoryProofs.SpectralQuadrature
open MemoryProofs.GibbsQuadrature (mesh continuum)
open scoped Matrix.L2OpNorm BigOperators Topology
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

def value (K Q : Mat S) (A : J → Mat S) (C : J → ℂ → ℂ → ℂ) (β : ℝ) {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ) :=
  spin K Q A β w s*WickLists.eval (independent C) (slots w s)

variable (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ)

omit [Fintype J] [DecidableEq J] in
private theorem spin_continuous (β : ℝ) (n : ℕ) (w : Fin n → J) : Continuous (spin K Q A β w) := by
  let test := (ContourIntegrals.traceMap (I := S)).comp (ContinuousLinearMap.mul ℝ _ Q) |>.comp
    (ContinuousLinearMap.mul ℝ _ (Dyson.prop K β))
  have each (i : Fin n) : Continuous (fun s : Fin n → ℝ => ReverseSpin.letter K (A (w i)) (s i)) :=
    (((Dyson.prop_cont (-K)).comp (continuous_apply i)).mul continuous_const).mul ((Dyson.prop_cont K).comp (continuous_apply i))
  exact test.continuous.comp (finite_product n _ each)

variable [∀ j, IsFiniteMeasure (μ j)]

private theorem wick_cont {X L : Type*} [TopologicalSpace X] (C : X → L → L → ℂ)
    (h : ∀ i j, Continuous (fun x => C x i j)) : ∀ n (w : Fin n → L), Continuous (fun x => Wick.word (C x) n w)
  | 0,_ => continuous_const
  | 1,_ => continuous_const
  | n+2,w => by simp only [Wick.word]; apply continuous_finset_sum; intro j _; exact (h ..).mul (wick_cont C h n _)

omit [Fintype J] in
theorem mesh_continuous (β : ℝ) (m n : ℕ) (w : Fin n → J) : Continuous (value K Q A (mesh μ β m) β w) := by
  unfold value slots; simp only [WickLists.eval_ofFn]
  apply (spin_continuous K Q A β n w).mul
  let p := fun (s : Fin n → ℝ) (i : Fin n) => (w i,-(s i:ℂ))
  let C := fun (s : Fin n → ℝ) i j => independent (mesh μ β m) (p s i) (p s j)
  have e (s : Fin n → ℝ) : Wick.word (C s) n id=Wick.word (independent (mesh μ β m)) n (p s) :=
    Wick.naturality _ (p s) n id
  change Continuous (fun s => Wick.word _ n (p s)); simp_rw [← e]
  apply wick_cont; intro i j
  by_cases h : w i=w j
  · simp only [C,p,independent,h,if_true,mesh,TensorReservoir.mesh,id_eq]
    have kern : Continuous (fun z => quadrature (μ (w j)) β z m) := by
      simp_rw [finite_cells]; apply continuous_finset_sum; intro i hi
      unfold ThermalSpectrum.kernel; fun_prop
    exact kern.comp (by fun_prop)
  · simp only [C,p,independent,if_neg h]; exact continuous_const

theorem word_limits {β v : ℝ} (b : Bath μ β v) (n : ℕ) (w : Fin n → J) (s : Fin n → ℝ) (ordered : Ordered β s) :
    (∀ m, Tendsto (fun k => sample K Q A μ β m k w s) atTop (𝓝 (value K Q A (mesh μ β m) β w s))) ∧
      Tendsto (fun m => value K Q A (mesh μ β m) β w s) atTop (𝓝 (value K Q A (continuum μ β) β w s)) := by
  constructor
  · intro m; exact tendsto_const_nhds.mul (TensorReservoir.tensor_word_limit μ β id b.beta m (slots w s))
  · unfold value slots; simp only [WickLists.eval_ofFn]
    apply tendsto_const_nhds.mul
    apply Wick.ordered_tendsto; intro i j hij
    by_cases h : w i=w j
    · simp only [independent,h,if_true,mesh,TensorReservoir.mesh,continuum,TensorReservoir.kernel,id_eq]
      apply quadrature_reverse _ β β _ b.beta.le
      · simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re]; linarith [(ordered.2 i).2,(ordered.2 j).1]
      · simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re]; linarith [(ordered.2 j).2,(ordered.2 i).1]
      · exact b.support _
      · exact b.integrable _
    · simp [independent,h]

theorem integral_limits {H V : Mat S} {β d a v : ℝ} (b : Bath μ β v) (c : Control H V Q A β d a)
    (j₀ : J) (n : ℕ) (w : Fin n → J) :
    (∀ m, Tendsto (fun k => coefficient (H+V) Q A μ β b.beta.le m k n w)
      atTop (𝓝 (simplex n (value (H+V) Q A (mesh μ β m) β w) β))) ∧
    Tendsto (fun m => simplex n (value (H+V) Q A (mesh μ β m) β w) β) atTop
      (𝓝 (simplex n (value (H+V) Q A (continuum μ β) β w) β)) := by
  let M := prefactor Q d β*a^n*Wick.word (Wick.equalLabel v) n w
  have cap (m k : ℕ) s (h : Ordered β s) : ‖sample (H+V) Q A μ β m k w s‖≤M :=
    sample_bound μ b c j₀ m k n w s h.1 h.2
  have z : Ordered β (fun _ : Fin n => (0:ℝ)) := ⟨fun _ _ _ => le_rfl,fun _ => ⟨le_rfl,b.beta.le⟩⟩
  have pos : 0≤M := (norm_nonneg _).trans (cap 0 0 _ z)
  have atWord := word_limits (H+V) Q A μ b n w
  constructor
  · intro m; simp_rw [scalar_integral]
    exact limit n _ _ b.beta.le pos (fun k => sample_continuous (H+V) Q A μ β m k n w) (cap m)
      (fun s h => (atWord s h).1 m)
  · apply limit n _ _ b.beta.le pos (fun m => mesh_continuous (H+V) Q A μ β m n w) _ (fun s h => (atWord s h).2)
    intro m s h; exact le_of_tendsto ((atWord s h).1 m).norm (Eventually.of_forall (fun k => cap m k s h))

end
end MemoryProofs.ReverseQuadrature

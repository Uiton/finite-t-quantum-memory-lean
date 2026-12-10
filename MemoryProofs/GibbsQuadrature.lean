import MemoryProofs.OrderedIntegrals
import MemoryProofs.ForwardGibbs

namespace MemoryProofs.GibbsQuadrature
open Finset Matrix Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.LabelledDyson MemoryProofs.BranchExpansion
open MemoryProofs.ContourIntegrals MemoryProofs.ForwardSamples MemoryProofs.OrderedIntegrals MemoryProofs.ForwardGibbs
open MemoryProofs.ThermalSpectrum MemoryProofs.SpectralQuadrature MemoryProofs.ContourLimit
open scoped Matrix.L2OpNorm BigOperators Topology
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

private theorem cont_prod {X E : Type*} [TopologicalSpace X] [NormedRing E] : ∀ n (F : Fin n → X → E),
    (∀ i, Continuous (F i)) → Continuous (fun x => (List.ofFn (fun i => F i x)).prod)
  | 0,F,h => by simp only [List.ofFn_zero,List.prod_nil]; exact continuous_const
  | n+1,F,h => by
    simp only [List.ofFn_succ,List.prod_cons]
    exact (h 0).mul (cont_prod n (fun i => F i.succ) (fun i => h i.succ))

def value (K : Mat S) (A : J → Mat S) (C : J → ℂ → ℂ → ℂ) (β : ℝ) {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ) :=
  spin K A β w s * WickLists.eval (independent C) (slots w s)

def mesh (μ : J → Measure ℝ) (β : ℝ) (m : ℕ) := TensorReservoir.mesh μ β id m
def continuum (μ : J → Measure ℝ) (β : ℝ) := TensorReservoir.kernel μ β id

variable (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ)

theorem scalar_integral (β : ℝ) (hp : 0≤β) (m k n : ℕ) (w : Fin n → J) :
    PhysicalBank.rawFactor J β m*((expansion K A μ β hp m k).term ⟨n,w⟩).trace =
      simplex n (sample K A μ β m k w) β := by
  let U := base (J := J) K m k
  let V := translated ((-1:ℂ) • U) (fun j => (-1:ℂ) • coupling A μ β m k j)
  let test := (PhysicalBank.rawFactor J β m • (traceMap (I := S × PhysicalBank.Config J m k))).comp
    (ContinuousLinearMap.mul ℝ _ (Dyson.prop ((-1:ℂ) • U) β))
  have eq := tested V (translated_cont _ _) n w β test
  apply eq.trans
  apply congrArg (fun f => simplex n f β)
  exact funext (sample_eq K A μ β m k n w)

theorem sample_continuous (β : ℝ) (m k n : ℕ) (w : Fin n → J) :
    Continuous (sample K A μ β m k w) := by
  let U := base (J := J) K m k
  let V := translated ((-1:ℂ) • U) (fun j => (-1:ℂ) • coupling A μ β m k j)
  let f : Mat (S × PhysicalBank.Config J m k) →L[ℝ] ℂ := (PhysicalBank.rawFactor J β m • traceMap).comp
    (ContinuousLinearMap.mul ℝ _ (Dyson.prop ((-1:ℂ) • U) β))
  rw [← show (fun s => f (List.ofFn (fun i => V (w i) (s i))).prod)=sample K A μ β m k w from
    funext (sample_eq K A μ β m k n w)]
  exact f.continuous.comp (cont_prod n _ (fun i => (translated_cont _ _ (w i)).comp (continuous_apply i)))

omit [Fintype J] [DecidableEq J] in
private theorem spin_continuous (β : ℝ) (n : ℕ) (w : Fin n → J) : Continuous (spin K A β w) := by
  let f := (traceMap (I := S)).comp (ContinuousLinearMap.mul ℝ _ (drift K β))
  have d : Continuous (drift K) := by
    rw [show drift K=Dyson.prop ((-1:ℂ) • K) by funext t; rw [scaled_prop,mul_neg_one]; rfl]
    exact Dyson.prop_cont _
  have a (i : Fin n) : Continuous (fun s : Fin n → ℝ => rotated K (-(A (w i))) (s i)) :=
    ((d.comp (continuous_apply i).neg).mul continuous_const).mul (d.comp (continuous_apply i))
  exact f.continuous.comp (cont_prod n (fun i (s : Fin n → ℝ) => rotated K (-(A (w i))) (s i)) a)

variable [∀ j, IsFiniteMeasure (μ j)]

omit [Fintype J] [DecidableEq J] in
private theorem kernel_cont (β : ℝ) (m : ℕ) (j : J) : Continuous (fun z => quadrature (μ j) β z m) := by
  simp_rw [finite_cells]; apply continuous_finset_sum; intro i hi
  unfold ThermalSpectrum.kernel
  fun_prop

private theorem word_continuous {X L : Type*} [TopologicalSpace X] (C : X → L → L → ℂ)
    (h : ∀ a b, Continuous (fun x => C x a b)) : ∀ n (w : Fin n → L), Continuous (fun x => Wick.word (C x) n w)
  | 0,w => continuous_const
  | 1,w => continuous_const
  | n+2,w => by simp only [Wick.word]; apply continuous_finset_sum; intro j _; exact (h ..).mul (word_continuous C h n _)

omit [Fintype J] in
theorem mesh_continuous (β : ℝ) (m n : ℕ) (w : Fin n → J) : Continuous (value K A (mesh μ β m) β w) := by
  unfold value slots; simp only [WickLists.eval_ofFn]
  apply (spin_continuous K A β n w).mul
  let p := fun (s : Fin n → ℝ) (i : Fin n) => (w i,(s i:ℂ))
  let C := fun (s : Fin n → ℝ) i j => independent (mesh μ β m) (p s i) (p s j)
  have e (s : Fin n → ℝ) : Wick.word (C s) n id=Wick.word (independent (mesh μ β m)) n (p s) :=
    Wick.naturality _ (p s) n id
  change Continuous (fun s => Wick.word _ n (p s)); simp_rw [← e]
  apply word_continuous; intro i j
  by_cases h : w i=w j
  · simp only [C,p,independent,h,if_true,mesh,TensorReservoir.mesh,id_eq]
    exact (kernel_cont μ β m (w j)).comp (by fun_prop)
  · simp only [C,p,independent,if_neg h]; exact continuous_const

theorem word_limits {β : ℝ} (hp : 0<β) (support : ∀ j, ∀ᵐ u ∂μ j, 0<u)
    (n : ℕ) (w : Fin n → J) (s : Fin n → ℝ) (ordered : Ordered β s) :
    (∀ m, Tendsto (fun k => sample K A μ β m k w s) atTop (𝓝 (value K A (mesh μ β m) β w s))) ∧
      Tendsto (fun m => value K A (mesh μ β m) β w s) atTop (𝓝 (value K A (continuum μ β) β w s)) := by
  constructor
  · intro m
    exact tendsto_const_nhds.mul (TensorReservoir.tensor_word_limit μ β id hp m (slots w s))
  · unfold value slots; simp only [WickLists.eval_ofFn]
    apply tendsto_const_nhds.mul
    apply Wick.ordered_tendsto; intro i j hij
    by_cases h : w i=w j
    · simp only [independent,h,if_true,mesh,TensorReservoir.mesh,continuum,TensorReservoir.kernel,id_eq]
      apply quadrature_forward
      · simpa using sub_nonneg.mpr (ordered.1 hij.le)
      · simpa using (show s i-s j≤β by linarith [(ordered.2 i).2,(ordered.2 j).1])
      · exact support _
    · simp [independent,h]

theorem integral_limits (hk : K.IsHermitian) {β v δ g : ℝ} (hp : 0<β) (hv : 0≤v)
    (mass : ∀ j, (μ j).real Set.univ≤v) (support : ∀ j, ∀ᵐ u ∂μ j, 0<u)
    (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (size : ∀ j, ‖A j‖≤g) (j₀ : J) (n : ℕ) (w : Fin n → J) :
    (∀ m, Tendsto (fun k => PhysicalBank.rawFactor J β m*((expansion K A μ β hp.le m k).term ⟨n,w⟩).trace)
      atTop (𝓝 (simplex n (value K A (mesh μ β m) β w) β))) ∧
    Tendsto (fun m => simplex n (value K A (mesh μ β m) β w) β) atTop (𝓝 (simplex n (value K A (continuum μ β) β w) β)) := by
  let C := Fintype.card S*Real.exp (β*δ)*g^n*Wick.word (Wick.equalLabel v) n w
  have b (m k : ℕ) s (h : Ordered β s) : ‖sample K A μ β m k w s‖≤C :=
    sample_bound K hk A μ hp hv mass floor hg size j₀ m k n w s h.1 h.2
  have z : Ordered β (fun _ : Fin n => (0:ℝ)) := ⟨fun _ _ _ => le_rfl,fun _ => ⟨le_rfl,hp.le⟩⟩
  have pos : 0≤C := (norm_nonneg _).trans (b 0 0 _ z)
  have lim := word_limits K A μ hp support n w
  constructor
  · intro m; simp_rw [scalar_integral K A μ]
    exact limit n _ _ hp.le pos (fun k => sample_continuous K A μ β m k n w) (b m) (fun s h => (lim s h).1 m)
  · apply limit n _ _ hp.le pos (fun m => mesh_continuous K A μ β m n w) _ (fun s h => (lim s h).2)
    intro m s h; exact le_of_tendsto ((lim s h).1 m).norm (Eventually.of_forall (fun k => b m k s h))

end
end MemoryProofs.GibbsQuadrature

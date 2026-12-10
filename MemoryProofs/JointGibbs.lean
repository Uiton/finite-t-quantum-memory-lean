import MemoryProofs.NormalizedSeries

namespace MemoryProofs.JointGibbs
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.OrderedIntegrals
open MemoryProofs.NormalizedSeries MemoryProofs.TensorReservoir
open MemoryProofs.GibbsQuadrature (continuum)
open scoped BigOperators Topology Matrix.L2OpNorm
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

theorem net {X : Type*} [TopologicalSpace X] (f : ℕ → ℕ → X) (x : X)
    (all : ∀ (m k : ℕ → ℕ), Tendsto m atTop atTop → Tendsto k atTop atTop → Tendsto (fun i => f (m i) (k i)) atTop (𝓝 x)) :
    Tendsto (fun p : ℕ × ℕ => f p.1 p.2) atTop (𝓝 x) := by
  apply tendsto_iff_seq_tendsto.mpr; intro u hu
  rw [← prod_atTop_atTop_eq] at hu
  exact all _ _ (tendsto_fst.comp hu) (tendsto_snd.comp hu)

theorem forward_controls (K : Mat S) (hk : K.IsHermitian) (A : J → Mat S) (μ : J → Measure ℝ)
    [∀ j, IsFiniteMeasure (μ j)] {β v δ g : ℝ} (hp : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v)
    (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (field : ∀ j, ‖A j‖≤g) (j₀ : J) (m k : ℕ) :
    (∀ n w, Continuous (forward K A μ β m (k+1) n w)) ∧
    Bound β (Fintype.card S*Real.exp (β*δ)) g v (forward K A μ β m (k+1)) := by
  constructor
  · intro n w
    rw [← show (fun s => ForwardGibbs.sample K A μ β m (k+1) w s/freeFraction J β m (k+1))=forward K A μ β m (k+1) n w
      from funext (divide_forward K A μ hp m (k+1) n w)]
    exact (GibbsQuadrature.sample_continuous K A μ β m (k+1) n w).div_const _
  · intro n w s ordered
    have sf := ForwardSamples.spin_word K hk floor (fun j => -(A j)) hg (fun j => by simpa only [norm_neg] using field j)
      n w s β hp.le ordered.1 ordered.2
    have st := (OrderedVolume.trace_bound _).trans (mul_le_mul_of_nonneg_left sf (Nat.cast_nonneg _))
    have b := JointBank.forward_bound μ hp hv mass j₀ m (Nat.succ_pos k) n w s ordered.1 ordered.2
    change ‖ForwardGibbs.spin K A β w s*normalizedTensor μ β id m (k+1) (ForwardGibbs.slots w s)‖≤_
    rw [norm_mul]; exact (mul_le_mul st b (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem reverse_controls {H V Q : Mat S} {A : J → Mat S} (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β d a v : ℝ} (b : ReverseWords.Bath μ β v) (c : ReverseWords.Control H V Q A β d a) (j₀ : J) (m k : ℕ) :
    (∀ n w, Continuous (reverse (H+V) Q A μ β m (k+1) n w)) ∧
    Bound β (ReverseWords.prefactor Q d β) a v (reverse (H+V) Q A μ β m (k+1)) := by
  constructor
  · intro n w
    rw [← show (fun s => ReverseWords.sample (H+V) Q A μ β m (k+1) w s/freeFraction J β m (k+1))=reverse (H+V) Q A μ β m (k+1) n w
      from funext (divide_reverse (H+V) Q A μ b.beta m (k+1) n w)]
    exact (ReverseGibbs.sample_continuous (H+V) Q A μ β m (k+1) n w).div_const _
  · intro n w s ordered
    have spin := ReverseWords.spin_bound c b.beta.le w s ordered.1 ordered.2
    have env := JointBank.reverse_bound μ b j₀ m (Nat.succ_pos k) n w s ordered.2
    change ‖ReverseWords.spin (H+V) Q A β w s*normalizedTensor μ β id m (k+1) (ReverseWords.slots w s)‖≤_
    rw [norm_mul]
    exact mul_le_mul spin env (norm_nonneg _) (mul_nonneg (ReverseWords.prefactor_nonneg Q c.positive d β) (pow_nonneg c.activity n))

/-- The forward relative partition converges on the product of the two cutoff
filters. The Gaussian upper bound already holds in every positive number box. -/
theorem partition (K : Mat S) (hk : K.IsHermitian) (A : J → Mat S) (μ : J → Measure ℝ)
    [∀ j, IsFiniteMeasure (μ j)] {β v δ g : ℝ} (hp : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v)
    (support : ∀ j, ∀ᵐ ω ∂μ j, 0<ω) (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g)
    (field : ∀ j, ‖A j‖≤g) (j₀ : J) :
    (∀ m k, ‖GibbsExhaustion.relative K A μ β m (k+1)‖≤
      (Fintype.card S*Real.exp (β*δ))*Real.exp ((Fintype.card J*v)*(β*g)^2/2)) ∧
    Tendsto (fun p : ℕ × ℕ => GibbsExhaustion.relative K A μ β p.1 (p.2+1)) atTop
      (𝓝 (GibbsExhaustion.series K A (continuum μ β) β)) := by
  have controls := forward_controls K hk A μ hp hv mass floor hg field j₀
  refine ⟨fun m k => ?_,net (fun m k => GibbsExhaustion.relative K A μ β m (k+1)) _ ?_⟩
  · rw [relative_forward K A μ hp]
    exact upper hp.le (controls m k).1 (controls m k).2
  · intro m k hm hk'
    simp_rw [relative_forward K A μ hp]
    apply converge (fun i => forward K A μ β (m i) (k i+1))
      (fun _ w s => GibbsQuadrature.value K A (continuum μ β) β w s) hp.le
      (fun i => (controls (m i) (k i)).1) (fun i => (controls (m i) (k i)).2)
    intro n w s ordered
    apply tendsto_const_nhds.mul
    apply JointBank.physical μ hp support _ _ m _ hm ((tendsto_add_atTop_nat 1).comp hk')
    intro j i l h; exact Or.inl (JointBank.forward_times w s ordered.1 ordered.2 j i l h)

/-- Joint limit for the positive imaginary-time trace with a clean spin weight. -/
theorem clean_trace {H V Q : Mat S} {A : J → Mat S} (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β d a v : ℝ} (b : ReverseWords.Bath μ β v) (c : ReverseWords.Control H V Q A β d a) (j₀ : J) :
    (∀ m k, ‖ReverseExhaustion.relative (H+V) Q A μ β m (k+1)‖≤
      ReverseWords.prefactor Q d β*Real.exp ((Fintype.card J*v)*(β*a)^2/2)) ∧
    Tendsto (fun p : ℕ × ℕ => ReverseExhaustion.relative (H+V) Q A μ β p.1 (p.2+1)) atTop
      (𝓝 (ReverseExhaustion.series (H+V) Q A (continuum μ β) β)) := by
  have controls := reverse_controls μ b c j₀
  refine ⟨fun m k => ?_,net (fun m k => ReverseExhaustion.relative (H+V) Q A μ β m (k+1)) _ ?_⟩
  · rw [relative_reverse (H+V) Q A μ b.beta]
    exact upper b.beta.le (controls m k).1 (controls m k).2
  · intro m k hm hk
    simp_rw [relative_reverse (H+V) Q A μ b.beta]
    apply converge (fun i => reverse (H+V) Q A μ β (m i) (k i+1))
      (fun _ w s => ReverseQuadrature.value (H+V) Q A (continuum μ β) β w s) b.beta.le
      (fun i => (controls (m i) (k i)).1) (fun i => (controls (m i) (k i)).2)
    intro n w s ordered
    apply tendsto_const_nhds.mul
    apply JointBank.physical μ b.beta b.support _ _ m _ hm ((tendsto_add_atTop_nat 1).comp hk)
    intro j i l h
    have r := JointBank.reverse_times w s ordered.2 j i l h
    exact Or.inr ⟨β,b.beta.le,r.1,r.2,b.integrable j⟩

end
end MemoryProofs.JointGibbs

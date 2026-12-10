import MemoryProofs.EntireWeights

namespace MemoryProofs.ThermalTests
open Matrix MeasureTheory Finset Filter MemoryProofs.Thermal MemoryProofs.TensorReservoir MemoryProofs.Modes
open MemoryProofs.OrderedIntegrals MemoryProofs.WickLists MemoryProofs.ContourLimit MemoryProofs.EntireWeights
open scoped BigOperators Topology Matrix.L2OpNorm Kronecker
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

abbrev Cut := ℕ × ℕ
abbrev Box (J : Type*) [Fintype J] (d : Cut) := PhysicalBank.Config J d.1 (d.2+1)
abbrev Word (J : Type*) := List (J × ℂ)
abbrev Family (S J : Type*) [Fintype J] := (d : Cut) → Mat (S × Box J d)
abbrev Value (S J : Type*) := Mat S → Word J → ℂ

def strip (β : ℝ) (w : Word J) := w.Pairwise (fun x y => y.2.re≤x.2.re) ∧ ∀ x∈w, x.2.re∈Set.Icc 0 β
def evalBox (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (X : Mat S) (w : Word J) (R : Mat (S × Box J d)) :=
  let F := ReverseWords.bathHeat J β d.1 (d.2+1)
  ((X ⊗ₖ (F*PhysicalBank.product μ β d.1 (d.2+1) w))*R).trace/F.trace

def evalMap (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (X : Mat S) (w : Word J) :
    Mat (S × Box J d) →L[ℝ] ℂ :=
  let F := ReverseWords.bathHeat J β d.1 (d.2+1)
  (F.trace⁻¹ • ContourIntegrals.traceMap).comp
    (ContinuousLinearMap.mul ℝ _ (X ⊗ₖ (F*PhysicalBank.product μ β d.1 (d.2+1) w)))

theorem evalMap_apply (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (X : Mat S) (w : Word J) (R : Mat (S × Box J d)) :
    evalMap μ β d X w R=evalBox μ β d X w R := by
  simp only [evalMap,evalBox,div_eq_inv_mul]; rfl

omit [DecidableEq S] in
theorem insert (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (X Y : Mat S) (w u : Word J) (R : Mat (S × Box J d)) :
    evalBox μ β d X w ((Y ⊗ₖ PhysicalBank.product μ β d.1 (d.2+1) u)*R)=evalBox μ β d (X*Y) (w++u) R := by
  simp only [evalBox]; rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_assoc]
  simp [PhysicalBank.product]

/-- A finite matrix family, its continuum coefficient for every spin and
bath test, and factorial estimates for any prescribed external-field scale. -/
structure Tracks (μ : J → Measure ℝ) (β : ℝ) (allowed : Word J → Prop) (R : Family S J) (v : Value S J) : Prop where
  bound : ∀ a : ℝ, 0<a → ∃ C : ℝ, 0≤C ∧ ∀ d X w, allowed w →
    ‖evalBox μ β d X w (R d)‖≤‖X‖*C*weight a w.length
  converges : ∀ X w, allowed w → Tendsto (fun d => evalBox μ β d X w (R d)) atTop (𝓝 (v X w))

omit [Fintype J] in
theorem strip_pairs {β : ℝ} {w : Word J} (h : strip β w) (j : J) (i l : Fin (letters w j).length) (ord : i<l) :
    let z := times id w j
    0≤(z i-z l).re ∧ (z i-z l).re≤β := by
  have sorted := List.pairwise_iff_get.mp (h.1.filter _) i l ord
  have ran (u : Fin (letters w j).length) := h.2 _ (List.mem_of_mem_filter (List.get_mem _ u))
  change 0≤((letters w j).get i).2.re-((letters w j).get l).2.re ∧ _
  exact ⟨sub_nonneg.mpr sorted,by change ((letters w j).get i).2.re-((letters w j).get l).2.re≤β; linarith [(ran i).2,(ran l).1]⟩

theorem free_bound (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] {β v : ℝ} (hp : 0<β) (hv : 0≤v)
    (mass : ∀ j, (μ j).real Set.univ≤v) (j₀ : J) (d : Cut) (w : Word J) (ok : strip β w) :
    ‖normalizedTensor μ β id d.1 (d.2+1) w‖≤Wick.moment v w.length := by
  have wordEq : listWord (j₀,(0:ℂ)) 0 w.length w.get=w := by simp [listWord]
  have bd := JointBank.normalized_bound μ hp hv d.1 (Nat.succ_pos d.2) (j₀,0) 0 w.length w.get
  rw [wordEq] at bd
  apply (bd ?_).trans
  · apply ReservoirSeries.word_bound _ _ hv
    · intro i l _; unfold Wick.equalLabel; split_ifs <;> first | exact le_rfl | exact hv
    · intro a b; unfold Wick.equalLabel; split_ifs <;> first | exact le_rfl | exact hv
  · intro j i l ord
    have s := strip_pairs ok j i l ord
    exact (Complex.re_le_norm _).trans ((SpectralQuadrature.mesh_forward_bound (μ j) β _ (by simpa using s.1)
      (by simpa using s.2) d.1).trans (mass j))

def vacuum (μ : J → Measure ℝ) (β : ℝ) : Value S J := fun X w =>
  X.trace*eval (independent (kernel μ β id)) w

theorem identity (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] {β v : ℝ} (hp : 0<β) (hv : 0≤v)
    (mass : ∀ j, (μ j).real Set.univ≤v) (pos : ∀ j, ∀ᵐ ω ∂μ j, 0<ω) (j₀ : J) :
    Tracks μ β (strip β) (fun _ => 1) (vacuum (S := S) μ β) := by
  have e (d : Cut) (X : Mat S) (w : Word J) : evalBox μ β d X w 1=X.trace*normalizedTensor μ β id d.1 (d.2+1) w := by
    rw [evalBox,Matrix.mul_one,Matrix.trace_kronecker,mul_div_assoc,← PhysicalBank.normalized]; rfl
  constructor
  · intro a ha; refine ⟨(Fintype.card S)*Real.exp (v*(a⁻¹)^2/2),by positivity,?_⟩
    intro d X w ok; rw [e,norm_mul]
    exact (mul_le_mul (OrderedVolume.trace_bound X) ((free_bound μ hp hv mass j₀ d w ok).trans
      (gaussian hv ha _)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · intro X w ok
    simp_rw [e]
    apply JointGibbs.net (fun m k => X.trace*normalizedTensor μ β id m (k+1) w)
    intro m k hm hk; apply tendsto_const_nhds.mul
    exact JointBank.physical μ hp pos w (fun j i l h => Or.inl (strip_pairs ok j i l h)) m _
      hm ((tendsto_add_atTop_nat 1).comp hk)

end
end MemoryProofs.ThermalTests

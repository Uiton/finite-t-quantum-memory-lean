import MemoryProofs.NativeCNOTCollar
import MemoryProofs.NativeWorkSum

namespace MemoryProofs.NativeStripSamples
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.DrivenContour
open MemoryProofs.ProtocolMoments MemoryProofs.LabelledDyson MemoryProofs.Dyson
open MemoryProofs.BranchExpansion MemoryProofs.OrderedIntegrals MemoryProofs.MomentEstimates
open MemoryProofs.WorkSamples
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option maxHeartbeats 1800000
variable {I A F C : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F] [Fintype C]
local instance : NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

def heatLetters {J : Type*} (H : Mat I) (L : J → Mat I) :=
  translated ((-1:ℂ) • H) (fun j => (-1:ℂ) • L j)

def sample (P : Chip I (A ⊕ F) C) (O : Mat I) (β T : ℝ) (w : Strip A F)
    (a : Fin w.1.1 → ℝ) (b : Fin w.2.1 → ℝ) : ℂ :=
  (prop ((-1:ℂ) • longFree P) (β-T) *
    letters (heatLetters (longFree P) (fun j => P.perturbation (.inr j))) w.1 a *
    (prop ((-1:ℂ) • P.free) T * letters (heatLetters P.free P.perturbation) w.2 b) * O).trace

private theorem integrate_trace {J : Type*} [Fintype J] (K : J → ℝ → Mat I)
    (hc : ∀ j, Continuous (K j)) (w : History J) (t : ℝ) (L R : Mat I) :
    (L * term K w.1 w.2 t * R).trace =
      simplex w.1 (fun s => (L * letters K w s * R).trace) t := by
  let f : Mat I →L[ℝ] ℂ := ContourIntegrals.traceMap.comp
    (((ContinuousLinearMap.mul ℝ (Mat I)).flip R).comp (ContinuousLinearMap.mul ℝ (Mat I) L))
  exact tested K hc w.1 w.2 t f

/-- The actual strip coefficient is the double simplex of its labeled
trace, including the physical observable at the right end. -/
theorem coefficient (P : Chip I (A ⊕ F) C) (O : Mat I) (β T : ℝ)
    (ht : 0 ≤ T) (hβ : T ≤ β) (w : Strip A F) :
    ((strip P O β T ht hβ).term w).trace =
      simplex w.1.1 (fun a => simplex w.2.1 (fun b => sample P O β T w a b) T) (β-T) := by
  let H := longFree P
  let L := heatLetters H (fun j => P.perturbation (.inr j))
  let K := heatLetters P.free P.perturbation
  let H₁ := prop ((-1:ℂ) • H) (β-T)
  let H₂ := prop ((-1:ℂ) • P.free) T
  change (H₁*term L w.1.1 w.1.2 (β-T)*(H₂*term K w.2.1 w.2.2 T)*O).trace = _
  rw [Matrix.mul_assoc (H₁*term L w.1.1 w.1.2 (β-T))]
  rw [integrate_trace L (fun _ => translated_cont _ _ _) w.1]
  apply congrArg (fun f => simplex _ f _)
  funext a
  have eq := integrate_trace K (fun _ => translated_cont _ _ _) w.2 T (H₁*letters L w.1 a*H₂) O
  simpa only [sample,H,L,K,H₁,H₂,Matrix.mul_assoc] using eq

def stripVolume {A F : Type*} (β T : ℝ) (w : Strip A F) :=
  coeff (β-T) w.1.1 * coeff T w.2.1

theorem integrated (P : Chip I (A ⊕ F) C) (O : Mat I) {β T Z R : ℝ}
    (ht : 0 ≤ T) (hβ : T ≤ β) (hZ : 0 < Z) (hR : 0 ≤ R) (w : Strip A F)
    (cap : ∀ a b, Ordered (β-T) a → Ordered T b → ‖sample P O β T w a b‖ ≤ Z*R) :
    ‖((strip P O β T ht hβ).term w).trace/(Z:ℂ)‖ ≤ stripVolume β T w * R := by
  have h := sub_nonneg.mpr hβ
  rw [coefficient,norm_div,Complex.norm_real,Real.norm_of_nonneg hZ.le,div_le_iff₀ hZ]
  have hc : 0 ≤ coeff T w.2.1 := by unfold coeff; positivity
  refine (NativeWorkSum.simplex_cap _ _ h (mul_nonneg hc (mul_nonneg hZ.le hR))
    (fun a ha => NativeWorkSum.simplex_cap _ _ ht (mul_nonneg hZ.le hR)
      (fun b hb => cap a b ha hb))).trans_eq ?_
  unfold stripVolume
  ring

omit [Fintype A] [Fintype F] in
private theorem long_length (w : Strip A F) :
    w.1.1 ≤ (stripDegree w).1+(stripDegree w).2 := by
  unfold stripDegree
  dsimp only
  omega

private def fiberEmbedding (i n : ℕ) :
    (fun w : Strip A F => stripDegree w) ⁻¹' {(i,n)} ↪
      (Σ k : Fin (i+n+1), Fin k.val → F) × (Σ k : Fin (i+n+1), Fin k.val → A ⊕ F) where
  toFun w :=
    let h : stripDegree w.val=(i,n) := w.property
    (⟨⟨w.val.1.1,by have := long_length w.val; rw [h] at this; omega⟩,w.val.1.2⟩,
      ⟨⟨w.val.2.1,by have := short_length w.val; rw [h] at this; omega⟩,w.val.2.2⟩)
  inj' := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun p : (Σ k : Fin (i+n+1), Fin k.val → F) ×
      (Σ k : Fin (i+n+1), Fin k.val → A ⊕ F) =>
        ((⟨p.1.1.val,p.1.2⟩,⟨p.2.1.val,p.2.2⟩) : Strip A F)) h

/-- The split order coefficients use a finite fiber of the original two
Dyson histories. Partial weights integrate over their actual time windows. -/
theorem split_order_bound (P : Chip I (A ⊕ F) C) (O : Mat I) (u : PhysicalMoments.Params)
    (ht : 0 ≤ u.T) (hβ : u.T ≤ u.β) {Z : ℝ} (hZ : 0 < Z)
    (s : Set (Strip A F)) (R : Strip A F → ℝ) (i n : ℕ)
    (positive : ∀ w ∈ s, 0 ≤ R w)
    (cap : ∀ w ∈ s, ∀ a b, Ordered (u.β-u.T) a → Ordered u.T b →
      ‖sample P O u.β u.T w a b‖ ≤ Z*R w) :
    ‖(part (strip P O u.β u.T ht hβ) s).byOrder (fun a => stripDegree a.val) Z i n‖ ≤
      ∑' w : (fun a : s => stripDegree a.val) ⁻¹' {(i,n)}, stripVolume u.β u.T w.val.val * R w.val.val := by
  classical
  let f : ((fun a : s => stripDegree a.val) ⁻¹' {(i,n)}) ↪
      ((fun w : Strip A F => stripDegree w) ⁻¹' {(i,n)}) :=
    ⟨fun w => ⟨w.val.val,w.property⟩,fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun p : (fun w : Strip A F => stripDegree w) ⁻¹' {(i,n)} => p.val) h))⟩
  letI := Fintype.ofInjective _ (f.trans (fiberEmbedding (A := A) (F := F) i n)).injective
  unfold Expansion.byOrder
  let E := strip P O u.β u.T ht hβ
  change ‖∑' w : (fun a : s => stripDegree a.val) ⁻¹' {(i,n)}, (E.term w.val.val).trace/(Z:ℂ)‖ ≤ _
  rw [tsum_fintype,tsum_fintype]
  exact (norm_sum_le ..).trans (sum_le_sum (fun w _ =>
    integrated P O ht hβ hZ (positive _ w.val.property) _ (cap _ w.val.property)))


section Native
open MemoryProofs.NativeGaussianWork (chip heatLabel timed)
open MemoryProofs.PhysicalBank
variable [DecidableEq F]
variable (μ : F → Measure ℝ) (β : ℝ) (m k : ℕ)

def bathWord {J : Type*} (label : J → Option F) (w : History J)
    (a : Fin w.1 → ℝ) : List (F × ℂ) :=
  (timed w a).filterMap fun v => (label v.1).map fun j => (j,(v.2:ℂ))

def spinWord {J : Type*} (H : Mat I) (L : J → Mat I) (w : History J)
    (a : Fin w.1 → ℝ) : Mat I :=
  ((timed w a).map fun v => spinAt H (L v.1) (-1) v.2).prod

private theorem native_letter_product {J : Type*} (H : Mat I) (L : J → Mat I)
    (label : J → Option F) (w : History J) (a : Fin w.1 → ℝ) :
    letters (heatLetters (ForwardGibbs.base (J := F) H m (k+1))
      (fun j => L j ⊗ₖ fieldAt μ β m k 0 (label j))) w a =
      spinWord H L w a ⊗ₖ product μ β m (k+1) (bathWord label w a) := by
  have h := native_word μ β m k H L label (-1) (timed w a)
  simpa only [letters,heatLetters,spinWord,bathWord,timed,List.map_ofFn,neg_mul,mul_one,neg_neg,
    mul_neg] using h

def orderedBathWord (T : ℝ) (w : Strip A F)
    (a : Fin w.1.1 → ℝ) (b : Fin w.2.1 → ℝ) :=
  WorkSamples.shift (T:ℂ) (bathWord some w.1 a) ++ bathWord heatLabel w.2 b

/-- Exact spin-reservoir separation of the two native imaginary-time words.
The long word is shifted by T before adjoining the short word. -/
theorem native_sample_factor (K Q : Mat I) (checks : C → Mat I) (site : A ⊕ F → Mat I)
    (T : ℝ) (w : Strip A F) (a : Fin w.1.1 → ℝ) (b : Fin w.2.1 → ℝ)
    (j : F) (r : ℝ) (p : ℕ) :
    let H₀ := ∑ j, checks j
    let H₁ := H₀+∑ a : A, site (.inl a)
    let B := (insertion μ β m (k+1) j ⟨0,r⟩)^p
    sample (chip μ β m k K checks site) (Q ⊗ₖ B) β T w a b =
      (heat H₁ (-(↑(β-T):ℂ))*spinWord H₁ (fun j => site (.inr j)) w.1 a*
        (heat H₀ (-(T:ℂ))*spinWord H₀ site w.2 b)*Q).trace *
      (heat (free F m (k+1)) (-(β:ℂ)) *
        product μ β m (k+1) (orderedBathWord T w a b) * B).trace := by
  let P := chip μ β m k K checks site
  let H₀ : Mat I := ∑ j, checks j
  let H₁ : Mat I := H₀+∑ a : A, site (.inl a)
  have short : P.free=ForwardGibbs.base (J := F) H₀ m (k+1) := by
    change (∑ j, TensorDynamics.system _ (checks j))+_ = _
    rw [←map_sum]
    rfl
  have long : longFree P=ForwardGibbs.base (J := F) H₁ m (k+1) := by
    unfold longFree
    rw [short]
    change (TensorDynamics.system _ H₀+TensorDynamics.reservoir I (free F m (k+1)))+
      (∑ a : A, TensorDynamics.system _ (site (.inl a))) =
      TensorDynamics.system _ H₁+TensorDynamics.reservoir I (free F m (k+1))
    rw [←map_sum]
    dsimp only [H₁]
    rw [map_add]
    abel
  have letter (l : A ⊕ F) : P.perturbation l=site l ⊗ₖ fieldAt μ β m k 0 (heatLabel l) := rfl
  change sample P _ _ _ _ _ _ = _
  unfold sample
  rw [short,long]
  rw [show P.perturbation = (fun l => site l ⊗ₖ fieldAt μ β m k 0 (heatLabel l)) from funext letter]
  rw [native_letter_product μ β m k H₀ site heatLabel]
  simp only [heatLabel,Sum.elim_inr]
  rw [native_letter_product μ β m k H₁ (fun j => site (.inr j)) some]
  have toHeat (H : Mat (I × Config F m (k+1))) (t : ℝ) :
      prop ((-1:ℂ) • H) t=heat H (-(t:ℂ)) := by rw [scaled_prop,mul_neg_one]
  simp only [toHeat,ForwardGibbs.base,TensorDynamics.free_heat,← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]
  congr 1
  let Hb := free F m (k+1)
  let W := product μ β m (k+1)
  have move : W (bathWord some w.1 a)*heat Hb (-(T:ℂ)) =
      heat Hb (-(T:ℂ))*W (WorkSamples.shift (T:ℂ) (bathWord some w.1 a)) := by
    simpa only [neg_neg] using move_heat μ β m k (-(T:ℂ)) (bathWord some w.1 a)
  have combine : -(↑(β-T):ℂ)+ -(T:ℂ) = -(β:ℂ) := by push_cast; ring
  simp only [orderedBathWord,product,List.map_append,List.prod_append,Matrix.mul_assoc]
  change (heat Hb (-(↑(β-T):ℂ))*(W (bathWord some w.1 a)*(heat Hb (-(T:ℂ))*
    (W (bathWord heatLabel w.2 b)*(insertion μ β m (k+1) j ⟨0,r⟩)^p)))).trace = _
  rw [← Matrix.mul_assoc (W (bathWord some w.1 a)),move]
  simp only [← Matrix.mul_assoc,BathFrames.heat_add,combine]
  rfl

omit [Fintype F] [DecidableEq F] in
private theorem bathWord_range {J : Type*} (label : J → Option F) (w : History J)
    {T : ℝ} {a : Fin w.1 → ℝ} (ha : Ordered T a) :
    ∀ v ∈ bathWord label w a, v.2.re ∈ Set.Icc 0 T := by
  intro v hv
  obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  cases h : label (w.2 i) with
  | none => simp [h] at eq
  | some l =>
    simp [h] at eq
    subst v
    simpa using ha.2 i

omit [Fintype F] [DecidableEq F] in
private theorem bathWord_pairwise {J : Type*} (label : J → Option F) (w : History J)
    {T : ℝ} {a : Fin w.1 → ℝ} (ha : Ordered T a) :
    (bathWord label w a).Pairwise (fun x y => y.2.re ≤ x.2.re) := by
  unfold bathWord
  have h : (timed w a).Pairwise (fun x y => y.2 ≤ x.2) := by
    apply List.pairwise_iff_get.mpr
    intro i j hij
    simpa [timed,List.get_eq_getElem] using ha.1 (show i.val ≤ j.val from hij.le)
  apply h.filterMap
  intro i j hij x hx y hy
  cases hi : label i.1 <;> cases hj : label j.1 <;> simp_all
  subst x
  subst y
  simpa using hij

omit [Fintype A] [Fintype F] [DecidableEq F] in
/-- The actual filtered two-branch bath word keeps imaginary-time order,
including across the boundary between the short and long branches. -/
theorem native_bath_order (w : Strip A F) {T β : ℝ}
    {a : Fin w.1.1 → ℝ} {b : Fin w.2.1 → ℝ} (ht : 0 ≤ T) (hβ : T ≤ β)
    (ha : Ordered (β-T) a) (hb : Ordered T b) :
    let l := orderedBathWord T w a b
    (∀ v ∈ l, v.2.re ∈ Set.Icc 0 β) ∧ l.Pairwise (fun x y => y.2.re ≤ x.2.re) := by
  let L := bathWord some w.1 a
  let S := bathWord heatLabel w.2 b
  have lo (v : F × ℂ) (hv : v ∈ WorkSamples.shift (T:ℂ) L) : v.2.re ∈ Set.Icc T β := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have h := bathWord_range some w.1 ha x hx
    change 0 ≤ x.2.re ∧ x.2.re ≤ β-T at h
    change T ≤ ((T:ℂ)+x.2).re ∧ ((T:ℂ)+x.2).re ≤ β
    simp only [Complex.add_re,Complex.ofReal_re]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have sh := bathWord_range heatLabel w.2 hb
  refine ⟨?_,List.pairwise_append.mpr ⟨?_,bathWord_pairwise heatLabel w.2 hb,?_⟩⟩
  · intro v hv
    rcases List.mem_append.mp hv with hl|hr
    · exact ⟨ht.trans (lo v hl).1,(lo v hl).2⟩
    · exact ⟨(sh v hr).1,(sh v hr).2.trans hβ⟩
  · apply List.Pairwise.map _ (fun x y h => ?_) (bathWord_pairwise some w.1 ha)
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith
  · intro x hx y hy
    exact (sh _ hy).2.trans (lo _ hx).1


variable [∀ j, IsFiniteMeasure (μ j)]

omit [Fintype A] in
/-- Bound the bath factor by the actual pinned Wick word. The proof checks
both simplex orderings, including their junction, before the Gaussian bound. -/
theorem native_bath_majorant {β : ℝ} (hb : 0 < β) {v : ℝ} (hv : 0 ≤ v)
    (mass : ∀ j, (μ j).real Set.univ ≤ v) (j : F) (r : ℝ) (p : ℕ)
    (w : Strip A F) {T : ℝ} (hT : 0 ≤ T) (hTβ : T ≤ β)
    {a : Fin w.1.1 → ℝ} {b : Fin w.2.1 → ℝ} (ha : Ordered (β-T) a) (hshort : Ordered T b) :
    let B := heat (free F m (k+1)) (-(β:ℂ))
    let L := orderedBathWord T w a b
    ‖(B * product μ β m (k+1) L * (insertion μ β m (k+1) j ⟨0,r⟩)^p).trace / B.trace‖ ≤
      PinnedWick.pinned (Wick.equalLabel v) j p L.length (fun i => (L.get i).1) := by
  let L := orderedBathWord T w a b
  obtain ⟨ran,ord⟩ := native_bath_order w hT hTβ ha hshort
  have ant : Antitone (fun i : Fin L.length => (L.get i).2.re) := by
    intro i j hij
    rcases lt_or_eq_of_le hij with lt|rfl
    · exact List.pairwise_iff_get.mp ord i j lt
    · exact le_rfl
  have h := PulseBath.pinned_forward μ hb hv mass m k j r p L.length
    (fun i => (L.get i).1) (fun i => (L.get i).2)
    (fun i => ran _ (List.get_mem L i)) ant
  have word : List.ofFn (fun i : Fin L.length => ((L.get i).1,(L.get i).2))=L := by
    simpa only [Prod.eta] using List.ofFn_get L
  simp only [word] at h
  exact h

/-- The only spin input of the native sample estimate is its actual
long-short spin trace. The reservoir majorant follows at the same cutoff. -/
theorem native_sample_majorant {β : ℝ} (hb : 0 < β) {v : ℝ} (hv : 0 ≤ v)
    (mass : ∀ j, (μ j).real Set.univ ≤ v) (K Q : Mat I)
    (checks : C → Mat I) (site : A ⊕ F → Mat I) (j : F) (r : ℝ) (p : ℕ)
    (w : Strip A F) {T : ℝ} (hT : 0 ≤ T) (hTβ : T ≤ β)
    {a : Fin w.1.1 → ℝ} {b : Fin w.2.1 → ℝ} (ha : Ordered (β-T) a) (hshort : Ordered T b) :
    let H₀ := ∑ j, checks j
    let H₁ := H₀+∑ a : A, site (.inl a)
    let L := orderedBathWord T w a b
    ‖sample (chip μ β m k K checks site)
      (Q ⊗ₖ ((insertion μ β m (k+1) j ⟨0,r⟩)^p)) β T w a b /
        (heat (free F m (k+1)) (-(β:ℂ))).trace‖ ≤
      ‖(heat H₁ (-(↑(β-T):ℂ))*spinWord H₁ (fun j => site (.inr j)) w.1 a*
        (heat H₀ (-(T:ℂ))*spinWord H₀ site w.2 b)*Q).trace‖ *
      PinnedWick.pinned (Wick.equalLabel v) j p L.length (fun i => (L.get i).1) := by
  dsimp only
  have eq := native_sample_factor μ β m k K Q checks site T w a b j r p
  dsimp only at eq
  rw [eq,mul_div_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_left (native_bath_majorant μ m k hb hv mass j r p w hT hTβ ha hshort)
    (norm_nonneg _)


def labels (w : Strip A F) : List F :=
  List.ofFn w.1.2 ++ (List.ofFn w.2.2).filterMap heatLabel

omit [Fintype F] [DecidableEq F] in
private theorem bathWord_labels {J : Type*} (label : J → Option F) (w : History J)
    (s : Fin w.1 → ℝ) : (bathWord label w s).map Prod.fst = (List.ofFn w.2).filterMap label := by
  simp only [bathWord,timed,List.map_filterMap,List.ofFn_eq_map,List.filterMap_map,Function.comp_def]
  congr 1
  funext i
  cases label (w.2 i) <;> rfl

omit [Fintype A] [Fintype F] [DecidableEq F] in
theorem bath_labels (w : Strip A F) (T : ℝ) (a : Fin w.1.1 → ℝ) (b : Fin w.2.1 → ℝ) :
    (orderedBathWord T w a b).map Prod.fst = labels w := by
  simp only [orderedBathWord,labels,List.map_append,shift,List.map_map]
  change (bathWord some w.1 a).map Prod.fst ++ (bathWord heatLabel w.2 b).map Prod.fst = _
  rw [bathWord_labels,bathWord_labels,List.filterMap_some]

def pinnedWeight (v : ℝ) (j : F) (p : ℕ) (w : Strip A F) :=
  PinnedWick.pinned (Wick.equalLabel v) j p (labels w).length (labels w).get

omit [Fintype A] [Fintype F] in
theorem wick_labels (v : ℝ) (j : F) (p : ℕ) (w : Strip A F) (T : ℝ)
    (a : Fin w.1.1 → ℝ) (b : Fin w.2.1 → ℝ) :
    let L := orderedBathWord T w a b
    PinnedWick.pinned (Wick.equalLabel v) j p L.length (fun i => (L.get i).1) = pinnedWeight v j p w := by
  let L := orderedBathWord T w a b
  unfold pinnedWeight
  rw [← bath_labels w T a b]
  have transport {a b : ℕ} (h : a=b) (u : Fin a → F) (z : Fin b → F)
      (eq : ∀ i, u i=z (Fin.cast h i)) :
      PinnedWick.pinned (Wick.equalLabel v) j p a u= PinnedWick.pinned (Wick.equalLabel v) j p b z := by
    subst b
    exact congrArg _ (funext eq)
  exact transport (List.length_map Prod.fst).symm _ _ (by intro i; simp [List.get_eq_getElem])


/-- Exact coefficient of the finite chip. A shifted spin trace majorant
leaves a fixed Wick weight on the same labeled history after integration. -/
theorem native_integrated {β T v floor R : ℝ} (hb : 0 < β) (hT : 0 ≤ T) (hTβ : T ≤ β)
    (hv : 0 ≤ v) (mass : ∀ j, (μ j).real Set.univ ≤ v) (hR : 0 ≤ R)
    (K Q : Mat I) (checks : C → Mat I) (site : A ⊕ F → Mat I) (j : F) (r : ℝ) (p : ℕ)
    (w : Strip A F)
    (spin : ∀ a b, Ordered (β-T) a → Ordered T b →
      let H₀ := ∑ j, checks j
      let H₁ := H₀+∑ a : A, site (.inl a)
      Real.exp (β*floor)*‖(heat H₁ (-(↑(β-T):ℂ))*spinWord H₁ (fun j => site (.inr j)) w.1 a*
        (heat H₀ (-(T:ℂ))*spinWord H₀ site w.2 b)*Q).trace‖ ≤ R) :
    let Z := CleanPetz.freeZ F β m (k+1)/Real.exp (β*floor)
    let P := chip μ β m k K checks site
    let O := Q ⊗ₖ ((insertion μ β m (k+1) j ⟨0,r⟩)^p)
    ‖((strip P O β T hT hTβ).term w).trace / (Z:ℂ)‖ ≤ stripVolume β T w*(R*pinnedWeight v j p w) := by
  dsimp only
  let B := CleanPetz.freeZ F β m (k+1)
  let Z := B/Real.exp (β*floor)
  have bp : 0 < B := WorkNormalization.free_pos _ _
  have zp : 0 < Z := div_pos bp (Real.exp_pos _)
  have thermal : (heat (free F m (k+1)) (-(β:ℂ))).trace=(B:ℂ) := CleanPetz.free_trace F β m (k+1)
  have ex : Z*Real.exp (β*floor)=B := div_mul_cancel₀ _ (Real.exp_ne_zero _)
  have hw : 0 ≤ pinnedWeight v j p w := by
    have ord {n : ℕ} {t : ℝ} (ht : 0 ≤ t) : Ordered t (fun _ : Fin n => 0) :=
      ⟨fun _ _ _ => le_rfl,fun _ => ⟨le_rfl,ht⟩⟩
    have p := native_bath_majorant μ m k hb hv mass j r p w hT hTβ
      (ord (sub_nonneg.mpr hTβ)) (ord hT)
    dsimp only at p
    rw [wick_labels] at p
    exact (norm_nonneg _).trans p
  apply integrated _ _ hT hTβ zp (mul_nonneg hR hw)
  intro a b ha hshort
  have point := native_sample_majorant μ m k hb hv mass K Q checks site j r p w hT hTβ ha hshort
  dsimp only at point
  rw [thermal,wick_labels,norm_div,Complex.norm_real,Real.norm_of_nonneg bp.le,div_le_iff₀ bp] at point
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (spin a b ha hshort) hw) zp.le
  refine point.trans ?_
  rw [← ex]
  convert h using 1
  ring

end Native

section Hardware
open MemoryProofs.PhysicalMoments MemoryProofs.PhysicalCNOT MemoryProofs.NativeCNOTWork MemoryProofs.PhysicalBank
variable {J : Type*} [Fintype J] [DecidableEq C] [DecidableEq F]

omit [Fintype A] [DecidableEq C] in
/-- The physical collar with real-time pins is precisely the tensor
observable used in the native sampled expansion. -/
theorem hardware_pinned_observable (D : Hardware I A F C J)
    (μ : F → Measure ℝ) (u : Params) (m k : ℕ) (j : F) (r : ℝ) (p : ℕ) :
    D.pinnedEnergyCollar μ u m k j r p =
      (Diagonal.realDiag fun i => if u.b*u.M ≤ (∑ c, D.e c i) then 1 else 0) ⊗ₖ
        ((insertion μ u.β m (k+1) j ⟨0,r⟩)^p) := by
  let Q : Mat (Space I) := Diagonal.realDiag fun i => if u.b*u.M ≤ (∑ c, D.e c i) then 1 else 0
  let B := insertion μ u.β m (k+1) j (Complex.I*r)
  have times : Complex.I*(r:ℂ) = ⟨0,r⟩ := by apply Complex.ext <;> simp
  rw [← times]
  change D.energyCollar u m k * (TensorDynamics.reservoir (Space I) B)^p = Q ⊗ₖ (B^p)
  have eq : D.energyCollar u m k = Q ⊗ₖ (1:Mat (Config F m (k+1))) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i=j <;> by_cases g : a=b <;>
      simp [Hardware.energyCollar,Q,Diagonal.realDiag,Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply,Matrix.one_apply,h,g]
  rw [eq,← map_pow]
  change (Q ⊗ₖ (1:Mat (Config F m (k+1))))*((1:Mat (Space I)) ⊗ₖ (B^p)) = _
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]


omit [DecidableEq C] in
/-- Connect the native history estimate to the very same finite CNOT chip
and shifted partition used by the two-hold bound. -/
theorem hardware_collar_coefficient (D : Hardware I A F C J)
    (μ : F → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] (u : Params) (m k : ℕ) (a₀ : Space I)
    (j : F) (r : ℝ) (p : ℕ) (hb : 0 < u.β) (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (hv : 0 ≤ u.v) (mass : ∀ j, (μ j).real Set.univ ≤ u.v) (w : Strip A F)
    {R : ℝ} (hR : 0 ≤ R)
    (spin : ∀ a b, Ordered (u.β-u.T) a → Ordered u.T b →
      let H₀ := ∑ c, Diagonal.realDiag (D.e c)
      let H₁ := D.spinHamiltonian
      let Q := Diagonal.realDiag fun i => if u.b*u.M ≤ (∑ c, D.e c i) then 1 else 0
      Real.exp (u.β*D.spinHamiltonian_hermitian.eigenvalues a₀)*
        ‖(heat H₁ (-(↑(u.β-u.T):ℂ))*spinWord H₁ (fun j => D.bareSite (.inr j)) w.1 a*
          (heat H₀ (-(u.T:ℂ))*spinWord H₀ D.bareSite w.2 b)*Q).trace‖ ≤ R) :
    let P := D.finiteChip μ u.β u.τ m k
    let O := D.pinnedEnergyCollar μ u m k j r p
    ‖((strip P O u.β u.T hT hTβ).term w).trace/(D.shiftedBathZ u.β m k a₀:ℂ)‖ ≤
      stripVolume u.β u.T w*(R*pinnedWeight u.v j p w) := by
  dsimp only
  rw [hardware_pinned_observable,Hardware.finiteChip]
  exact native_integrated μ m k hb hT hTβ hv mass hR (D.drive u.τ) _
    (fun c => Diagonal.realDiag (D.e c)) D.bareSite j r p w spin

end Hardware
end
end MemoryProofs.NativeStripSamples

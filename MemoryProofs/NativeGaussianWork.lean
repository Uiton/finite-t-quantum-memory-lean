import MemoryProofs.NativeWickCount
import MemoryProofs.ThermalHistories

namespace MemoryProofs.NativeGaussianWork
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.BranchExpansion
open MemoryProofs.Gibbs MemoryProofs.CarrierSwap
open MemoryProofs.DrivenContour MemoryProofs.LabelledDyson MemoryProofs.Dyson
open MemoryProofs.WorkSamples MemoryProofs.PhysicalBank
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option maxHeartbeats 1200000
variable {I A J C : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype J] [DecidableEq J] [Fintype C]

def heatLabel : A ⊕ J → Option J := Sum.elim (fun _ => none) some
def realLabel : C ⊕ (A ⊕ J) → Option J := Sum.elim (fun _ => none) heatLabel

def timed {L : Type*} (w : History L) (s : Fin w.1 → ℝ) := List.ofFn (fun i => (w.2 i,s i))

def fieldTimes {L : Type*} (label : L → Option J) (w : List (L × ℝ)) : List (J × ℝ) :=
  w.filterMap (fun x => (label x.1).map (fun j => (j,x.2)))

/-- The physical order reverses all slots on the adjointed branch before
deleting its scalar insertions. The field times keep their original signs. -/
def bathPath (w : Chip.Quad (A ⊕ J) C)
    (a : Fin w.1.1.1.1 → ℝ) (b : Fin w.1.1.2.1 → ℝ)
    (c : Fin w.1.2.1 → ℝ) (d : Fin w.2.1 → ℝ) : WorkSamples.Path J where
  forward := (fieldTimes heatLabel (timed w.1.1.1 a)).map (fun x => (x.1,x.2,0))
  firstReal := (fieldTimes realLabel (timed w.1.1.2 b)).reverse
  reverseHeat := (fieldTimes heatLabel (timed w.1.2 c)).map (fun x => (x.1,x.2,0))
  lastReal := fieldTimes realLabel (timed w.2 d)

def chip (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (K : Mat I)
    (checks : C → Mat I) (site : A ⊕ J → Mat I) :=
  TensorDynamics.chip (free J m (k+1)) K checks site (fun j => fieldAt μ β m k 0 (heatLabel j))

omit [Fintype A] in
private theorem free_eq (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (K : Mat I)
    (checks : C → Mat I) (site : A ⊕ J → Mat I) :
    (chip μ β m k K checks site).free = ForwardGibbs.base (J := J) (∑ j, checks j) m (k+1) := by
  change ((∑ j, TensorDynamics.system _ (checks j)) + _) = _
  rw [← map_sum]
  rfl

omit [Fintype A] [Fintype C] in
private theorem drive_eq (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (K : Mat I)
    (checks : C → Mat I) (site : A ⊕ J → Mat I) :
    (chip μ β m k K checks site).driveFree = ForwardGibbs.base (J := J) K m (k+1) := rfl

omit [Fintype A] [Fintype C] in
private theorem terms_eq (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (K : Mat I)
    (checks : C → Mat I) (site : A ⊕ J → Mat I) (j : C ⊕ (A ⊕ J)) :
    (chip μ β m k K checks site).driveTerms j =
      (Sum.elim checks site j) ⊗ₖ fieldAt μ β m k 0 (realLabel j) := by
  cases j <;> rfl

omit [Fintype A] [Fintype C] in
private theorem pert_eq (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (K : Mat I)
    (checks : C → Mat I) (site : A ⊕ J → Mat I) (j : A ⊕ J) :
    (chip μ β m k K checks site).perturbation j = site j ⊗ₖ fieldAt μ β m k 0 (heatLabel j) := rfl

private theorem field_product {L : Type*} (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ)
    (label : L → Option J) (time : ℝ → ℂ) (w : List (L×ℝ)) :
    product μ β m (k+1) (w.filterMap (fun x => (label x.1).map (fun j => (j,time x.2)))) =
      product μ β m (k+1) ((fieldTimes label w).map (fun x => (x.1,time x.2))) := by
  rw [fieldTimes,List.map_filterMap]
  apply congrArg (product μ β m (k+1))
  apply congrArg (fun f => w.filterMap f)
  funext x
  cases label x.1 <;> rfl

private theorem real_field_adjoint (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (w : List (J×ℝ)) :
    (product μ β m (k+1) (w.map (fun p => (p.1,(⟨0,p.2⟩:ℂ)))))ᴴ =
      product μ β m (k+1) (w.reverse.map (fun p => (p.1,(⟨0,p.2⟩:ℂ)))) := by
  have adj (j : J) (s : ℝ) :
      (insertion μ β m (k+1) j (⟨0,s⟩:ℂ))ᴴ = insertion μ β m (k+1) j (⟨0,s⟩:ℂ) := by
    let H := free J m (k+1)
    have hh : H.IsHermitian := by
      change (Diagonal.realDiag _)ᴴ = Diagonal.realDiag _
      ext i l; by_cases h : i=l <;> simp [Diagonal.realDiag,Matrix.diagonal_apply,Matrix.conjTranspose_apply,h,Ne.symm,Complex.star_def]
    let z : ℂ := ⟨0,s⟩
    have starz : star z = -z := by apply Complex.ext <;> simp [z,Complex.star_def]
    have starneg : star (-z) = z := by rw [star_neg,starz,neg_neg]
    rw [← PhysicalBank.rotate μ β m (k+1) j z,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      ThermalHistories.heat_adj _ hh, ThermalHistories.heat_adj _ hh,starz,starneg,PhysicalBank.bare_hermitian,Matrix.mul_assoc]
  induction w with
  | nil => simp [product]
  | cons x w ih =>
    simp only [List.map_cons,List.reverse_cons,product,List.prod_cons,List.map_append,List.prod_append,
      Matrix.conjTranspose_mul,adj,List.map_singleton,List.prod_singleton, List.map_map]
    simpa [product,List.map_map] using congrArg (fun M => M*insertion μ β m (k+1) x.1 (⟨0,x.2⟩:ℂ)) ih

private def spinWord {L : Type*} (K : Mat I) (X : L → Mat I) (z : ℂ) (w : List (L×ℝ)) :=
  (w.map (fun p => spinAt K (X p.1) z p.2)).prod

private theorem split_word {L : Type*} (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (K : Mat I)
    (X : L → Mat I) (tag : L → Option J) (z : ℂ) (w : History L) (s : Fin w.1 → ℝ)
    (time : ℝ → ℂ) (eq : ∀ t : ℝ, -((t:ℂ)*z)=time t) :
    letters (translated (z • ForwardGibbs.base (J := J) K m (k+1))
      (fun j => z • (X j ⊗ₖ fieldAt μ β m k 0 (tag j)))) w s =
    spinWord K X z (timed w s) ⊗ₖ
      product μ β m (k+1) ((fieldTimes tag (timed w s)).map (fun p => (p.1,time p.2))) := by
  rw [← field_product]
  have h := native_word μ β m k K X tag z (timed w s)
  simp_rw [eq] at h
  simpa only [letters,spinWord,timed,List.map_ofFn] using h

def spinEndpoint (K : Mat I) (phys : Bool) (t : ℝ) := if phys then evolution K t else 1
def endpointPhase (phys : Bool) (t : ℝ) := if phys then -t else 0

omit [Fintype A] in
/-- Exact finite-box sample from the native chip, before any absolute values.
Each physical field is in the single ordered Wick word of this sample. -/
theorem actual_sample (μ : J → Measure ℝ) (β t : ℝ) (m k : ℕ) (K : Mat I)
    (checks : C → Mat I) (site : A ⊕ J → Mat I) (phys : Bool) (w : Chip.Quad (A ⊕ J) C)
    (a : Fin w.1.1.1.1 → ℝ) (b : Fin w.1.1.2.1 → ℝ)
    (c : Fin w.1.2.1 → ℝ) (d : Fin w.2.1 → ℝ) :
    let H := ∑ j, checks j
    let X := Sum.elim checks site
    let p := bathPath w a b c d
    NativeWorkSum.sample (chip μ β m k K checks site) phys β t w a b c d =
      (p.jointSample μ β β (endpointPhase phys t) m k (heat H (-(2*β:ℂ)))
         (spinWord H site (-1) (timed w.1.1.1 a)*(spinWord K X Chip.negI (timed w.1.1.2 b))ᴴ)
         (spinEndpoint K phys t) (heat H (β:ℂ)) (spinWord H site 1 (timed w.1.2 c))
         (spinWord K X Chip.negI (timed w.2 d))).trace := by
  dsimp only
  let H := ∑ j, checks j
  let B := free J m (k+1)
  let P := chip μ β m k K checks site
  have e : P.endpoint phys t = spinEndpoint K phys t ⊗ₖ heat B (⟨0,endpointPhase phys t⟩:ℂ) := by
    cases phys
    · change (1:Mat (I×Config J m (k+1))) = (1:Mat I) ⊗ₖ heat B 0
      rw [BathFrames.heat_zero,Matrix.one_kronecker_one]
    · rw [show P.endpoint true t = P.D t from rfl,show P.D t = evolution K t ⊗ₖ evolution B t
        from TensorDynamics.pulse_free ..]
      rw [Chip.evolution_as_heat B]
      have phase : (t:ℂ)*Chip.negI = ⟨0,-t⟩ := by apply Complex.ext <;> simp [Chip.negI]
      rw [phase]; rfl
  have aa : ∀ u : ℝ, -((u:ℂ)*(-1:ℂ)) = ⟨u,0⟩ := by intro u; apply Complex.ext <;> simp
  have cc : ∀ u : ℝ, -((u:ℂ)*(1:ℂ)) = ⟨-u,0⟩ := by intro u; apply Complex.ext <;> simp
  have bb : ∀ u : ℝ, -((u:ℂ)*Chip.negI) = ⟨0,u⟩ := by intro u; apply Complex.ext <;> simp [Chip.negI]
  unfold NativeWorkSum.sample
  change (prop ((-1:ℂ) • P.free) (2*β) * _ * _ * ((P.endpoint phys t)ᴴ*prop ((1:ℂ) • P.free) β) *
    _ * P.endpoint phys t * _).trace = _
  rw [e,free_eq,drive_eq]
  simp only [terms_eq,pert_eq]
  rw [split_word μ β m k H site heatLabel (-1) _ a _ aa,
    split_word μ β m k K _ realLabel Chip.negI _ b _ bb,
    split_word μ β m k H site heatLabel 1 _ c _ cc,
    split_word μ β m k K _ realLabel Chip.negI _ d _ bb]
  simp only [scaled_prop,mul_one,mul_neg_one,ForwardGibbs.base,TensorDynamics.free_heat,
    adj_tensor,real_field_adjoint,Matrix.conjTranspose_mul]
  have starPhase : star (⟨0,endpointPhase phys t⟩:ℂ) = -(⟨0,endpointPhase phys t⟩:ℂ) := by
    apply Complex.ext <;> simp [Complex.star_def]
  have hh : B.IsHermitian := ThermalHistories.free_herm (J := J) (m,k)
  rw [ThermalHistories.heat_adj _ hh,starPhase]
  unfold WorkSamples.Path.jointSample WorkSamples.Path.first WorkSamples.Path.back WorkSamples.Path.last bathPath
  simp only [List.map_map,Function.comp_def,product, List.map_append,List.prod_append,
    ← Matrix.mul_kronecker_mul]
  push_cast
  simp only [Matrix.mul_assoc,two_mul]
  rfl

omit [Fintype J] [DecidableEq J] in
private theorem time_mem {L : Type*} (tag : L → Option J) (w : History L) (s : Fin w.1 → ℝ)
    {t : ℝ} (hs : OrderedIntegrals.Ordered t s) (x : J×ℝ)
    (hx : x ∈ fieldTimes tag (timed w s)) : 0 ≤ x.2 ∧ x.2 ≤ t := by
  obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  cases h : tag (w.2 i) with
  | none => simp [h] at eq
  | some j => simp [h] at eq; subst x; exact hs.2 i

def fieldWord (w : Chip.Quad (A ⊕ J) C) : List J :=
  (List.ofFn w.1.1.1.2).filterMap heatLabel ++
    ((List.ofFn w.1.1.2.2).filterMap realLabel).reverse ++
    (List.ofFn w.1.2.2).filterMap heatLabel ++ (List.ofFn w.2.2).filterMap realLabel

omit [Fintype J] [DecidableEq J] in
private theorem field_names {L : Type*} (tag : L → Option J) (v : History L) (s : Fin v.1 → ℝ) :
    (fieldTimes tag (timed v s)).map Prod.fst = (List.ofFn v.2).filterMap tag := by
  simp only [fieldTimes,List.map_filterMap,timed,List.ofFn_eq_map,List.filterMap_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  cases tag (v.2 i) <;> rfl

omit [Fintype A] [Fintype J] [DecidableEq J] [Fintype C] in
theorem actual_labels (w : Chip.Quad (A ⊕ J) C) (a : Fin w.1.1.1.1 → ℝ)
    (b : Fin w.1.1.2.1 → ℝ) (c : Fin w.1.2.1 → ℝ) (d : Fin w.2.1 → ℝ) (φ : ℝ) :
    ((bathPath w a b c d).onContour φ).map Prod.fst = fieldWord w := by
  simp only [WorkSamples.Path.onContour,bathPath,List.map_append,List.map_map,List.map_reverse,
    Function.comp_def,fieldWord,List.append_assoc]
  simp only [← List.append_assoc]
  rw [field_names,field_names,field_names,field_names]

def wickWeight (v : ℝ) (w : Chip.Quad (A ⊕ J) C) : ℝ :=
  Wick.word (Wick.equalLabel v) (fieldWord w).length (fieldWord w).get

def spinSample (β t : ℝ) (K : Mat I) (checks : C → Mat I) (site : A ⊕ J → Mat I)
    (phys : Bool) (w : Chip.Quad (A ⊕ J) C)
    (a : Fin w.1.1.1.1 → ℝ) (b : Fin w.1.1.2.1 → ℝ) (c : Fin w.1.2.1 → ℝ) (d : Fin w.2.1 → ℝ) :=
  let H := ∑ j, checks j
  let G := spinEndpoint K phys t
  let X := Sum.elim checks site
  (heat H (-(2*β:ℂ))*spinWord H site (-1) (timed w.1.1.1 a)*
    (spinWord K X Chip.negI (timed w.1.1.2 b))ᴴ*Gᴴ*heat H (β:ℂ)*
    spinWord H site 1 (timed w.1.2 c)*G*spinWord K X Chip.negI (timed w.2 d)).trace

omit [Fintype A] in
/-- Bound the native sampled trace by the spin rate times the Wick weight of
its own label word, independent of the integration times. -/
theorem bound_sample (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] {β v : ℝ}
    (spec : PulseBath.Spectrum μ β v) (anchor : J) {t : ℝ} (m k : ℕ) (K : Mat I)
    (checks : C → Mat I) (site : A ⊕ J → Mat I) (phys : Bool) (w : Chip.Quad (A ⊕ J) C)
    (a : Fin w.1.1.1.1 → ℝ) (b : Fin w.1.1.2.1 → ℝ) (c : Fin w.1.2.1 → ℝ)
    (d : Fin w.2.1 → ℝ) (ha : OrderedIntegrals.Ordered (2*β) a) (hc : OrderedIntegrals.Ordered β c)
    (rate : ℝ)
    (spin : ‖spinSample β t K checks site phys w a b c d‖ ≤ rate) :
    ‖NativeWorkSum.sample (chip μ β m k K checks site) phys β t w a b c d /
      (heat (free J m (k+1)) (-(β:ℂ))).trace‖ ≤ rate*wickWeight v w := by
  rw [actual_sample]
  rw [WorkSamples.Path.split_trace]
  simp only [← Matrix.mul_assoc]
  let p := bathPath w a b c d
  let s := p.onContour (endpointPhase phys t)
  have slots (i : Fin s.length) : (s.get i).2.valid β β := by
    have hi := List.get_mem s i
    generalize eq : s.get i = z at hi ⊢
    simp only [s,p,WorkSamples.Path.onContour,List.mem_append,List.mem_map] at hi
    rcases hi with ((⟨x,hx,rfl⟩ | ⟨x,_,rfl⟩) | ⟨x,hx,rfl⟩) | ⟨x,_,rfl⟩
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      simpa [PulseBath.Slot.valid,two_mul] using time_mem heatLabel _ a ha y hy
    · trivial
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact time_mem heatLabel _ c hc y hy
    · trivial
  have bath := PulseBath.finite_word μ spec spec.beta.le le_rfl anchor m (Nat.succ_pos k)
    (fun i : Fin s.length => (s.get i).1) (fun i => (s.get i).2) slots
  have words (l : List (J × PulseBath.Slot)) :
      Wick.word (Wick.equalLabel v) l.length (fun i => (l.get i).1) =
        Wick.word (Wick.equalLabel v) (l.map Prod.fst).length (l.map Prod.fst).get := by
    have transport {a b : ℕ} (e : a=b) (u : Fin a → J) (w : Fin b → J)
        (eq : ∀ i, u i = w (Fin.cast e i)) :
        Wick.word (Wick.equalLabel v) a u = Wick.word (Wick.equalLabel v) b w := by
      subst b; exact congrArg _ (funext eq)
    exact transport (List.length_map Prod.fst).symm _ _ (by intro i; simp [List.get_eq_getElem])
  have lbl : s.map Prod.fst = fieldWord w := actual_labels w a b c d _
  rw [words,lbl] at bath
  rw [norm_mul]
  exact mul_le_mul spin bath (norm_nonneg _) ((norm_nonneg _).trans spin)

section OrderedMask
variable {S D : Type*} [Fintype S] [DecidableEq S]

def itinerary (route : List S) (T : Finset S) : List S := route.filter (fun i => i ∈ T)

omit [Fintype S] in
private theorem in_mask (route : List S) (T : Finset S) (i : Fin (itinerary route T).length) :
    (itinerary route T).get i ∈ T := by
  have h := List.get_mem (itinerary route T) i
  simpa [itinerary] using (List.mem_filter.mp h).2

/-- The order in a physical trace is obtained from the itinerary of native
slots. It is independent of every scalar and field label assignment. -/
def traceOrder (route : List S) (T : Finset S) (nodup : route.Nodup) (all : ∀ i, i ∈ route) :
    Fin (itinerary route T).length ≃ (↑T : Type _) :=
  Equiv.ofBijective (fun i => ⟨(itinerary route T).get i,in_mask route T i⟩)
    (by
      constructor
      · intro i j eq
        exact List.nodup_iff_injective_get.mp (nodup.filter _) (congrArg Subtype.val eq)
      · intro i
        have hi : i.val ∈ itinerary route T := by simp [itinerary,all,i.property]
        obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi
        exact ⟨j,Subtype.ext hj⟩)

omit [Fintype J] [DecidableEq J] in
theorem read_fields (route : List S) (T : Finset S) (f : NativeWickCount.Masked (A := D) (J := J) T)
    (nodup : route.Nodup) (all : ∀ i, i ∈ route) :
    route.filterMap (fun i => heatLabel (f.val i)) =
      List.ofFn (fun r => ((NativeWickCount.parts T).symm f).2 (traceOrder route T nodup all r)) := by
  let w := ((NativeWickCount.parts T).symm f).2
  have collect : ∀ L : List S, (L.filterMap (fun i => heatLabel (f.val i))) =
      List.ofFn (fun r : Fin (itinerary L T).length => w ⟨(itinerary L T).get r,in_mask L T r⟩) := by
    intro L
    have row : ∀ l : List S, ∀ good : ∀ i ∈ l, i ∈ T,
        List.ofFn (fun r : Fin l.length => w ⟨l.get r,good _ (List.get_mem l r)⟩) =
          l.pmap (fun i h => w ⟨i,h⟩) good := by
      intro l good
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.ofFn_succ]
        change _ :: (List.ofFn fun r => w ⟨l.get r,_⟩) = _
        exact congrArg (List.cons (w ⟨i,good i (by simp)⟩)) (ih (fun j hj => good j (by simp [hj])))
    trans (itinerary L T).pmap (fun i h => w ⟨i,h⟩) (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
    swap
    · exact (row _ _).symm
    induction L with
    | nil => rfl
    | cons i L ih =>
      by_cases hi : i ∈ T
      · have fi := NativeWickCount.field_at T f ⟨i,hi⟩
        simp only [List.filterMap_cons,fi,heatLabel,Sum.elim_inr,itinerary,List.filter_cons,
          decide_eq_true hi, if_true,List.pmap_cons]
        exact congrArg (List.cons (w ⟨i,hi⟩)) ih
      · have fi := NativeWickCount.scalar_at T f ⟨i,mem_compl.mpr hi⟩
        simpa only [List.filterMap_cons,fi,heatLabel,Sum.elim_inl,itinerary,List.filter_cons,
          decide_eq_false hi, Bool.false_eq_true, if_false] using ih
  exact collect route

/-- The Wick count can be applied directly to the order obtained from a
reversed or unreversed physical itinerary of slots. -/
theorem sum_trace_order [Fintype D] (route : List S) (T : Finset S)
    (nodup : route.Nodup) (all : ∀ i, i ∈ route) (rate : (↑(Tᶜ) : Type _) → D → ℝ) (v : ℝ) :
    (∑ f : NativeWickCount.Masked (A := D) (J := J) T,
       (∏ i : (↑(Tᶜ) : Type _), rate i (((NativeWickCount.parts T).symm f).1 i)) *
        Wick.word (Wick.equalLabel v) (itinerary route T).length
          (fun r => ((NativeWickCount.parts T).symm f).2 (traceOrder route T nodup all r))) =
    (∏ i : (↑(Tᶜ) : Type _), ∑ a, rate i a) *
      Wick.moment (Fintype.card J*v) (itinerary route T).length :=
  NativeWickCount.gaussian_mask T (traceOrder route T nodup all) rate v

end OrderedMask

abbrev Slots (w : Chip.Quad (A ⊕ J) C) :=
  Fin w.1.1.1.1 ⊕ (Fin w.1.1.2.1 ⊕ (Fin w.1.2.1 ⊕ Fin w.2.1))

/-- Native branch layout. Pad the scalar alphabet on the heat branches by
embedding disorder labels into the right summand. No check slot is added. -/
def nativeTag (w : Chip.Quad (A ⊕ J) C) : Slots w → (C ⊕ A) ⊕ J :=
  let h := fun l : A ⊕ J => l.elim (fun a => .inl (.inr a)) Sum.inr
  let r := fun l : C ⊕ (A ⊕ J) => l.elim (fun c => .inl (.inl c)) h
  Sum.elim (h ∘ w.1.1.1.2) (Sum.elim (r ∘ w.1.1.2.2)
    (Sum.elim (h ∘ w.1.2.2) (r ∘ w.2.2)))

def nativeRoute (w : Chip.Quad (A ⊕ J) C) : List (Slots w) :=
  List.ofFn (fun i => .inl i) ++ (List.ofFn (fun i => .inr (.inl i))).reverse ++
    List.ofFn (fun i => .inr (.inr (.inl i))) ++ List.ofFn (fun i => .inr (.inr (.inr i)))

omit [Fintype A] [Fintype J] [DecidableEq J] [Fintype C] in
theorem route_all (w : Chip.Quad (A ⊕ J) C) (i : Slots w) : i ∈ nativeRoute w := by
  rcases i with i | (i | (i | i)) <;> simp [nativeRoute,List.mem_ofFn]

omit [Fintype A] [Fintype J] [DecidableEq J] [Fintype C] in
theorem route_nodup (w : Chip.Quad (A ⊕ J) C) : (nativeRoute w).Nodup := by
  simp [nativeRoute,List.nodup_append,List.nodup_ofFn,List.disjoint_left,List.mem_ofFn,Function.Injective]

omit [Fintype A] [Fintype J] [DecidableEq J] [Fintype C] in
theorem native_route_labels (w : Chip.Quad (A ⊕ J) C) :
    (nativeRoute w).filterMap (fun i => heatLabel (nativeTag w i)) = fieldWord w := by
  have h (x : A ⊕ J) :
      heatLabel (x.elim (fun a => .inl (.inr a)) Sum.inr : (C ⊕ A) ⊕ J) = heatLabel x := by cases x <;> rfl
  have r (x : C ⊕ (A ⊕ J)) :
      heatLabel (x.elim (fun a => .inl (.inl a))
         (fun u => u.elim (fun a => .inl (.inr a)) Sum.inr) : (C ⊕ A) ⊕ J) = realLabel x := by
    cases x with
    | inl a => rfl
    | inr z => exact h z
  simp only [nativeRoute,fieldWord,List.filterMap_append,List.filterMap_reverse,
    List.ofFn_eq_map,List.filterMap_map,Function.comp_def,nativeTag,Sum.elim_inl,Sum.elim_inr,h,r]

def maskOf (w : Chip.Quad (A ⊕ J) C) :
    (Σ T : Finset (Slots w), NativeWickCount.Masked (A := C ⊕ A) (J := J) T) :=
  (NativeWickCount.splitWords (Slots w) (C ⊕ A) J).symm (nativeTag w)

omit [Fintype A] [Fintype J] [Fintype C] in
/-- The Wick weight which bounds the physical contour sample is precisely the
one used in the weighted masked sum. -/
theorem native_count_weight (v : ℝ) (w : Chip.Quad (A ⊕ J) C) :
    let p := maskOf w
    wickWeight v w =
      Wick.word (Wick.equalLabel v) (itinerary (nativeRoute w) p.1).length
       (fun r => ((NativeWickCount.parts p.1).symm p.2).2
         (traceOrder (nativeRoute w) p.1 (route_nodup w) (route_all w) r)) := by
  dsimp only
  have h := read_fields (nativeRoute w) (maskOf w).1 (maskOf w).2 (route_nodup w) (route_all w)
  change (nativeRoute w).filterMap (fun i => heatLabel (nativeTag w i)) = _ at h
  rw [native_route_labels] at h
  unfold wickWeight
  rw [h]
  have transport {a b : ℕ} (e : a=b) (u : Fin a → J) (w : Fin b → J)
      (eq : ∀ i, u i = w (Fin.cast e i)) :
      Wick.word (Wick.equalLabel v) a u = Wick.word (Wick.equalLabel v) b w := by
    subst b; exact congrArg _ (funext eq)
  exact transport List.length_ofFn _ _ (by intro i; simp [List.get_eq_getElem]; rfl)

/-- In the padded alphabet, a check slot has rate zero on the heat branches.
The two real branches use the actual check and disorder rate tables. -/
def nativeScalarRate (w : Chip.Quad (A ⊕ J) C) (d : A → ℝ) (q : C → ℝ)
    (i : Slots w) : C ⊕ A → ℝ :=
  match i with
  | .inl _ | .inr (.inr (.inl _)) => Sum.elim (fun _ => 0) d
  | .inr (.inl _) | .inr (.inr (.inr _)) => Sum.elim q d

omit [Fintype A] [Fintype J] [DecidableEq J] [Fintype C] in
theorem native_rates (w : Chip.Quad (A ⊕ J) C) (d : A → ℝ) (q : C → ℝ) (x : ℝ) :
    (∏ i : Slots w, (nativeTag w i).elim (nativeScalarRate w d q i) (fun _ => x)) =
      NativeWorkSum.wordWeight (Sum.elim d (fun _ => x)) (Sum.elim q (Sum.elim d (fun _ => x))) w := by
  have h (u : A ⊕ J) :
      (u.elim (fun a => .inl (.inr a)) Sum.inr : (C ⊕ A) ⊕ J).elim
          (Sum.elim (fun _ => 0) d) (fun _ => x) = u.elim d (fun _ => x) := by cases u <;> rfl
  have r (u : C ⊕ (A ⊕ J)) :
      (u.elim (fun a => .inl (.inl a))
          (fun z => z.elim (fun a => .inl (.inr a)) Sum.inr) : (C ⊕ A) ⊕ J).elim
        (Sum.elim q d) (fun _ => x) = u.elim q (Sum.elim d (fun _ => x)) := by
    rcases u with u | (u | u) <;> rfl
  simp only [Fintype.prod_sum_type,nativeTag,nativeScalarRate,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
    NativeWorkSum.wordWeight,NativeWorkSum.weights,h,r,mul_assoc]

omit [Fintype A] [Fintype J] [DecidableEq J] [Fintype C] in
/-- The actual insertion rates factor into the scalar product on the mask
complement and a common rate for each field slot. -/
theorem native_mask_rates (w : Chip.Quad (A ⊕ J) C) (d : A → ℝ) (q : C → ℝ) (x : ℝ) :
    let p := maskOf w
    NativeWorkSum.wordWeight (Sum.elim d (fun _ => x)) (Sum.elim q (Sum.elim d (fun _ => x))) w =
    (∏ i : (↑(p.1ᶜ) : Type), nativeScalarRate w d q i.val (((NativeWickCount.parts p.1).symm p.2).1 i)) *
      x^p.1.card := by
  dsimp only
  rw [← native_rates]
  let p := maskOf w
  let f := fun i => (nativeTag w i).elim (nativeScalarRate w d q i) (fun _ => x)
  have comp : (univ : Finset (Slots w)).filter (fun i => i ∉ p.1) = p.1ᶜ := by ext i; simp
  have inside : (univ : Finset (Slots w)).filter (fun i => i ∈ p.1) = p.1 := by ext i; simp
  have split := prod_filter_not_mul_prod_filter (univ : Finset (Slots w)) (fun i => i ∈ p.1) f
  rw [comp,inside] at split
  have hS : (∏ i : (↑(p.1ᶜ) : Type),f i.val) =
      ∏ i : (↑(p.1ᶜ) : Type), nativeScalarRate w d q i.val (((NativeWickCount.parts p.1).symm p.2).1 i) := by
    apply prod_congr rfl; intro i _
    have h := NativeWickCount.scalar_at p.1 p.2 i
    change nativeTag w i.val = _ at h
    simp [f,h]
  have hF : (∏ i : p.1,f i.val) = x^p.1.card := by
    have one (i : p.1) : f i.val = x := by
      have h := NativeWickCount.field_at p.1 p.2 i
      change nativeTag w i.val = _ at h
      simp [f,h]
    simp only [one,prod_const,card_univ,Fintype.card_coe]
  change (∏ i, f i) = _
  rw [← split,← prod_coe_sort (s := p.1ᶜ) (f := f),← prod_coe_sort (s := p.1) (f := f),hS,hF]

omit [Fintype A] [Fintype J] [Fintype C] in
/-- This is the actual per-history weight in the Gaussian Wick count. Heat
branches have no check contribution and the adjointed branch uses its
reversed route. -/
theorem actual_majorant (v x : ℝ) (d : A → ℝ) (q : C → ℝ) (w : Chip.Quad (A ⊕ J) C) :
    let p := maskOf w
    NativeWorkSum.wordWeight (Sum.elim d (fun _ => x)) (Sum.elim q (Sum.elim d (fun _ => x))) w *
      wickWeight v w =
    (∏ i : (↑(p.1ᶜ) : Type), nativeScalarRate w d q i.val (((NativeWickCount.parts p.1).symm p.2).1 i)) *
      x^p.1.card *
      Wick.word (Wick.equalLabel v) (itinerary (nativeRoute w) p.1).length
        (fun r => ((NativeWickCount.parts p.1).symm p.2).2
          (traceOrder (nativeRoute w) p.1 (route_nodup w) (route_all w) r)) := by
  dsimp only
  rw [native_mask_rates,native_count_weight]

/-- Sum the concrete rate tables on the physical itinerary at a fixed
mask. Zero-rate heat checks contribute zero; the Wick moment couples all
four branches. The branch simplex factors are constant on this mask. -/
theorem count_actual_mask (w : Chip.Quad (A ⊕ J) C) (T : Finset (Slots w))
    (d : A → ℝ) (q : C → ℝ) (x v : ℝ) :
    (∑ f : NativeWickCount.Masked (A := C ⊕ A) (J := J) T,
       (∏ i : Slots w, (f.val i).elim (nativeScalarRate w d q i) (fun _ => x)) *
         (let l := (nativeRoute w).filterMap (fun i => heatLabel (f.val i))
          Wick.word (Wick.equalLabel v) l.length l.get)) =
      x^T.card * (∏ i : (↑(Tᶜ) : Type), ∑ a, nativeScalarRate w d q i.val a) *
        Wick.moment (Fintype.card J*v) (itinerary (nativeRoute w) T).length := by
  have point (f : NativeWickCount.Masked (A := C ⊕ A) (J := J) T) :
      (∏ i : Slots w, (f.val i).elim (nativeScalarRate w d q i) (fun _ => x)) =
        (∏ i : (↑(Tᶜ) : Type), nativeScalarRate w d q i.val (((NativeWickCount.parts T).symm f).1 i)) * x^T.card := by
    let weight := fun i => (f.val i).elim (nativeScalarRate w d q i) (fun _ => x)
    have comp : (univ : Finset (Slots w)).filter (fun i => i ∉ T) = Tᶜ := by ext i; simp
    have inside : (univ : Finset (Slots w)).filter (fun i => i ∈ T) = T := by ext i; simp
    have h := prod_filter_not_mul_prod_filter (univ : Finset (Slots w)) (fun i => i ∈ T) weight
    rw [comp,inside,← prod_coe_sort (s := Tᶜ) (f := weight),← prod_coe_sort (s := T) (f := weight)] at h
    rw [← h]
    congr 1
    · apply prod_congr rfl; intro i _
      simp [weight,NativeWickCount.scalar_at T f i]
    · have ev (i : T) : weight i.val = x := by simp [weight,NativeWickCount.field_at T f i]
      simp only [ev,prod_const,card_univ,Fintype.card_coe]
  have eval (f : NativeWickCount.Masked (A := C ⊕ A) (J := J) T) :
      let l := (nativeRoute w).filterMap (fun i => heatLabel (f.val i))
      Wick.word (Wick.equalLabel v) l.length l.get =
        Wick.word (Wick.equalLabel v) (itinerary (nativeRoute w) T).length
          (fun i => ((NativeWickCount.parts T).symm f).2 (traceOrder (nativeRoute w) T (route_nodup w) (route_all w) i)) := by
    dsimp only
    rw [read_fields _ T f (route_nodup w) (route_all w)]
    have transport {a b : ℕ} (e : a=b) (u : Fin a → J) (w : Fin b → J)
        (eq : ∀ i, u i = w (Fin.cast e i)) :
        Wick.word (Wick.equalLabel v) a u = Wick.word (Wick.equalLabel v) b w := by
      subst b; exact congrArg _ (funext eq)
    exact transport List.length_ofFn _ _ (by intro i; simp [List.get_eq_getElem]; rfl)
  calc _ = ∑ f : NativeWickCount.Masked (A := C ⊕ A) (J := J) T, x^T.card *
        ((∏ i : (↑(Tᶜ) : Type), nativeScalarRate w d q i.val (((NativeWickCount.parts T).symm f).1 i)) *
          Wick.word (Wick.equalLabel v) (itinerary (nativeRoute w) T).length
            (fun i => ((NativeWickCount.parts T).symm f).2 (traceOrder (nativeRoute w) T (route_nodup w) (route_all w) i))) := by
        apply sum_congr rfl; intro f _
        rw [point]
        have e := eval f
        dsimp only at e ⊢
        rw [e]; ring
       _ = _ := by
        rw [← mul_sum,sum_trace_order _ _ (route_nodup w) (route_all w),mul_assoc]

/-- Integrate an actual Gaussian coefficient with the same per-history
weight as the native mask count. The spin estimate is supplied per sample. -/
theorem integrated (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] {β v : ℝ}
    (spec : PulseBath.Spectrum μ β v) (anchor : J) {t : ℝ} (ht : 0 ≤ t) (m k : ℕ) (K : Mat I)
    (checks : C → Mat I) (site : A ⊕ J → Mat I) (phys : Bool)
    (herm : (chip μ β m k K checks site).driveFreeᴴ=(chip μ β m k K checks site).driveFree)
    (w : Chip.Quad (A ⊕ J) C) (rate : ℝ) :
    let B := ‖(heat (free J m (k+1)) (-(β:ℂ))).trace‖
    0 < B →
    (∀ a b c d, OrderedIntegrals.Ordered (2*β) a → OrderedIntegrals.Ordered t b →
      OrderedIntegrals.Ordered β c → OrderedIntegrals.Ordered t d →
      ‖spinSample β t K checks site phys w a b c d‖ ≤ rate) →
    ‖(((chip μ β m k K checks site).workExpansion herm phys β t spec.beta.le ht).term w).trace/(B:ℂ)‖
        ≤ NativeWorkSum.volumes β t w * (rate*wickWeight v w) := by
  dsimp only
  intro hB spin
  have cap : ∀ a b c d, OrderedIntegrals.Ordered (2*β) a → OrderedIntegrals.Ordered t b →
      OrderedIntegrals.Ordered β c → OrderedIntegrals.Ordered t d →
      ‖NativeWorkSum.sample (chip μ β m k K checks site) phys β t w a b c d‖ ≤
        ‖(heat (free J m (k+1)) (-(β:ℂ))).trace‖*(rate*wickWeight v w) := by
    intro a b c d ha hb hc hd
    have h := bound_sample μ spec anchor m k K checks site phys w a b c d ha hc rate (spin a b c d ha hb hc hd)
    rw [norm_div,div_le_iff₀ hB] at h
    simpa only [mul_comm (rate*wickWeight v w)] using h
  have ordered {n : ℕ} {T : ℝ} (hT : 0 ≤ T) : OrderedIntegrals.Ordered T (fun _ : Fin n => 0) :=
    ⟨fun _ _ _ => le_rfl,fun _ => ⟨le_rfl,hT⟩⟩
  have pos : 0 ≤ rate*wickWeight v w := nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans (cap _ _ _ _ (ordered (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) spec.beta.le)) (ordered ht) (ordered spec.beta.le) (ordered ht))) hB
  exact NativeWorkSum.history _ herm phys spec.beta.le ht hB pos w cap

end
end MemoryProofs.NativeGaussianWork

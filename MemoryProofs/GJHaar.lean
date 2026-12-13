import MemoryProofs.GJDomain
import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJHaar
open scoped NumberField WithZero Pointwise Quaternion
open Valuation IsLocalRing Filter Topology Multiplicative MeasureTheory NumberField IsDedekindDomain
open MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJCompletion MemoryProofs.GJAdele MemoryProofs.GJReduction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 1300
variable {K : Type*} [Field K] [NumberField K]

open MeasureTheory.Measure GJDomain
section
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsAddHaarMeasure μ] [Regular μ]

theorem reflect (f : X → X) (cf : Continuous f) (add : ∀ x y, f (x+y)=f x+f y)
    (inv : Function.Involutive f) : μ.map f=μ := by
  let e : X ≃+ X := { toFun := f, invFun := f, left_inv := inv, right_inv := inv, map_add' := add }
  let w : X ≃ₜ X := { e.toEquiv with continuous_toFun := cf, continuous_invFun := cf }
  haveI : (μ.map f).IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map μ e cf cf
  haveI : (μ.map f).Regular := Regular.map w
  have twice : (μ.map f).map f=μ := by
    rw [Measure.map_map cf.measurable cf.measurable,inv.comp_self,Measure.map_id]
  have eq := isAddLeftInvariant_eq_smul_of_regular (μ.map f) μ
  have mono : Monotone (fun c : NNReal => c • μ) := by
    intro a b le
    refine Measure.le_iff.mpr fun s _ => ?_
    exact mul_le_mul_of_nonneg_right (ENNReal.coe_mono le) (zero_le (μ s))
  rcases le_total ((μ.map f).addHaarScalarFactor μ) 1 with le | le
  · have h : μ.map f ≤ μ := by
      rw [eq]
      exact (mono le).trans_eq (one_smul _ _)
    exact le_antisymm h (twice.ge.trans (Measure.map_mono h cf.measurable))
  · have h : μ ≤ μ.map f := by
      rw [eq]
      exact (one_smul _ μ).ge.trans (mono le)
    exact le_antisymm ((Measure.map_mono h cf.measurable).trans twice.le) h

omit [IsTopologicalAddGroup X] [Regular μ] in
theorem enlarge [T2Space X] (outside : ∀ D : Set X, IsCompact D → ∃ x, x ∉ D)
    {F D : Set X} (hd : IsCompact D) (le : F ⊆ D) :
    ∃ C : Set X, IsCompact C ∧ μ F < μ C := by
  obtain ⟨x,hx⟩ := outside D hd
  obtain ⟨V,hV,near⟩ := exists_compact_mem_nhds x
  let U := interior V ∩ Dᶜ
  have op : IsOpen U := isOpen_interior.inter hd.isClosed.isOpen_compl
  have pos := op.measure_pos μ ⟨x,mem_interior_iff_mem_nhds.mpr near,hx⟩
  have dis : Disjoint D U := Set.disjoint_left.mpr fun _ h k => k.2 h
  refine ⟨D ∪ V,hd.union hV,lt_of_le_of_lt (measure_mono le) ?_⟩
  apply lt_of_lt_of_le _ (measure_mono (Set.union_subset_union_right D
    (show U ⊆ V from fun _ h => interior_subset h.1)))
  rw [measure_union dis op.measurableSet]
  exact ENNReal.lt_add_right hd.measure_lt_top.ne pos.ne'
end

local instance haus : T2Space (Ad K) := by
  unfold Ad AdeleRing InfiniteAdeleRing
  infer_instance

theorem unbounded (D : Set (Space K)) (hc : IsCompact D) : ∃ x, x ∉ D := by
  letI := discrete K
  have fin : {x : diagonal K | x.val ∈ D}.Finite :=
    ((closed K).isClosedEmbedding_subtypeVal.isCompact_preimage hc).finite_of_discrete
  let j (t : K) : diagonal K := ⟨fun _ => algebraMap K _ t,fun _ _ => ⟨t,rfl⟩⟩
  have inj : Function.Injective j := by
    intro x y e
    exact AdeleRing.algebraMap_injective (𝓞 K) K (congrFun (congrArg Subtype.val e) 0)
  obtain ⟨t,ht⟩ := (fin.preimage inj.injOn).exists_not_mem
  exact ⟨(j t).val,ht⟩

theorem countable : Countable (diagonal K) := by
  letI : Countable K := Function.Injective.countable (Module.finBasis ℚ K).equivFun.injective
  exact Function.Surjective.countable (f:=fun x : Fin 4 → K =>
    (⟨fun i => algebraMap K (Ad K) (x i),fun i _ => ⟨x i,rfl⟩⟩ : diagonal K)) (by
      intro y
      choose t ht using fun i => (show ∃ t, algebraMap K (Ad K) t=y.val i from
        y.property i (Set.mem_univ i))
      exact ⟨t,Subtype.ext (funext ht)⟩)


theorem locally : LocallyCompactSpace (Space K) := by
  haveI : IsTopologicalAddGroup (FiniteAdeleRing (𝓞 K) K) :=
    by
      haveI : Fact (∀ v : HeightOneSpectrum (𝓞 K),
          IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :=
        ⟨fun _ => Valued.valuationSubring_isOpen _⟩
      exact RestrictedProduct.isTopologicalAddGroup (fun v : PrimeAt K => v.adicCompletion K)
  haveI : LocallyCompactSpace (FiniteAdeleRing (𝓞 K) K) :=
    (GJFiniteBox.compact_box (K:=K)).locallyCompactSpace_of_mem_nhds_of_addGroup
      (x:=0) ((GJFiniteBox.open_box (K:=K)).mem_nhds (show (0:FiniteAdeleRing (𝓞 K) K) ∈ GJFiniteBox.box K from fun v => (O v).zero_mem))
  haveI : LocallyCompactSpace (Ad K) := by unfold Ad AdeleRing; infer_instance
  exact Pi.locallyCompactSpace_of_finite


theorem cover [IsTotallyReal K]
    (pres : ∀ [MeasurableSpace (Space K)] [BorelSpace (Space K)] [LocallyCompactSpace (Space K)]
      (μ : Measure (Space K)) [μ.IsAddHaarMeasure] [μ.Regular],
      ∀ v ∈ oneSet K, Continuous (fun w => right w v) ∧ μ.map (fun w => right w v)=μ) :
    ∃ S : Set (Space K), IsCompact S ∧ S ⊆ oneSet K ∧
      ∀ v ∈ oneSet K, ∃ x : ℍ[K], Quaternion.normSq x=1 ∧ left x v ∈ S := by
  letI := locally (K:=K)
  letI := countable (K:=K)
  letI := discrete K
  letI : MeasurableSpace (Space K) := borel _
  letI : MeasurableSpace (diagonal K) := borel _
  letI : BorelSpace (Space K) := ⟨rfl⟩
  letI : BorelSpace (diagonal K) := ⟨rfl⟩
  let μ : Measure (Space K) := Measure.addHaar
  haveI : MeasurableVAdd (diagonal K) (Space K) := by
    constructor
    intro x
    exact (continuous_subtype_val.add continuous_const : Continuous
        (fun g : diagonal K => g.val+x)).measurable
  haveI : VAddInvariantMeasure (diagonal K) (Space K) μ := by
    constructor
    intro g s hs
    exact measure_preimage_add μ g.val s
  obtain ⟨D,hd,sub⟩ := bounded (K:=K)
  obtain ⟨C,hc,lt⟩ := enlarge μ unbounded hd sub
  apply GJCocompact.adelic (fundamental μ) hc lt
  · intro v hv
    exact (hc.isClosed.preimage (pres μ v hv).1).measurableSet.nullMeasurableSet
  · intro v hv
    rw [← Measure.map_apply (pres μ v hv).1.measurable hc.measurableSet,(pres μ v hv).2]

end
end MemoryProofs.GJHaar

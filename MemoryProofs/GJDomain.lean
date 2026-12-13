import MemoryProofs.GJFiniteBox
import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJDomain
open scoped Classical NumberField WithZero Pointwise Quaternion
open IsLocalRing Filter Topology Multiplicative MeasureTheory NumberField IsDedekindDomain
open MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJCompletion MemoryProofs.GJAdele MemoryProofs.GJReduction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 1300
variable {K : Type*} [Field K] [NumberField K]

open GJFiniteBox InfiniteAdeleRing InfinitePlace.Completion ZSpan
local notation "E" => ringEquiv_mixedSpace K
local notation "b" => mixedEmbedding.latticeBasis K

def tile (K : Type*) [Field K] [NumberField K] : Set (Ad K) :=
  {a | ringEquiv_mixedSpace K a.1 ∈ fundamentalDomain (mixedEmbedding.latticeBasis K) ∧ a.2 ∈ box K}

theorem pick (a : Ad K) : ∃ t : K, a+algebraMap K _ t ∈ tile K := by
  obtain ⟨y,h⟩ := GJFiniteBox.reduce a.2
  let z := E (a.1-algebraMap K _ y)
  obtain ⟨u,hu⟩ := (mixedEmbedding.mem_span_latticeBasis K).mp (floor b z).property
  change mixedEmbedding K (algebraMap (𝓞 K) K u)=(floor b z).val at hu
  refine ⟨-(y+algebraMap (𝓞 K) K u),?_,?_⟩
  · change E (a.1+algebraMap K (InfiniteAdeleRing K) (-(y+algebraMap (𝓞 K) K u))) ∈ _
    rw [map_neg,← sub_eq_add_neg,map_add,← sub_sub,_root_.map_sub,
      ← mixedEmbedding_eq_algebraMap_comp,hu]
    exact fract_mem_fundamentalDomain b z
  · intro v
    change a.2 v+algebraMap K (L v) (-(y+algebraMap (𝓞 K) K u)) ∈ O v
    rw [map_neg,← sub_eq_add_neg,map_add,← sub_sub]
    exact (O v).toSubring.sub_mem (h v) (algebraMap (𝓞 K) (O v) u).property

theorem unique {a : Ad K} (ha : a ∈ tile K) {t : K}
    (ht : a+algebraMap K _ t ∈ tile K) : t=0 := by
  have mem : t ∈ (algebraMap (𝓞 K) K).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    have h : a.2 v + algebraMap K (L v) t ∈ O v := ht.2 v
    have p := (O v).toSubring.sub_mem h (ha.2 v)
    rw [add_sub_cancel_left] at p
    rw [← v.valuedAdicCompletion_eq_valuation']
    exact p
  obtain ⟨u,hu⟩ := mem
  have lat : mixedEmbedding K t ∈ Submodule.span ℤ (Set.range b) :=
    (mixedEmbedding.mem_span_latticeBasis K).mpr ⟨u,congrArg (mixedEmbedding K) hu⟩
  have l := fract_eq_self.mpr ht.1
  change fract b (E (a.1+algebraMap K _ t))=E (a.1+algebraMap K _ t) at l
  rw [map_add,← mixedEmbedding_eq_algebraMap_comp,fract_add_ZSpan _ _ lat,
    fract_eq_self.mpr ha.1] at l
  exact (map_eq_zero_iff _ (mixedEmbedding K).injective).mp (add_eq_left.mp l.symm)

omit [NumberField K] in
theorem continuous_mixed : Continuous (E) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact (isometry_extensionEmbedding_of_isReal i.property).continuous.comp (continuous_apply i.val)
  · apply continuous_pi
    intro i
    exact (isometry_extensionEmbedding i.val).continuous.comp (continuous_apply i.val)

omit [NumberField K] in
theorem continuous_inverse : Continuous (E).symm := by
  apply continuous_pi
  intro v
  by_cases h : v.IsReal
  · apply (isometry_extensionEmbedding_of_isReal h).isEmbedding.continuous_iff.mpr
    convert (continuous_apply (⟨v,h⟩ : {v : InfinitePlace K // v.IsReal})).comp
      (continuous_fst (X:=({v : InfinitePlace K // v.IsReal} → ℝ))) using 1
    funext x
    exact congrFun (congrArg Prod.fst ((E).apply_symm_apply x)) ⟨v,h⟩
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp h
    apply (isometry_extensionEmbedding v).isEmbedding.continuous_iff.mpr
    convert (continuous_apply (⟨v,hc⟩ : {v : InfinitePlace K // v.IsComplex})).comp
      (continuous_snd (Y:=({v : InfinitePlace K // v.IsComplex} → ℂ))) using 1
    funext x
    exact congrFun (congrArg Prod.snd ((E).apply_symm_apply x)) ⟨v,hc⟩


def cell (K : Type*) [Field K] [NumberField K] : Set (Space K) := {x | ∀ i, x i ∈ tile K}

theorem select (x : Space K) : ∃! g : diagonal K, g +ᵥ x ∈ cell K := by
  choose y hy using fun i => pick (x i)
  let g : diagonal K := ⟨fun i => algebraMap K _ (y i),fun i _ => ⟨y i,rfl⟩⟩
  refine ⟨g,fun i => ?_,fun h hh => ?_⟩
  · change algebraMap K _ (y i)+x i ∈ tile K
    rw [add_comm]; exact hy i
  · apply Subtype.ext
    funext i
    obtain ⟨t,ht⟩ := h.property i (Set.mem_univ i)
    have e : x i+algebraMap K _ (y i)+algebraMap K _ (t-y i) ∈ tile K := by
      rw [map_sub,ht,show x i+algebraMap K _ (y i)+(h.val i-algebraMap K _ (y i))=h.val i+x i by abel]
      exact hh i
    have z := sub_eq_zero.mp (unique (hy i) e)
    exact ht.symm.trans (congrArg (algebraMap K (Ad K)) z)

theorem bounded : ∃ D : Set (Space K), IsCompact D ∧ cell K ⊆ D := by
  let U := closure (fundamentalDomain b)
  have hU : IsCompact U := (fundamentalDomain_isBounded b).isCompact_closure
  let T := (E).symm '' U
  refine ⟨Set.univ.pi fun _ => T ×ˢ box K,isCompact_univ_pi fun _ =>
    (hU.image continuous_inverse).prod compact_box,?_⟩
  intro x hx i _
  exact ⟨⟨_,subset_closure (hx i).1,(E).symm_apply_apply _⟩,(hx i).2⟩

theorem fundamental [MeasurableSpace (Space K)] [BorelSpace (Space K)]
    (μ : Measure (Space K)) : IsAddFundamentalDomain (diagonal K) (cell K) μ := by
  apply IsAddFundamentalDomain.mk' _ (select (K:=K))
  apply MeasurableSet.nullMeasurableSet
  unfold cell
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  have f : Continuous (fun x : Space K => E (x i).1) :=
    continuous_mixed.comp (continuous_fst.comp (continuous_apply i))
  have g : Continuous (fun x : Space K => (x i).2) :=
    continuous_snd.comp (continuous_apply i)
  exact (f.measurable (fundamentalDomain_measurableSet b)).inter (open_box.preimage g).measurableSet

end
end MemoryProofs.GJDomain

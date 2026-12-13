import MemoryProofs.GJQuaternion
import Mathlib.NumberTheory.NumberField.AdeleRing
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField

namespace MemoryProofs.GJAdele
open MemoryProofs.GJQuaternion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000
variable (K : Type*) [Field K] [NumberField K]

abbrev Ad := AdeleRing (𝓞 K) K

def window : Set (Ad K) :=
  {x | (∀ v : InfinitePlace K, ‖x.1 v‖ < 1) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), x.2 v ∈ v.adicCompletionIntegers K)}

theorem window_open : IsOpen (window K) := by
  have a : IsOpen {x : InfiniteAdeleRing K | ∀ v, ‖x v‖ < 1} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun v => isOpen_lt (continuous_apply v).norm continuous_const
  have b : IsOpen {x : FiniteAdeleRing (𝓞 K) K | ∀ v, x v ∈ v.adicCompletionIntegers K} :=
    RestrictedProduct.isOpen_forall_mem (A:=fun v : HeightOneSpectrum (𝓞 K) =>
      (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
      (fun v => Valued.valuationSubring_isOpen _)
  exact (a.preimage continuous_fst).inter (b.preimage continuous_snd)

theorem zero_window : 0 ∈ window K := by
  constructor
  · intro v
    change ‖(0 : v.Completion)‖ < 1
    simp
  · intro v
    exact (v.adicCompletionIntegers K).zero_mem

theorem isolated (x : K) (h : algebraMap K (Ad K) x ∈ window K) : x=0 := by
  have int : x ∈ (algebraMap (𝓞 K) K).range := by
    apply mem_integers_of_valuation_le_one
    intro v
    have j := h.2 v
    rw [AdeleRing.algebraMap_snd_apply,mem_adicCompletionIntegers] at j
    simpa only [adicCompletion,Valued.valuedCompletion_apply] using j
  obtain ⟨y,rfl⟩ := int
  have small (v : InfinitePlace K) : v (y:K)<1 := by
    have e := h.1 v
    rw [AdeleRing.algebraMap_fst_apply,InfinitePlace.Completion.norm_coe] at e
    exact e
  by_contra ne
  let w := Classical.arbitrary (InfinitePlace K)
  have yn : y ≠ 0 := by intro eq; exact ne (by rw [eq,map_zero])
  exact not_le_of_gt (small w) (InfinitePlace.one_le_of_lt_one yn (fun z _ => small z))

def diagonal : AddSubgroup (Fin 4 → Ad K) :=
  AddSubgroup.pi Set.univ (fun _ => AdeleRing.principalSubgroup (𝓞 K) K)

theorem discrete : DiscreteTopology (diagonal K) := by
  apply discreteTopology_of_isOpen_singleton_zero
  have e : ({0} : Set (diagonal K)) = ⋂ i : Fin 4, {x | x.val i ∈ window K} := by
    ext x
    rw [Set.mem_singleton_iff,Set.mem_iInter]
    constructor
    · rintro rfl i
      exact zero_window K
    · intro hx
      apply Subtype.ext
      funext i
      obtain ⟨y,hy⟩ := x.property i (Set.mem_univ i)
      have h : algebraMap K (Ad K) y ∈ window K := hy.symm ▸ (show x.val i ∈ window K from hx i)
      exact hy.symm.trans ((congrArg _ (isolated K y h)).trans (map_zero _))
  rw [e]
  exact isOpen_iInter_of_finite fun i => (window_open K).preimage
    ((continuous_apply i).comp continuous_subtype_val)


local instance haus : T2Space (Ad K) := by
  unfold Ad AdeleRing InfiniteAdeleRing
  infer_instance

theorem closed : IsClosed (diagonal K : Set (Fin 4 → Ad K)) := by
  letI := discrete K
  exact AddSubgroup.isClosed_of_discrete

variable {K} {a b : K}

def embed (x : B a b) : Fin 4 → Ad K :=
  fun i => algebraMap K (Ad K) (QuaternionAlgebra.equivTuple a 0 b x i)

theorem image_mem (x : B a b) : embed x ∈ diagonal K :=
  fun _ _ => ⟨_,rfl⟩

theorem embed_inj : Function.Injective (embed (a:=a) (b:=b)) :=
  fun _ _ eq => (QuaternionAlgebra.equivTuple a 0 b).injective
    (funext fun i => AdeleRing.algebraMap_injective _ _ (congrFun eq i))

/-- Any discrete subset of the rational quaternions, including the
arithmetic group, has closed image in the four adelic coordinates. -/
theorem closed_embedding {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (j : X → B a b) (inj : Function.Injective j) :
    Topology.IsClosedEmbedding (fun x => embed (j x)) := by
  letI := discrete K
  let f : X → diagonal K := fun x => ⟨_,image_mem (j x)⟩
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_of_discreteTopology (embed_inj.comp inj)
  intro s _
  have h := (closed K).isClosedMap_subtype_val _ (isClosed_discrete (f '' s))
  rw [Set.image_image] at h
  exact h

variable {L O : Type*} [Field L] [CommRing O] (A : Arithmetic a b L O)

def arithmetic (g : A.group) := embed g.val.val

theorem arithmetic_closed [TopologicalSpace A.group] [DiscreteTopology A.group] :
    Topology.IsClosedEmbedding (arithmetic A) :=
  closed_embedding (fun g : A.group => g.val.val)
    (fun _ _ h => Subtype.ext (Units.ext h))

end
end MemoryProofs.GJAdele

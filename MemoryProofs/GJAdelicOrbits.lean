import MemoryProofs.GJCocompact
import MemoryProofs.GJDeck

namespace MemoryProofs.GJAdelicOrbits
open NumberField IsDedekindDomain MeasureTheory MulAction IsLocalRing
open MemoryProofs.GJQuaternion MemoryProofs.GJAdele MemoryProofs.GJReduction
open MemoryProofs.GJTree MemoryProofs.GJThree
open scoped NumberField Quaternion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 1000
variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

def arch (K : Type*) [Field K] [NumberField K] : Set (InfiniteAdeleRing K) :=
  Set.univ.pi fun v : InfinitePlace K => Metric.closedBall (0 : v.Completion) 1

omit [IsTotallyReal K] in
theorem compact_arch : IsCompact (arch K) := by
  apply isCompact_univ_pi
  intro v
  have e := InfinitePlace.Completion.isometry_extensionEmbedding v
  have c := e.isClosedEmbedding.isCompact_preimage (isCompact_closedBall
    (InfinitePlace.Completion.extensionEmbedding v 0) 1)
  convert c using 1
  ext y
  simp only [Set.mem_preimage,Metric.mem_closedBall,e.dist_eq]

theorem arch_bound (x : B (-1:K) (-1)) (h : nrd x=1) (i : Fin 4) :
    (embed x i).1 ∈ arch K := by
  intro v _
  rw [Metric.mem_closedBall,dist_zero_right]
  let σ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)
  have val (y : K) : ‖(algebraMap K (Ad K) y).1 v‖ = ‖σ y‖ := by
    rw [AdeleRing.algebraMap_fst_apply,InfinitePlace.Completion.norm_coe]
    exact (InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal v) y).symm
  rw [embed,val,Real.norm_eq_abs]
  have eq := congrArg σ h
  simp only [nrd,map_sub,map_add,map_mul,map_neg,map_one,map_pow] at eq
  fin_cases i <;> simp [QuaternionAlgebra.equivTuple,abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (σ x.re),sq_nonneg (σ x.imI),sq_nonneg (σ x.imJ),sq_nonneg (σ x.imK)]

omit [IsTotallyReal K] in
/-- The only double-coset inputs are a continuous discrete label on
the adelic norm-one locus and separation of vertex orbits. The label
may have infinite codomain before the compactness argument. -/
theorem finite_labels {Z : Type*} [TopologicalSpace Z] [DiscreteTopology Z]
    (q : oneSet K → Z) (cont : Continuous q)
    (inv : ∀ (g : ℍ[K]) (v : oneSet K) (_ : Quaternion.normSq g=1)
      (hv : left g v.val ∈ oneSet K), q ⟨_,hv⟩=q v)
    {S : Set (Space K)} (hc : IsCompact S) (sub : S ⊆ oneSet K)
    (cover : ∀ v ∈ oneSet K, ∃ x : ℍ[K], Quaternion.normSq x=1 ∧ left x v ∈ S) :
    (Set.range q).Finite := by
  letI := isCompact_iff_compactSpace.mp hc
  let f : S → oneSet K := fun x => ⟨_,sub x.property⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  apply ((isCompact_range (cont.comp cf)).finite_of_discrete).subset
  rintro _ ⟨v,rfl⟩
  obtain ⟨g,hg,mem⟩ := cover _ v.property
  exact ⟨⟨_,mem⟩,inv g v hg (sub mem)⟩


variable {L O D : Type*} [Field L] [CharZero L] [CommRing O] [IsLocalRing O]
  [IsDomain O] [CharZero O] [IsNoetherianRing O] [Finite (ResidueField O)]
  [CharP (ResidueField O) 3] (A : Arithmetic (-1:K) (-1) L O)
  {E : D → Type*} [∀ i, Field (E i)] (P : ∀ i, Place (-1:K) (-1) (E i))
  [Fintype D]
  [MeasurableSpace (Space K)] [MeasurableSpace (diagonal K)]
  [Countable (diagonal K)] [MeasurableVAdd (diagonal K) (Space K)]
  {μ : Measure (Space K)} [VAddInvariantMeasure (diagonal K) (Space K) μ]

local notation "Y" => orbitRel.Quotient (Arithmetic.group A) (Vertices P)

/-- Use the actual closed diagonal embedding, the compact infinite
box and the additive volume criterion in the vertex-table theorem. -/
theorem table {F C : Set (Space K)}
    (fund : IsAddFundamentalDomain (diagonal K) F μ) (hc : IsCompact C)
    (large : μ F < μ C)
    (meas : ∀ v ∈ oneSet K, NullMeasurableSet ((fun w => right w v) ⁻¹' C) μ)
    (vol : ∀ v ∈ oneSet K, μ ((fun w => right w v) ⁻¹' C)=μ C)
    {Z : Type*} [TopologicalSpace Z] [DiscreteTopology Z]
    (q : oneSet K → Z) (cont : Continuous q)
    (inv : ∀ (g : ℍ[K]) (v : oneSet K) (_ : Quaternion.normSq g=1)
      (hv : left g v.val ∈ oneSet K), q ⟨_,hv⟩=q v)
    (sector : Y → D → Bool) (extend : Y → oneSet K)
    (separate : ∀ x y, sector x=sector y → q (extend x)=q (extend y) → x=y)
    (B₀ : Vertices P → Set (FiniteAdeleRing (𝓞 K) K)) (compact : ∀ v, IsCompact (B₀ v))
    (bound : ∀ (v : Vertices P) (g : A.group), g • v=v → ∀ i, (arithmetic A g i).2 ∈ B₀ v)
    (unram : maximalIdeal O=Ideal.span {(3:O)}) {m n : ℕ} (hm : 1 ≤ m) (le : m ≤ n) :
    Finite (orbitRel.Quotient (A.Gamma m) (Vertices P)) ∧ Finite (GJDeck.Deck A m n) ∧
    ∃ (t : orbitRel.Quotient (A.Gamma m) (Vertices P) → Vertices P)
      (e : orbitRel.Quotient (A.Gamma m) (Vertices P) × GJDeck.Deck A m n ≃
        orbitRel.Quotient (A.Gamma n) (Vertices P)),
      ∀ i (g : A.Gamma m), e (i,GJDeck.project A m n g)=GJDeck.orbit A n (g • t i) := by
  classical
  obtain ⟨S,cs,sub,cover⟩ := GJCocompact.adelic fund hc large meas vol
  letI := (finite_labels q cont inv cs sub cover).to_subtype
  let f : Y → (D → Bool) × Set.range q := fun y => (sector y,⟨_,extend y,rfl⟩)
  have inj : Function.Injective f := by
    intro i j h
    exact separate i j (congrArg Prod.fst h) (congrArg (fun a => a.2.val) h)
  letI := Finite.of_injective f inj
  letI : TopologicalSpace Y := ⊥
  letI : DiscreteTopology Y := ⟨rfl⟩
  letI : TopologicalSpace A.group := ⊥
  letI : DiscreteTopology A.group := ⟨rfl⟩
  let box (v : Vertices P) : Set (Space K) :=
    Set.univ.pi (fun _ => (arch K) ×ˢ B₀ v)
  refine GJDeck.vertex_levels A P (fun x : Y => x.out) ?_ (fun _ => isOpen_discrete _)
    (arithmetic A) (arithmetic_closed A) box ?_ ?_ unram hm le
  · intro v
    exact ⟨Quotient.mk _ v,orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _).symm)⟩
  · intro v
    exact isCompact_univ_pi fun _ => compact_arch.prod (compact v)
  · intro v g h i _
    exact ⟨arch_bound _ g.property.1 i,bound v g ((stabilizer_test A P v g).mpr h) i⟩

end
end MemoryProofs.GJAdelicOrbits

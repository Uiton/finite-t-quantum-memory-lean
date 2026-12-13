import MemoryProofs.GJTree

namespace MemoryProofs.GJOrbits
open MulAction MemoryProofs.GJTree MemoryProofs.GJThree MemoryProofs.GJQuaternion
open IsLocalRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

section Compact
variable {G V C W : Type*} [Group G] [MulAction G V]
  [TopologicalSpace C] [CompactSpace C] [TopologicalSpace W]

/-- The compact parameter space only needs to cover the orbits.
Openness of the vertex classes gives a finite orbit table. -/
theorem finite_reps (p : C → V)
    (cover : ∀ v, ∃ c, ∃ g : G, g • p c=v)
    (op : ∀ c, IsOpen {t | ∃ g : G, g • p c=p t}) :
    ∃ s : Finset C, ∀ v, ∃ c ∈ s, ∃ g : G, g • p c=v := by
  have all : Set.univ ⊆ ⋃ c, {t | ∃ g : G, g • p c=p t} :=
    fun t _ => Set.mem_iUnion.mpr ⟨t,1,one_smul _ _⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ op all
  refine ⟨s,fun v => ?_⟩
  obtain ⟨t,g,h⟩ := cover v
  obtain ⟨c,e⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ t))
  obtain ⟨hc,y,hy⟩ := Set.mem_iUnion.mp e
  exact ⟨c,hc,g*y,by rw [mul_smul,hy,h]⟩

theorem finite_stabilizer [TopologicalSpace G] [DiscreteTopology G] (v : V) (d : G → W)
    (emb : Topology.IsClosedEmbedding d) (s : Set W) (compact : IsCompact s)
    (bound : ∀ g : G, g • v=v → d g ∈ s) : Finite (stabilizer G v) := by
  apply Set.finite_coe_iff.mpr
  exact (emb.isCompact_preimage compact).finite_of_discrete.subset (fun g h => bound g h)

variable {Q : Type*} [Group Q]

/-- A table of representatives for the kernel is obtained by acting
on the old table by one lift of each element of the finite image. -/
theorem kernel_reps (ρ : G →* Q) {I : Type*} (p : I → V)
    (all : ∀ v, ∃ i, ∃ g : G, g • p i=v) :
    ∃ t : I × ρ.range → V, ∀ v, ∃ i, ∃ g : ρ.ker, g • t i=v := by
  let lift (q : ρ.range) := q.property.choose
  refine ⟨fun i => lift i.2 • p i.1,fun v => ?_⟩
  obtain ⟨i,g,rfl⟩ := all v
  let q := ρ.rangeRestrict g
  have e : ρ (lift q)=ρ g := q.property.choose_spec
  refine ⟨(i,q),⟨g*(lift q)⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]⟩,?_⟩
  change (g*(lift q)⁻¹) • (lift q • p i)=_
  rw [mul_smul,inv_smul_smul]

/-- After deduplication, quotient representatives are unique up to
the kernel. This does not require the ambient action to be free. -/
theorem orbit_table {I : Type*} [Finite I] (p : I → V)
    (cover : ∀ v, ∃ i, ∃ g : G, g • p i=v) :
    Finite (orbitRel.Quotient G V) ∧
    ∃ t : orbitRel.Quotient G V → V,
      (∀ v, ∃ i, ∃ g : G, g • t i=v) ∧
      ∀ i j (g h : G), g • t i=h • t j → i=j := by
  let r := orbitRel G V
  let f (i : I) := Quotient.mk r (p i)
  have sur : Function.Surjective f := by
    intro q
    obtain ⟨i,g,e⟩ := cover q.out
    exact ⟨i,(Quotient.sound (show r (p i) q.out from
      orbitRel_apply.mpr ⟨g⁻¹,by dsimp; rw [← e,inv_smul_smul]⟩)).trans q.out_eq⟩
  refine ⟨Finite.of_surjective _ sur,Quotient.out,?_,?_⟩
  · intro v
    exact ⟨Quotient.mk r v,orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _).symm)⟩
  · intro i j g h eq
    have t : r i.out j.out := orbitRel_apply.mpr ⟨g⁻¹*h,by dsimp; rw [mul_smul,← eq,inv_smul_smul]⟩
    exact i.out_eq.symm.trans ((Quotient.sound t).trans j.out_eq)

end Compact


variable {K L O D : Type*} [Field K] [Field L] [CharZero L] [CommRing O] [IsLocalRing O]
  [IsDomain O] [CharZero O] [CharP (ResidueField O) 3]
  {a b : K} (A : Arithmetic a b L O)
  {E : D → Type*} [∀ i, Field (E i)] (P : ∀ i, Place a b (E i))

theorem free (unram : maximalIdeal O=Ideal.span {(3:O)}) {n : ℕ} (hn : 1 ≤ n)
    (v : Vertices P) (finite : Finite (stabilizer A.group v))
    (g h : A.Gamma n) (eq : g • v=h • v) : g=h := by
  have fixed : (g⁻¹*h).val ∈ stabilizer A.group v := by
    change (g⁻¹*h) • v=v
    rw [mul_smul,← eq,inv_smul_smul]
  let u : stabilizer A.group v := ⟨_,fixed⟩
  obtain ⟨k,hk,pow⟩ := (isOfFinOrder_of_finite u).exists_pow_eq_one
  apply inv_mul_eq_one.mp
  apply A.no_torsion unram hn _ hk
  apply Subtype.ext
  rw [Subgroup.coe_pow,Subgroup.coe_one]
  simpa only [Subgroup.coe_pow,Subgroup.coe_one] using congrArg (fun a : stabilizer A.group v => a.val) pow

variable [IsNoetherianRing O] [Finite (ResidueField O)]

/-- Orbit and stabilizer conclusion at every positive level. The two
compactness inputs are separated from the arithmetic proof of freeness. -/
theorem vertices {C W : Type*} [TopologicalSpace C] [CompactSpace C] [TopologicalSpace W]
    [TopologicalSpace A.group] [DiscreteTopology A.group]
    (p : C → Vertices P) (cover : ∀ v, ∃ c, ∃ g : A.group, g • p c=v)
    (op : ∀ c, IsOpen {t | ∃ g : A.group, g • p c=p t})
    (d : A.group → W) (emb : Topology.IsClosedEmbedding d)
    (s : Vertices P → Set W) (compact : ∀ v, IsCompact (s v))
    (bound : ∀ (v : Vertices P) (g : A.group),
      (∀ i, let k := ((P i).frame (v i))⁻¹*localMatrix A (P i) g*(P i).frame (v i)
            (∀ j l, k.val j l ∈ (P i).R) ∧ (∀ j l, k.inv j l ∈ (P i).R)) → d g ∈ s v)
    (unram : maximalIdeal O=Ideal.span {(3:O)}) {n : ℕ} (hn : 1 ≤ n) :
    Finite (orbitRel.Quotient (A.Gamma n) (Vertices P)) ∧
    ∃ t : orbitRel.Quotient (A.Gamma n) (Vertices P) → Vertices P,
      Function.Bijective (fun q : orbitRel.Quotient (A.Gamma n) (Vertices P) × A.Gamma n =>
        q.2 • t q.1) := by
  classical
  obtain ⟨r,hr⟩ := finite_reps p cover op
  obtain ⟨u,hu⟩ := kernel_reps (reduction A.atThree n) (fun i : ↥r => p i) (by
    intro v
    obtain ⟨c,hc,g,e⟩ := hr v
    exact ⟨⟨c,hc⟩,g,e⟩)
  letI := finite_factor O n
  obtain ⟨f,t,ht,sep⟩ := orbit_table u hu
  refine ⟨f,t,?_,?_⟩
  · rintro ⟨i,g⟩ ⟨j,h⟩ eq
    obtain rfl := sep i j g h eq
    have small := finite_stabilizer (t i) d emb _ (compact _) (fun g hg =>
      bound _ g ((stabilizer_test A P _ g).mp hg))
    exact Prod.ext rfl (free A P unram hn (t i) small g h eq)
  · intro v
    obtain ⟨i,g,hg⟩ := ht v
    exact ⟨(i,g),hg⟩

end
end MemoryProofs.GJOrbits

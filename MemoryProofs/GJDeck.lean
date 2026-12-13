import MemoryProofs.GJDescent

namespace MemoryProofs.GJDeck
open MulAction MemoryProofs.GJQuaternion MemoryProofs.GJThree
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {K L O V I : Type*} [Field K] [Field L] [CommRing O] [IsLocalRing O]
  {a b : K} (A : Arithmetic a b L O) [MulAction A.group V] {m n : ℕ}

abbrev Deck (m n : ℕ) := (deeper A.atThree m n).range

def project (m n : ℕ) : A.Gamma m →* Deck A m n :=
  (deeper A.atThree m n).rangeRestrict

def orbit (n : ℕ) (v : V) : orbitRel.Quotient (A.Gamma n) V :=
  Quotient.mk (orbitRel (A.Gamma n) V) v

theorem same {x y : V} (g h : A.Gamma m) (eq : project A m n g=project A m n h)
    (e : x=h • y) : orbit A n (g • y)=orbit A n x := by
  have mem : (g*h⁻¹).val ∈ A.Gamma n := (deeper_kernel A.atThree m n _).mp
    (show project A m n (g*h⁻¹)=1 by rw [map_mul,map_inv,eq,mul_inv_cancel])
  apply Quotient.sound
  apply orbitRel_apply.mpr
  refine ⟨⟨_,mem⟩,?_⟩
  change (g*h⁻¹) • x=g • y
  rw [e,mul_smul,inv_smul_smul]

/-- The label of a vertex (or any free face orbit) at a deeper level
consists of exactly one base-table index and one finite group element. -/
theorem table (le : m ≤ n) (t : I → V)
    (ht : Function.Bijective (fun q : I × A.Gamma m => q.2 • t q.1)) :
    ∃ e : I × Deck A m n ≃ orbitRel.Quotient (A.Gamma n) V,
      ∀ i (g : A.Gamma m), e (i,project A m n g)=orbit A n (g • t i) := by
  classical
  let rep (q : Deck A m n) := q.property.choose
  have val (q : Deck A m n) : project A m n (rep q)=q := Subtype.ext q.property.choose_spec
  let f (x : I × Deck A m n) := orbit A n (rep x.2 • t x.1)
  have eq (i : I) (g : A.Gamma m) : f (i,project A m n g)=orbit A n (g • t i) :=
    same A _ _ (val _) rfl
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,eq⟩
  · rintro ⟨i,q⟩ ⟨j,r⟩ h
    obtain ⟨s,hs⟩ := orbitRel_apply.mp (Quotient.exact h)
    let k : A.Gamma m := ⟨s.val,level_le A.atThree le s.property⟩
    have zero : project A m n k=1 := (deeper_kernel A.atThree m n k).mpr s.property
    have pair : (j,k*rep r)=(i,rep q) := ht.1 (by
      change (k*rep r) • t j=rep q • t i
      rw [mul_smul]
      exact hs)
    have z := congrArg (fun a : I × A.Gamma m => project A m n a.2) pair
    simp only [map_mul,zero,one_mul,val] at z
    have ij : i=j := congrArg Prod.fst pair.symm
    exact Prod.ext ij z.symm
  · intro x
    obtain ⟨⟨i,g⟩,h⟩ := ht.2 x.out
    change g • t i=x.out at h
    exact ⟨(i,project A m n g),(eq i g).trans (by rw [h]; exact x.out_eq)⟩

/-- At a lower incidence representative v, the lifted endpoint
is δ • y. The row in the cover is indexed by right multiplication. -/
theorem right_translation (g δ : A.Gamma m) (v y : V) (inc : δ • y=v)
    (t : I → V) (e : I × Deck A m n ≃ orbitRel.Quotient (A.Gamma n) V)
    (chart : ∀ i (h : A.Gamma m), e (i,project A m n h)=orbit A n (h • t i))
    (i : I) (base : y=t i) :
    e (i,project A m n g*project A m n δ)=orbit A n (g • v) := by
  rw [← map_mul,chart,mul_smul,← base,inc]


open MemoryProofs.GJOrbits MemoryProofs.GJTree IsLocalRing
variable {D : Type*} {E : D → Type*} [∀ i, Field (E i)] (P : ∀ i, Place a b (E i))
  [IsNoetherianRing O] [Finite (ResidueField O)] [CharZero L] [IsDomain O]
  [CharZero O] [CharP (ResidueField O) 3]

theorem vertex_levels {C W : Type*} [TopologicalSpace C] [CompactSpace C] [TopologicalSpace W]
    [TopologicalSpace A.group] [DiscreteTopology A.group]
    (p : C → Vertices P) (cover : ∀ v, ∃ c, ∃ g : A.group, g • p c=v)
    (op : ∀ c, IsOpen {t | ∃ g : A.group, g • p c=p t})
    (d : A.group → W) (emb : Topology.IsClosedEmbedding d)
    (s : Vertices P → Set W) (compact : ∀ v, IsCompact (s v))
    (bound : ∀ (v : Vertices P) (g : A.group),
      (∀ i, let k := ((P i).frame (v i))⁻¹*localMatrix A (P i) g*(P i).frame (v i)
            (∀ j l, k.val j l ∈ (P i).R) ∧ (∀ j l, k.inv j l ∈ (P i).R)) → d g ∈ s v)
    (unram : maximalIdeal O=Ideal.span {(3:O)}) (hm : 1 ≤ m) (le : m ≤ n) :
    Finite (orbitRel.Quotient (A.Gamma m) (Vertices P)) ∧ Finite (Deck A m n) ∧
    ∃ (t : orbitRel.Quotient (A.Gamma m) (Vertices P) → Vertices P)
      (e : orbitRel.Quotient (A.Gamma m) (Vertices P) × Deck A m n ≃
        orbitRel.Quotient (A.Gamma n) (Vertices P)),
      ∀ i (g : A.Gamma m), e (i,project A m n g)=orbit A n (g • t i) := by
  obtain ⟨fin,t,ht⟩ := vertices A P p cover op d emb s compact bound unram hm
  exact ⟨fin,finite_image A.atThree m n,t,table A le t ht⟩

end
end MemoryProofs.GJDeck

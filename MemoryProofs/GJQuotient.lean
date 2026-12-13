import MemoryProofs.GJVolume

namespace MemoryProofs.GJQuotient
open scoped NumberField WithZero Quaternion
open NumberField IsLocalRing MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJQuaternion
open MemoryProofs.GJTree MemoryProofs.GJHamilton MemoryProofs.GJCompletion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1500
variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ} (A : Data I d K)

open IsDedekindDomain MeasureTheory MulAction MemoryProofs.GJAdele MemoryProofs.GJReduction MemoryProofs.GJThree
open MemoryProofs.GJActual
variable (ev : ∀ i, Even (d i))
local notation "H" => group A
local notation "P" => GJActual.places A ev
local notation "Y" => orbitRel.Quotient (Arithmetic.group H) (Vertices P)

open GJAdelicOrbits

/-- No measure, fundamental domain or compact cover parameter is supplied. -/
theorem table {Z : Type*} [TopologicalSpace Z] [DiscreteTopology Z]
    (q : oneSet K → Z) (cont : Continuous q)
    (inv : ∀ (g : ℍ[K]) (v : oneSet K) (_ : Quaternion.normSq g=1)
      (hv : left g v.val ∈ oneSet K), q ⟨_,hv⟩=q v)
    (sector : Y → I → Bool) (extend : Y → oneSet K)
    (separate : ∀ x y, sector x=sector y → q (extend x)=q (extend y) → x=y)
    (B₀ : Vertices P → Set (FiniteAdeleRing (𝓞 K) K)) (compact : ∀ v, IsCompact (B₀ v))
    (bound : ∀ (v : Vertices P) (g : (group A).group), g • v=v → ∀ i, (arithmetic H g i).2 ∈ B₀ v)
    {m n : ℕ} (hm : 1 ≤ m) (le : m ≤ n) :
    Finite (orbitRel.Quotient ((group A).Gamma m) (Vertices P)) ∧ Finite (GJDeck.Deck H m n) ∧
    ∃ (t : orbitRel.Quotient ((group A).Gamma m) (Vertices P) → Vertices P)
      (e : orbitRel.Quotient ((group A).Gamma m) (Vertices P) × GJDeck.Deck H m n ≃
        orbitRel.Quotient ((group A).Gamma n) (Vertices P)),
      ∀ i (g : (group A).Gamma m), e (i,GJDeck.project H m n g)=GJDeck.orbit H n (g • t i) := by
  letI := A.real
  letI := three_char A
  letI := three_finite A
  letI := zero_char A.three
  letI := pid A.three
  classical
  obtain ⟨S,cs,sub,cover⟩ := GJVolume.compact (K:=K)
  letI := (finite_labels q cont inv cs sub cover).to_subtype
  let f : Y → (I → Bool) × Set.range q := fun y => (sector y,⟨_,extend y,rfl⟩)
  have inj : Function.Injective f := by
    intro i j h
    exact separate i j (congrArg Prod.fst h) (congrArg (fun a => a.2.val) h)
  letI := Finite.of_injective f inj
  letI : TopologicalSpace Y := ⊥
  letI : DiscreteTopology Y := ⟨rfl⟩
  letI : TopologicalSpace (group A).group := ⊥
  letI : DiscreteTopology (group A).group := ⟨rfl⟩
  let box (v : Vertices P) : Set (Space K) := Set.univ.pi (fun _ => (arch K) ×ˢ B₀ v)
  refine GJDeck.vertex_levels H P (fun x : Y => x.out) ?_ (fun _ => isOpen_discrete _)
    (arithmetic H) (GJActual.closed A) box ?_ ?_ (three_prime A) hm le
  · intro v
    exact ⟨Quotient.mk _ v,orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _).symm)⟩
  · intro v
    exact isCompact_univ_pi fun _ => compact_arch.prod (compact v)
  · intro v g h i _
    exact ⟨arch_bound _ g.property.1 i,bound v g ((stabilizer_test H P v g).mpr h) i⟩

end
end MemoryProofs.GJQuotient

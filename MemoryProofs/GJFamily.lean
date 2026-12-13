import MemoryProofs.GJActual

namespace MemoryProofs.GJFamily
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
  [MeasurableSpace (Space K)] [MeasurableSpace (diagonal K)]
  [Countable (diagonal K)] [MeasurableVAdd (diagonal K) (Space K)]
  {μ : Measure (Space K)} [VAddInvariantMeasure (diagonal K) (Space K) μ]

local notation "H" => group A
local notation "P" => GJActual.places A ev
local notation "Y" => orbitRel.Quotient (Arithmetic.group H) (Vertices P)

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
  exact GJAdelicOrbits.table H P fund hc large meas vol q cont inv sector extend separate
    B₀ compact bound (three_prime A) hm le

end
end MemoryProofs.GJFamily

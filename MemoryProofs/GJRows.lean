import MemoryProofs.GJFaces
import MemoryProofs.GJConjugate
import MemoryProofs.GJQuotient
import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJRows
open scoped NumberField WithZero Pointwise Quaternion
open IsLocalRing Filter Topology Multiplicative MeasureTheory NumberField IsDedekindDomain
open MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJCompletion MemoryProofs.GJAdele MemoryProofs.GJReduction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 1300
variable {K : Type*} [Field K] [NumberField K]

open GJQuaternion GJThree GJActual GJTree GJConjugate GJIntegral GJPatch
open Quaternion MulAction
variable {I : Type*} [Fintype I] {d : I → ℕ} (A : Data I d K) (ev : ∀ i, Even (d i))
local notation "p₀" => fun i => A.dyadic (some i)
local notation "P" => GJActual.places A ev
local notation "H" => group A

open GJTransport GJDescent GJStalk
abbrev fieldAt (i : I) := ResidueField (O (A.dyadic (some i)))

theorem field_card (i : I) : Nat.card (fieldAt A i)=2^d i :=
  (GJLocal.size _).trans (A.cards (some i))

local instance finiteAt (i : I) : Fintype (fieldAt A i) :=
  letI : Finite (fieldAt A i) := Nat.finite_of_card_ne_zero (by rw [field_card]; positivity)
  Fintype.ofFinite _

local instance charAt (i : I) : CharP (fieldAt A i) 2 := two_char A (some i)

def reduceAt (i : I) : Reduction (P i).R (fieldAt A i) :=
  ⟨(residue (O (A.dyadic (some i)))).comp
    ((P i).R.subtype.codRestrict (O (A.dyadic (some i))).toSubring (by
      intro x
      have t := x.property
      rwa [← (local_data A ev i).2.1]))⟩

theorem kill (i : I) : (reduceAt A ev i).val (P i).π=0 := by
  have e := (local_data A ev i).2.1
  let v := A.dyadic (some i)
  have mem : (P i).π ∈ O v := by
    have a := (P i).mem
    rw [e] at a
    exact a
  let p : O v := ⟨_,mem⟩
  rw [Reduction.on_ring _ (P i).mem]
  change residue (O v) p=0
  rw [residue_eq_zero_iff]
  apply (Valuation.mem_maximalIdeal_iff _ _).mpr
  change Valued.v (P i).π<1
  rw [(local_data A ev i).2.2]
  exact (GJCompletion.step _).mpr le_rfl

theorem descended {n : ℕ} (hn : 1 ≤ n)
    (i : I) {k : Type*} [Field k] (φ : fieldAt A i →+* k) (h : ℕ) :
    let f := reduceAt A ev i
    Finite (orbitRel.Quotient ((group A).Gamma n) (Vertices P)) ∧
    ∃ t : orbitRel.Quotient ((group A).Gamma n) (Vertices P) → Vertices P,
      ∀ (e : ∀ j, Frame (L (A.dyadic (some j)))) (c : I → Bool),
      ∃ (q : orbitRel.Quotient ((group A).Gamma n) (Vertices P)) (δ : (group A).Gamma n),
        δ • corner P e c=t q ∧
        (∀ q' (δ' : (group A).Gamma n), δ' • corner P e c=t q' → q'=q ∧ δ'=δ) ∧
        let v := chooseFrame P i (t q i)
        ∀ (w s' : Frame (L (A.dyadic (some i)))) (u r : (group A).Gamma n),
          u • t q i=endpoint (P i) w (c i) →
          (∀ d, r • endpoint (P i) (e i) d=endpoint (P i) s' d) →
          let θ := weight (P i) f φ h (changeFrame (e i).val (loc H (P i) n r) s'.val)
          θ ≠ 0 ∧ row H (P i) f φ h (c i) w s' (u*δ*r⁻¹) *
            transport (P i) f φ h (c i) v.val (loc H (P i) n u) w.val =
            θ • row H (P i) f φ h (c i) v (e i) δ := by
  classical
  letI := three_char A
  letI := three_finite A
  letI := zero_char A.three
  letI := pid A.three
  let Y := orbitRel.Quotient (group A).group (Vertices P)
  letI := GJDouble.orbits A ev
  letI : TopologicalSpace Y := ⊥
  letI : DiscreteTopology Y := ⟨rfl⟩
  letI : TopologicalSpace (group A).group := ⊥
  letI : DiscreteTopology (group A).group := ⟨rfl⟩
  refine GJDescent.descended H P (fun y : Y => y.out) ?_ (fun _ => isOpen_discrete _)
    id Topology.IsClosedEmbedding.id (fun x => (stabilizer (group A).group x : Set _))
    ?_ ?_ (three_prime A) hn i (reduceAt A ev i) (kill A ev i) φ h
  · intro v
    exact ⟨Quotient.mk _ v,orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _).symm)⟩
  · intro x
    exact (Set.finite_coe_iff.mp (GJFixed.finite_stabilizer A ev x)).isCompact
  · intro x g h
    exact (stabilizer_test H P x g).mpr h

end
end MemoryProofs.GJRows

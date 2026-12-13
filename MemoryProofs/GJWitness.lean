import MemoryProofs.GJRows
import MemoryProofs.GJConjugate
import MemoryProofs.GJQuotient
import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJWitness
open scoped NumberField WithZero Pointwise Quaternion
open IsLocalRing Filter Topology MeasureTheory NumberField IsDedekindDomain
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

open GJFaces GJDeck

def rational (K : Type*) [Field K] [NumberField K] : Setoid (oneSet K) where
  r a b := ∃ u : ℍ[K], normSq u=1 ∧ left u a.val=b.val
  iseqv := by
    have unit (x : Space K) : left 1 x=x := by
      unfold left pack unpack
      rw [map_one,one_mul,Equiv.apply_symm_apply]
    constructor
    · exact fun x => ⟨1,map_one _,unit _⟩
    · rintro a b ⟨u,hu,e⟩
      exact ⟨star u,by rw [normSq_star,hu],by rw [← e,← left_comp,star_mul_self,hu,coe_one,unit]⟩
    · rintro a b c ⟨u,hu,e⟩ ⟨v,hv,f⟩
      exact ⟨v*u,by rw [map_mul,hu,hv,mul_one],by rw [left_comp,e,f]⟩

theorem quotient_of_cover {S : Set (Space K)} (cs : IsCompact S) (sub : S ⊆ oneSet K)
    (cov : ∀ v ∈ oneSet K, ∃ x : ℍ[K], normSq x=1 ∧ left x v ∈ S) :
    CompactSpace (Quotient (rational K)) := by
  letI := isCompact_iff_compactSpace.mp cs
  let f : S → oneSet K := fun t => ⟨_,sub t.property⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  apply isCompact_univ_iff.mp
  have h : IsCompact (Set.range (fun t => Quotient.mk (rational K) (f t))) :=
    isCompact_range (continuous_quotient_mk'.comp cf)
  have sur : Function.Surjective (fun t => Quotient.mk (rational K) (f t)) := by
    intro q
    obtain ⟨x,hx,k⟩ := cov _ q.out.property
    exact ⟨⟨_,k⟩,(Quotient.sound (show (rational K).r q.out (f ⟨_,k⟩) from
      ⟨x,hx,rfl⟩)).symm.trans q.out_eq⟩
  rw [← Set.range_eq_univ.mpr sur]
  exact h

/-- The comparison is made with the global order and the same matrices
used by the action. The change of basis is allowed to depend on i. -/
def Compatible : Prop := ∀ i : I,
    let v := A.dyadic (some i)
    ∃ (Q : Split (-1:L v) (-1) (L v)) (C : (Mat (L v))ˣ),
      Function.Bijective Q.matrix ∧ Q.ι=RingHom.id _ ∧
      (∀ x, Q.matrix (localize v x)=(P i).split.matrix x) ∧
      (rotate C ∘ Q.matrix) '' (baseChange A v : Set ℍ[L v]) = (matrices (O v) : Set _)

def Incidence : Prop := ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    Finite (Table A ev m) ∧ Finite (Table A ev n) ∧
    ∃ e : Table A ev m × Deck H m n ≃ Table A ev n,
      (∀ q g, e (q,project H m n g)=GJDeck.orbit H n (g • q.out)) ∧
      ∀ (q : Table A ev m) (l : Mask I), ∃! δ : (group A).Gamma m,
        δ • (lower A ev l q).out=GJFaces.restrict A ev l q.out ∧
        ∀ g : (group A).Gamma m, lower A ev l (e (q,project H m n g))=
          e (lower A ev l q,project H m n g * project H m n δ)

theorem four_places (r : ℕ) (hr : 2 ≤ r) :
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T,
    ∃ A : Data (Fin 4) (sizes r) T,
    (∀ (v : InfinitePlace T) (x : ℍ[v.Completion]), Quaternion.normSq x=0 → x=0) ∧
    (∀ x : ℍ[L (A.dyadic none)], Quaternion.normSq x=0 → x=0) ∧
    (∀ v : PrimeAt T, v≠A.dyadic none →
      ∃ Q : Split (-1:L v) (-1) (L v), Q.ι=RingHom.id _ ∧ Function.Bijective Q.matrix) ∧
    (∃ Q : Split (-1:L A.three) (-1) (L A.three),
      (∀ x, Q.matrix (localize A.three x)=(group A).split.matrix x) ∧
      Q.matrix '' (GJIntegral.baseChange A A.three : Set ℍ[L A.three]) =
        Set.range (group A).incl.mapMatrix) ∧
    (⨅ n, (group A).Gamma n)=⊥ ∧ (∀ m n, Finite (GJDeck.Deck (group A) m n)) ∧
    (∀ n, 1 ≤ n → ∀ (g : (group A).Gamma n) (k : ℕ), 0 < k → g^k=1 → g=1) ∧
    (∃ S : Set (Space T), IsCompact S ∧ S ⊆ oneSet T ∧
      ∀ v ∈ oneSet T, ∃ x : ℍ[T], normSq x=1 ∧ left x v ∈ S) ∧
    CompactSpace (Quotient (rational T)) ∧
    ∃ ev : ∀ i, Even (sizes r i), Compatible A ev ∧
      Finite (orbitRel.Quotient (group A).group (Vertices (GJActual.places A ev))) ∧
      (∀ x : Vertices (GJActual.places A ev), Finite (stabilizer (group A).group x)) ∧
      Incidence A ev := by
  obtain ⟨T,ft,nt,B,a,b,c,d,e,f,g⟩ := GJRamification.four_places r hr
  letI := B.real
  have even : ∀ i, Even (sizes r i) := fun _ => even_two.mul_right _
  obtain ⟨S,cs,sub,cov⟩ := GJVolume.compact (K:=T)
  exact ⟨T,ft,nt,B,a,b,c,d,e,f,g,⟨S,cs,sub,cov⟩,quotient_of_cover cs sub cov,
    even,GJConjugate.selected B even,GJDouble.orbits B even,GJFixed.finite_stabilizer B even,
    fun _ _ hm le => GJFaces.incidence B even hm le⟩

end
end MemoryProofs.GJWitness

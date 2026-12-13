import MemoryProofs.GJLocal
import MemoryProofs.GJAdelicOrbits

namespace MemoryProofs.GJActual
open scoped NumberField WithZero Quaternion
open NumberField IsLocalRing MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJQuaternion
open MemoryProofs.GJTree MemoryProofs.GJHamilton MemoryProofs.GJCompletion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1500
variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ} (A : Data I d K)

def localize (v : PrimeAt K) : ℍ[K] →+* ℍ[L v] where
  toFun q := ⟨algebraMap K _ q.re,algebraMap K _ q.imI,algebraMap K _ q.imJ,algebraMap K _ q.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

def outside (v : PrimeAt K) : Subring (B (-1:K) (-1)) :=
  (Algebra.adjoin (O v) (localize v '' (A.order : Set (B (-1:K) (-1))))).toSubring.comap (localize v)

theorem contained (v : PrimeAt K) : A.order.toSubring ≤ outside A v :=
  fun _ h => Algebra.subset_adjoin (Set.mem_image_of_mem _ h)

def away : Set (Subring (B (-1:K) (-1))) :=
  {S | ∃ v : PrimeAt K, v ≠ A.three ∧ (∀ i, v ≠ A.dyadic (some i)) ∧ S=outside A v}

theorem three_char : CharP (ResidueField (O A.three)) 3 := by
  apply characteristic _ 3 (by decide)
  rw [A.inert]
  simpa using Ideal.mem_span_singleton_self (3 : 𝓞 K)

theorem three_prime : maximalIdeal (O A.three)=Ideal.span {(3:O A.three)} := by
  simpa only [map_ofNat] using unramified A.three _ A.inert

theorem three_finite : Finite (ResidueField (O A.three)) :=
  Nat.finite_of_card_ne_zero (by rw [size,A.full]; positivity)

theorem two_char (i : Option I) : CharP (ResidueField (O (A.dyadic i))) 2 := by
  apply characteristic _ 2 (by decide)
  have h := (A.product.ge.trans (iInf_le _ i))
  exact (Ideal.span_singleton_le_iff_mem _).mp h

theorem two_places (i : I) (ev : Even (d i)) :
    ∃ P : Place (-1:K) (-1) (L (A.dyadic (some i))),
      P.split.ι=algebraMap K _ ∧ P.R=(O (A.dyadic (some i))).toSubring ∧ Valued.v P.π=cut 1 := by
  let v := A.dyadic (some i)
  letI := complete v
  letI := two_char A (some i)
  obtain ⟨m,hm⟩ := ev
  have sz : Nat.card (ResidueField (O v))=2^(2*m) := by
    rw [size,A.cards]
    change 2^(d i)=_
    rw [hm,two_mul]
  letI := Nat.finite_of_card_ne_zero (show Nat.card (ResidueField (O v))≠0 by rw [sz]; positivity)
  letI := Fintype.ofFinite (ResidueField (O v))
  rw [Nat.card_eq_fintype_card] at sz
  obtain ⟨p,hp⟩ := uniform v
  have nz : (p:L v)≠0 := (Valuation.ne_zero_iff Valued.v).mp (hp ▸ WithZero.coe_ne_zero)
  let j := (O v).toSubring.subtype
  have bad : (p:L v)⁻¹ ∉ j.range := by
    rintro ⟨y,hy⟩
    have u : IsUnit p := isUnit_iff_exists_inv.mpr ⟨y,Subtype.ext
      (show (p:L v)*j y=1 by rw [hy,mul_inv_cancel₀ nz])⟩
    exact not_mem_maximalIdeal.mpr u (by
      apply (Valuation.mem_maximalIdeal_iff _ _).mpr
      rw [hp]
      exact (step _).mpr le_rfl)
  obtain ⟨P,h,e,g⟩ := place_two sz (algebraMap K (L v)) j p nz bad ⟨p,rfl⟩
  exact ⟨P,h,e.trans (Subring.range_subtype _),g ▸ hp⟩


abbrev GroupData := Arithmetic (-1:K) (-1) (L A.three) (O A.three)

theorem group_exists :
    ∃ H : GroupData A, H.away=away A ∧ H.incl=(O A.three).toSubring.subtype ∧
      H.split.ι=algebraMap K _ ∧ H.split.s=1 ∧
      ∃ r : O A.three, H.split.r=r.val ∧ Function.Surjective (block r 1) := by
  letI := complete A.three
  letI := three_char A
  obtain ⟨P,r,h,e,u,sur⟩ := integral_three (O:=O A.three) (algebraMap K (L A.three)) (O A.three).toSubring.subtype
  exact ⟨⟨P,(O A.three).toSubring.subtype,Subtype.coe_injective,away A⟩,rfl,rfl,h,u,r,e,sur⟩

def group := (group_exists A).choose

theorem zero_char (v : PrimeAt K) : CharZero (L v) where
  cast_injective m n h := by
    apply (Nat.cast_injective (R:=K))
    apply (algebraMap K (L v)).injective
    rw [map_natCast,map_natCast]; exact h

theorem tower : (⨅ n, (group A).Gamma n)=⊥ := by
  letI := zero_char A.three
  letI := pid A.three
  exact (group A).tower

theorem free {n : ℕ} (hn : 1 ≤ n) (g : (group A).Gamma n)
    {k : ℕ} (pos : 0 < k) (pow : g^k=1) : g=1 := by
  letI := three_char A
  letI := zero_char A.three
  exact (group A).no_torsion (three_prime A) hn g pos pow

theorem closed [TopologicalSpace (group A).group] [DiscreteTopology (group A).group] :
    Topology.IsClosedEmbedding (GJAdele.arithmetic (group A)) :=
  GJAdele.arithmetic_closed _


theorem finite_deck (m n : ℕ) : Finite (GJDeck.Deck (group A) m n) := by
  letI := three_finite A
  letI := pid A.three
  exact GJThree.finite_image _ m n

def places (ev : ∀ i, Even (d i)) (i : I) := (two_places A i (ev i)).choose

theorem local_data (ev : ∀ i, Even (d i)) (i : I) :
    (places A ev i).split.ι=algebraMap K _ ∧
    (places A ev i).R=(O (A.dyadic (some i))).toSubring ∧
    Valued.v (places A ev i).π=cut 1 := (two_places A i (ev i)).choose_spec

theorem order_away (M : Subring (B (-1:K) (-1))) (h : M ∈ (group A).away) :
    A.order.toSubring ≤ M := by
  rw [group,(group_exists A).choose_spec.1] at h
  obtain ⟨v,_,_,rfl⟩ := h
  exact contained A v

end
end MemoryProofs.GJActual

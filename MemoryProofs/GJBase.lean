import MemoryProofs.GJConductor
import MemoryProofs.GJHamilton
import MemoryProofs.GJReduction

namespace MemoryProofs.GJBase
open NumberField IsDedekindDomain MemoryProofs.GJQuaternion MemoryProofs.GJField
open MemoryProofs.GJOrder
open scoped NumberField Quaternion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1000
variable {K I : Type*} [Field K] [NumberField K]

abbrev PrimeAt (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

theorem places (F : I → Type*) [∀ i, CommRing (F i)]
    (fields : ∀ i, IsField (F i))
    (e : (𝓞 K ⧸ Ideal.span {(2:𝓞 K)}) ≃+* (∀ i, F i)) :
    ∃ v : I → PrimeAt K, Function.Injective v ∧
      (∀ i, Nat.card (𝓞 K ⧸ (v i).asIdeal)=Nat.card (F i)) ∧
      (⨅ i, (v i).asIdeal)=Ideal.span {(2:𝓞 K)} := by
  classical
  let π := e.toRingHom.comp (Ideal.Quotient.mk _)
  have sur : Function.Surjective π := e.surjective.comp Ideal.Quotient.mk_surjective
  let f (i : I) := (Pi.evalRingHom F i).comp π
  have onto (i : I) : Function.Surjective (f i) := by
    intro x
    obtain ⟨y,h⟩ := sur (Pi.single i x)
    exact ⟨y,by change π y i=x; rw [h,Pi.single_eq_same]⟩
  have eq : (⨅ i, RingHom.ker (f i))=Ideal.span {(2:𝓞 K)} := by
    ext x
    rw [Submodule.mem_iInf,← Ideal.Quotient.eq_zero_iff_mem]
    change (∀ i, π x i=0) ↔ _
    rw [← funext_iff]
    change π x=0 ↔ _
    exact e.map_eq_zero_iff
  have prime (i : I) : (RingHom.ker (f i)).IsPrime := by
    letI := (fields i).toField
    exact RingHom.ker_isPrime _
  have nonzero (i : I) : RingHom.ker (f i) ≠ ⊥ := by
    intro h
    have z : Ideal.span {(2:𝓞 K)} ≤ ⊥ := eq.ge.trans ((iInf_le _ i).trans h.le)
    exact (by norm_num : (2:𝓞 K)≠0) (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp z))
  refine ⟨fun i => ⟨_,prime i,nonzero i⟩,?_,fun i =>
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (onto i)).toEquiv,eq⟩
  intro i j h
  by_contra ne
  obtain ⟨x,hx⟩ := sur (Pi.single i 1)
  have z : x ∈ RingHom.ker (f j) := by
    change π x j=0
    rw [hx,Pi.single_eq_of_ne (Ne.symm ne)]
  have same : RingHom.ker (f i)=RingHom.ker (f j) := congrArg HeightOneSpectrum.asIdeal h
  rw [← same] at z
  change π x i=0 at z
  rw [hx,Pi.single_eq_same] at z
  letI := (fields i).toField
  exact one_ne_zero z

/-- Arithmetic base with an auxiliary dyadic place, the selected
places and the prime above three, all in the same ring of integers. -/
structure Data (I : Type*) [Fintype I] (d : I → ℕ) (K : Type*) [Field K] [NumberField K] where
  real : IsTotallyReal K
  rank : Module.finrank ℚ K = ∑ i : Option I, degrees d i
  odd : Odd (Module.finrank ℚ K)
  dyadic : Option I → PrimeAt K
  distinct : Function.Injective dyadic
  product : (⨅ i, (dyadic i).asIdeal)=Ideal.span {(2:𝓞 K)}
  cards : ∀ i, Nat.card (𝓞 K ⧸ (dyadic i).asIdeal)=2^degrees d i
  three : PrimeAt K
  inert : three.asIdeal=Ideal.span {(3:𝓞 K)}
  full : Nat.card (𝓞 K ⧸ three.asIdeal)=3^Module.finrank ℚ K
  order : Subalgebra (𝓞 K) (B (-1:K) (-1))
  contains : standard (show (-1:K) ∈ (algebraMap (𝓞 K) K).range from ⟨-1,by simp⟩)
    (show (-1:K) ∈ (algebraMap (𝓞 K) K).range from ⟨-1,by simp⟩) ≤ order
  finite : Module.Finite (𝓞 K) order
  spans : Submodule.span K (order : Set (B (-1:K) (-1)))=⊤
  maximal : ∀ N : Subalgebra (𝓞 K) (B (-1:K) (-1)), order ≤ N → Module.Finite (𝓞 K) N → N=order
  definite : ∀ x : ℍ[K], Quaternion.normSq x=0 → x=0

variable [Fintype I]

theorem build (d : I → ℕ) (lo : ∀ i, 3 ≤ d i) (diff : Function.Injective d) :
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T, Nonempty (Data I d T) := by
  obtain ⟨odd,T,fi,nf,rank,real,is3,size,f,⟨e⟩,is2⟩ := GJConductor.arithmetic_field d lo diff
  obtain ⟨v,inj,cards,prod⟩ := places _ (fun i => (is2 i).1) e
  have h : (-1:T) ∈ (algebraMap (𝓞 T) T).range := ⟨-1,by simp⟩
  obtain ⟨M,contains,finite,span,maximal⟩ := maximal_order h h (by simp) (by simp)
  have mx := Ideal.Quotient.maximal_of_isField _ is3
  let w : PrimeAt T := ⟨_,mx.isPrime,by rw [Ne,Ideal.span_singleton_eq_bot]; norm_num⟩
  letI := real
  refine ⟨T,fi,nf,⟨⟨real,rank,by rw [rank]; exact odd,v,inj,prod,?_,w,rfl,?_,
    M,contains,finite,span,maximal,GJReduction.anisotropic⟩⟩⟩
  · exact fun i => (cards i).trans (is2 i).2
  · rw [rank]; exact size


/-- Four selected dyadic degrees in an even progression, leaving degree one
for the extra factor. -/
def sizes (r : ℕ) (i : Fin 4) := 2*(r+i.val)

theorem even_four (r : ℕ) (hr : 2 ≤ r) :
    extra (sizes r)=1 ∧ (∀ i, Even (sizes r i)) ∧
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T, Nonempty (Data (Fin 4) (sizes r) T) := by
  have ev : Even (∑ i, sizes r i) := by
    unfold sizes
    rw [← Finset.mul_sum]
    exact even_two.mul_right _
  refine ⟨by rw [extra,if_pos ev], fun i => even_two.mul_right _, build _ ?_ ?_⟩
  · intro i
    unfold sizes
    omega
  · intro i j h
    unfold sizes at h
    exact Fin.ext (by omega)

end
end MemoryProofs.GJBase

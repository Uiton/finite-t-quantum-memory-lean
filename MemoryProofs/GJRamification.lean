import MemoryProofs.GJIntegral

namespace MemoryProofs.GJRamification
open scoped NumberField WithZero Quaternion
open NumberField IsLocalRing MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJQuaternion
open MemoryProofs.GJActual MemoryProofs.GJHamilton MemoryProofs.GJCompletion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1500
variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ} (A : Data I d K)


theorem two_dvd (v : PrimeAt K) (t : 𝓞 K)
    (kill : ∀ i, v=A.dyadic i → t ∈ v.asIdeal) :
    (2:O v) ∣ algebraMap (𝓞 K) (O v) t := by
  classical
  let s := Finset.univ.filter (fun i => v≠A.dyadic i)
  have cop : v.asIdeal ⊔ (⨅ i ∈ s, (A.dyadic i).asIdeal)=⊤ := by
    apply Ideal.sup_iInf_eq_top
    intro i hi
    exact v.isMaximal.coprime_of_ne (A.dyadic i).isMaximal
      (fun e => (Finset.mem_filter.mp hi).2 (IsDedekindDomain.HeightOneSpectrum.ext e))
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (cop.symm ▸ (Submodule.mem_top (x:=(1:𝓞 K))))
  have unit : IsUnit (algebraMap (𝓞 K) (O v) b) := by
    rw [← not_mem_maximalIdeal,contract]
    exact fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (e ▸ v.asIdeal.add_mem ha h))
  have mem : 2 ∣ t*b := by
    rw [← Ideal.mem_span_singleton,← A.product,Submodule.mem_iInf]
    intro i
    by_cases h : v=A.dyadic i
    · exact Ideal.mul_mem_right _ _ (h ▸ kill i h)
    · exact Ideal.mul_mem_left _ _ ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hb i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have z := map_dvd (algebraMap (𝓞 K) (O v)) mem
  rw [map_ofNat,map_mul] at z
  exact (unit.dvd_mul_right).mp z

theorem uniform_two (i : Option I) :
    maximalIdeal (O (A.dyadic i))=Ideal.span {(2:O (A.dyadic i))} := by
  let v := A.dyadic i
  apply le_antisymm
  · obtain ⟨x,hx⟩ := v.intValuation_exists_uniformizer
    have hp : Valued.v ((algebraMap (𝓞 K) (O v) x : O v) : L v)=cut 1 :=
      (at_integer v x).trans hx
    apply (principal hp).le.trans
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    apply two_dvd A
    intro _ _
    exact (contract v x).mp ((principal hp).symm ▸ Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem,← residue_eq_zero_iff,map_ofNat]
    letI := two_char A i
    exact CharP.cast_eq_zero _ 2

theorem outside_two (v : PrimeAt K) (away : ∀ i, v≠A.dyadic i) : IsUnit (2:O v) := by
  have h := two_dvd A v 1 (fun i e => (away i e).elim)
  rw [map_one] at h
  exact isUnit_of_dvd_one h

theorem odd_relation {T : Type*} [CommRing T] [IsLocalRing T]
    [HenselianRing T (maximalIdeal T)] [Finite (ResidueField T)] (u : IsUnit (2:T)) :
    ∃ x y : T, x^2+y^2= -1 := by
  let F := ResidueField T
  letI : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
  obtain ⟨a,b,e⟩ := CharP.sq_add_sq F (ringChar F) (-1)
  have h : residue T (a:T)^2+residue T (b:T)^2= -1 := by simpa using e
  have nz := (residue_ne_zero_iff_isUnit _).mpr u
  rw [map_ofNat] at nz
  have lift (x y : T) (ne : residue T x≠0)
      (eq : residue T x^2+residue T y^2= -1) : ∃ z : T, z^2+y^2= -1 := by
    obtain ⟨z,hz⟩ := hensel (u:=0) (v:=y^2+1) (x:=x) (by
      simp only [map_add,map_one,map_pow,map_zero,zero_mul,add_zero]
      linear_combination eq) (by simpa using mul_ne_zero nz ne)
    exact ⟨z,by linear_combination hz⟩
  by_cases ne : residue T (a:T)=0
  · have nb : residue T (b:T)≠0 := by intro z; simp [ne,z] at h
    obtain ⟨z,hz⟩ := lift _ _ nb ((add_comm _ _).trans h)
    exact ⟨z,_,hz⟩
  obtain ⟨z,hz⟩ := lift _ _ ne h
  exact ⟨z,_,hz⟩

theorem odd_split (v : PrimeAt K) (h : ∀ i, v≠A.dyadic i) :
    ∃ x y : O v, x^2+y^2= -1 ∧ Function.Surjective (block x y) := by
  letI := complete v
  letI : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  letI : Finite (ResidueField (O v)) := Nat.finite_of_card_ne_zero (by rw [size]; exact Nat.card_pos.ne')
  have u := outside_two A v h
  obtain ⟨x,y,e⟩ := odd_relation u
  exact ⟨x,y,e,GJHamilton.onto x y e u⟩


theorem nonsquare {T : Type*} [CommRing T] [IsDomain T] [CharZero T] [IsLocalRing T]
    [CharP (ResidueField T) 2] (card : Nat.card (ResidueField T)=2)
    (m : maximalIdeal T=Ideal.span {(2:T)}) (x y : T) (e : x^2+y^2= -1) : False := by
  letI := Nat.finite_of_card_ne_zero (show Nat.card (ResidueField T)≠0 by rw [card]; decide)
  letI := Fintype.ofFinite (ResidueField T)
  rw [Nat.card_eq_fintype_card] at card
  have sq (a : ResidueField T) : a^2=a := by
    rw [← card]
    exact FiniteField.pow_card a
  have h : residue T x+residue T y=1 := by
    have h' := congrArg (residue T) e
    rw [map_add,map_pow,map_pow,sq,sq,map_neg,map_one] at h'
    rw [h']
    exact neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two]; exact CharP.cast_eq_zero _ 2)
  have bad (a b : T) (ha : residue T a=0) (hb : residue T b=1) (eq : a^2+b^2= -1) :
      False := by
    have div (z : T) (hz : residue T z=0) : 2 ∣ z := by
      rwa [residue_eq_zero_iff,m,Ideal.mem_span_singleton] at hz
    obtain ⟨u,hu⟩ := div a ha
    obtain ⟨w,hw⟩ := div (b-1) (by rw [map_sub,map_one,hb,sub_self])
    rw [hu,show b=1+2*w by linear_combination hw] at eq
    have t : 2*(2*(-(u^2+w^2+w)))=2*1 := by linear_combination -eq
    have unit : IsUnit (2:T) := isUnit_iff_exists_inv.mpr
      ⟨_,mul_left_cancel₀ (by norm_num : (2:T)≠0) t⟩
    exact not_mem_maximalIdeal.mpr unit (m.symm ▸ Ideal.mem_span_singleton_self _)
  have prod : residue T x*(residue T x-1)=0 := by linear_combination sq (residue T x)
  rcases mul_eq_zero.mp prod with z | z
  · exact bad x y z (by simpa [z] using h) e
  · have one := sub_eq_zero.mp z
    exact bad y x (by simpa [one] using h) one ((add_comm _ _).trans e)


theorem field_obstruction {F : Type*} [Field F] (V : ValuationSubring F)
    (h : ∀ x y : V, x^2+y^2= -1 → False) (x y : F) (e : x^2+y^2= -1) : False := by
  have aux (a b : F) (ha : a ∉ V) (hb : b/a ∈ V) (eq : a^2+b^2= -1) : False := by
    have nz : a≠0 := fun z => ha (z.symm ▸ V.zero_mem)
    apply h ⟨b/a,hb⟩ ⟨a⁻¹,(V.mem_or_inv_mem a).resolve_left ha⟩
    apply Subtype.ext
    change (b/a)^2+(a⁻¹)^2= -1
    field_simp
    linear_combination eq
  by_cases a : x ∈ V
  · by_cases b : y ∈ V
    · exact h ⟨x,a⟩ ⟨y,b⟩ (Subtype.ext e)
    · exact aux y x b (by rw [div_eq_mul_inv]; exact V.toSubring.mul_mem a ((V.mem_or_inv_mem y).resolve_left b)) ((add_comm _ _).trans e)
  by_cases b : y ∈ V
  · exact aux x y a (by rw [div_eq_mul_inv]; exact V.toSubring.mul_mem b ((V.mem_or_inv_mem x).resolve_left a)) e
  rcases V.mem_or_inv_mem (y/x) with l | l
  · exact aux x y a l e
  · rw [inv_div] at l
    exact aux y x b l ((add_comm _ _).trans e)

theorem anisotropic {F : Type*} [Field F] (h : ∀ x y : F, x^2+y^2= -1 → False)
    (q : ℍ[F]) (eq : Quaternion.normSq q=0) : q=0 := by
  have pair (a b : F) (e : a^2+b^2=0) : a=0 ∧ b=0 := by
    by_cases z : b=0
    · simp [z] at e
      exact ⟨e,z⟩
    exact (h (a/b) 0 (by field_simp; linear_combination e)).elim
  have sum : q.re^2+q.imI^2+q.imJ^2+q.imK^2=0 := by
    simpa [Quaternion.normSq_def,pow_two] using eq
  by_cases z : q.imJ^2+q.imK^2=0
  · have s := pair q.re q.imI (by linear_combination sum-z)
    have t := pair _ _ z
    ext
    · exact s.1
    · exact s.2
    · exact t.1
    · exact t.2
  apply False.elim
  apply h ((q.re*q.imJ+q.imI*q.imK)/(q.imJ^2+q.imK^2))
    ((q.imI*q.imJ-q.re*q.imK)/(q.imJ^2+q.imK^2))
  field_simp
  linear_combination (q.imJ^2+q.imK^2)*sum

theorem extra_definite (ev : ∀ i, Even (d i)) (q : ℍ[L (A.dyadic none)])
    (eq : Quaternion.normSq q=0) : q=0 := by
  let v := A.dyadic none
  letI := two_char A none
  letI := zero_char v
  have card : Nat.card (ResidueField (O v))=2 := by
    rw [size,A.cards]
    have h : Even (∑ i, d i) := Finset.sum_induction _ _ (fun _ _ h k => h.add k) (by decide) (fun i _ => ev i)
    change 2^GJField.extra d=2
    rw [GJField.extra,if_pos h,pow_one]
  exact anisotropic (field_obstruction (O v) (nonsquare card (uniform_two A none))) q eq


open MemoryProofs.GJThree

include A in
theorem real_definite (v : InfinitePlace K) (x : ℍ[v.Completion])
    (h : Quaternion.normSq x=0) : x=0 := by
  letI := A.real
  let σ := InfinitePlace.Completion.extensionEmbeddingOfIsReal (IsTotallyReal.isReal v)
  apply anisotropic _ x h
  intro a b e
  have eq := congrArg σ e
  simp only [map_add,map_pow,map_neg,map_one] at eq
  nlinarith [sq_nonneg (σ a),sq_nonneg (σ b)]

theorem extend_matrix {F : Type*} [Field F] [CharZero F]
    (P : Split (-1:K) (-1) F) :
    ∃ Q : Split (-1:F) (-1) F, Q.ι=RingHom.id F ∧ Q.r=P.r ∧ Q.s=P.s ∧
      Function.Bijective Q.matrix := by
  have h : P.r^2+P.s^2= -1 := by simpa [sub_neg_eq_add] using P.rel
  let Q := GJHamilton.split (RingHom.id F) (RingHom.id F) P.r P.s h
  refine ⟨Q,rfl,rfl,rfl,Q.faithful,?_⟩
  intro m
  obtain ⟨x,hx⟩ := GJHamilton.onto _ _ h (isUnit_iff_ne_zero.mpr (by norm_num)) m
  let a : B (-1:F) (-1) := ⟨x 0,x 1,x 2,x 3⟩
  refine ⟨a,?_⟩
  unfold Q
  rw [agrees]
  have e : ![x 0,x 1,x 2,x 3]=x := by ext i; fin_cases i <;> rfl
  change block P.r P.s ![x 0,x 1,x 2,x 3]=m
  rw [e,hx]

theorem split_elsewhere (ev : ∀ i, Even (d i)) (v : PrimeAt K) (h : v≠A.dyadic none) :
    ∃ Q : Split (-1:L v) (-1) (L v), Q.ι=RingHom.id _ ∧ Function.Bijective Q.matrix := by
  letI := zero_char v
  have ex : Nonempty (Split (-1:K) (-1) (L v)) := by
    by_cases mem : ∃ i : I, v=A.dyadic (some i)
    · obtain ⟨i,rfl⟩ := mem
      exact ⟨(GJActual.places A ev i).split⟩
    obtain ⟨x,y,e,_⟩ := odd_split A v (by
      rintro (_|i)
      · exact h
      · exact fun hv => mem ⟨i,hv⟩)
    exact ⟨GJHamilton.split (algebraMap K _) (O v).toSubring.subtype x y e⟩
  obtain ⟨Q,id,_,_,bij⟩ := extend_matrix ex.some
  exact ⟨Q,id,bij⟩


/-- A single witness for all the local field statements, the comparison
at 3 and the tower. The integer parameter need not be bounded above. -/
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
    (∀ n, 1 ≤ n → ∀ (g : (group A).Gamma n) (k : ℕ), 0 < k → g^k=1 → g=1) := by
  obtain ⟨_,ev,T,ft,nt,⟨A⟩⟩ := even_four r hr
  exact ⟨T,ft,nt,A,real_definite A,extra_definite A ev,split_elsewhere A ev,
    GJIntegral.full_matrix A,tower A,finite_deck A,fun _ hn g _ hk => free A hn g hk⟩

end
end MemoryProofs.GJRamification

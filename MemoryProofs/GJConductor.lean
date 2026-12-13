import MemoryProofs.GJField
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.Data.ZMod.QuotientRing
open Ideal Polynomial NumberField
open scoped NumberField
namespace MemoryProofs.GJConductor
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K] [NumberField K]

/-- A squarefree special fibre excludes the conductor. The derivative
lies in the conductor by the different identity. A prime above the
conductor would then supply a common root of f and its derivative. -/
theorem coprime (x : 𝓞 K) (gen : Algebra.adjoin ℚ {(x:K)}=⊤)
    (I : Ideal ℤ) [I.IsMaximal]
    (sep : ((minpoly ℤ x).map (Ideal.Quotient.mk I)).Separable) :
    (conductor ℤ x).comap (algebraMap ℤ (𝓞 K)) ⊔ I=⊤ := by
  by_contra h
  have eq := (inferInstance : I.IsMaximal).eq_of_le h le_sup_right
  have le : (conductor ℤ x).comap (algebraMap ℤ (𝓞 K)) ≤ I := le_sup_left.trans eq.symm.le
  obtain ⟨Q,hQ,prime,comap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I _ le
  let π := Ideal.Quotient.mk Q
  let g := Ideal.Quotient.lift I (π.comp (algebraMap ℤ (𝓞 K))) (fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (show algebraMap ℤ (𝓞 K) a ∈ Q from
      (show a ∈ Q.comap (algebraMap ℤ (𝓞 K)) by rwa [comap])))
  let E := eval₂RingHom g (π x)
  have eval (p : ℤ[X]) : E (p.map (Ideal.Quotient.mk I))=π (aeval x p) := by
    change eval₂ g (π x) _=_
    rw [eval₂_map,aeval_def,← eval_map (p:=p) (algebraMap ℤ (𝓞 K)),← eval₂_at_apply,eval₂_map]
    rfl
  have der : aeval x (derivative (minpoly ℤ x)) ∈ conductor ℤ x := by
    apply (show Ideal.span {aeval x (derivative (minpoly ℤ x))} ≤ conductor ℤ x from ?_)
      (Ideal.mem_span_singleton_self _)
    rw [← conductor_mul_differentIdeal ℤ ℚ K x gen]
    exact Ideal.mul_le_right
  have z : IsCoprime (E ((minpoly ℤ x).map (Ideal.Quotient.mk I)))
      (E (derivative ((minpoly ℤ x).map (Ideal.Quotient.mk I)))) :=
    IsCoprime.map sep E
  rw [derivative_map,eval,eval,minpoly.aeval,map_zero,
    show π (aeval x (derivative (minpoly ℤ x)))=0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (hQ der)] at z
  obtain ⟨u,v,eq⟩ := z
  simp at eq

abbrev primeIdeal (p : ℕ) : Ideal ℤ := Ideal.span {(p:ℤ)}

theorem fibre (x : 𝓞 K) (gen : Algebra.adjoin ℚ {(x:K)}=⊤) (p : ℕ) [Fact p.Prime]
    (sq : Squarefree ((minpoly ℤ x).map (Int.castRingHom (ZMod p)))) :
    Nonempty ((𝓞 K ⧸ Ideal.span {(p:𝓞 K)}) ≃+*
      ((ZMod p)[X] ⧸ Ideal.span {(minpoly ℤ x).map (Int.castRingHom (ZMod p))})) := by
  let I := primeIdeal p
  let ρ : (ℤ ⧸ I) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  letI : I.IsMaximal := Ideal.Quotient.maximal_of_isField _ (ρ.toMulEquiv.isField _ (Field.toIsField (ZMod p)))
  have sep := PerfectField.separable_iff_squarefree.mpr sq
  have s := sep.map (f:=ρ.symm.toRingHom)
  rw [Polynomial.map_map,show ρ.symm.toRingHom.comp (Int.castRingHom (ZMod p))=
    Ideal.Quotient.mk I by exact Subsingleton.elim _ _] at s
  have h := coprime x gen I s
  have hI : Ideal.span {(p:𝓞 K)}=I.map (algebraMap ℤ (𝓞 K)) := by
    rw [show I=Ideal.span {(p:ℤ)} by rfl,Ideal.map_span,Set.image_singleton,map_natCast]
  have hx := RingOfIntegers.isIntegral x
  let e := quotAdjoinEquivQuotMap h (FaithfulSMul.algebraMap_injective
    (Algebra.adjoin ℤ {x}) (𝓞 K))
  rw [hI]
  refine ⟨e.symm.trans (((Algebra.adjoin.powerBasis' hx).quotientEquivQuotientMinpolyMap I).toRingEquiv.trans
    (Ideal.quotientEquiv _ _ (Polynomial.mapEquiv ρ) ?_))⟩
  rw [Ideal.map_span,Set.image_singleton,Algebra.adjoin.powerBasis'_minpoly_gen hx]
  congr 2
  change _ = Polynomial.map ρ.toRingHom _
  rw [Polynomial.map_map]
  congr 1


theorem generated (p : ℤ[X]) (m : p.Monic)
    [Fact (Irreducible (p.map (algebraMap ℤ ℚ)))] :
    let T := AdjoinRoot (p.map (algebraMap ℤ ℚ))
    letI : NumberField T := NumberField.of_module_finite ℚ _
    ∃ x : 𝓞 T, Algebra.adjoin ℚ {(x:T)}=⊤ ∧ minpoly ℤ x=p := by
  let q := p.map (algebraMap ℤ ℚ)
  let T := AdjoinRoot q
  letI : NumberField T := NumberField.of_module_finite ℚ _
  have eq : aeval (AdjoinRoot.root q) p=0 := by
    rw [aeval_def,IsScalarTower.algebraMap_eq ℤ ℚ (AdjoinRoot q),← eval₂_map]
    exact AdjoinRoot.eval₂_root q
  let x : 𝓞 T := ⟨AdjoinRoot.root q,p,m,eq⟩
  refine ⟨x,AdjoinRoot.adjoinRoot_eq_top,?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ T (RingOfIntegers.isIntegral x)]
  change minpoly ℚ (AdjoinRoot.root q)=q
  have mq : q.Monic := m.map _
  rw [AdjoinRoot.minpoly_root mq.ne_zero,mq.leadingCoeff,inv_one,map_one,mul_one]


omit [NumberField K] in
theorem size {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (ir : Irreducible f) :
    IsField ((ZMod p)[X] ⧸ Ideal.span {f}) ∧
      Nat.card ((ZMod p)[X] ⧸ Ideal.span {f})=p^f.natDegree := by
  letI := Fact.mk ir
  letI : Module.Finite (ZMod p) (AdjoinRoot f) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis ir.ne_zero).basis
  change IsField (AdjoinRoot f) ∧ Nat.card (AdjoinRoot f)=_
  refine ⟨Field.toIsField _,?_⟩
  rw [Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_zmod,
    (AdjoinRoot.powerBasis ir.ne_zero).finrank,AdjoinRoot.powerBasis_dim]

open MemoryProofs.GJField

/-- The special fibres of the ring of integers itself. At 2 the
algebra is a product of fields of the requested cardinalities. At 3
the quotient is a field of full degree. -/
theorem arithmetic_field {I : Type*} [Fintype I] (d : I → ℕ)
    (lo : ∀ i, 3 ≤ d i) (diff : Function.Injective d) :
    let n := ∑ i, degrees d i
    Odd n ∧ ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T,
      Module.finrank ℚ T=n ∧ IsTotallyReal T ∧
      IsField (𝓞 T ⧸ Ideal.span {(3:𝓞 T)}) ∧
      Nat.card (𝓞 T ⧸ Ideal.span {(3:𝓞 T)})=3^n ∧
      ∃ f : Option I → (ZMod 2)[X],
        Nonempty ((𝓞 T ⧸ Ideal.span {(2:𝓞 T)}) ≃+*
          (∀ i, (ZMod 2)[X] ⧸ Ideal.span {f i})) ∧
        ∀ i, IsField ((ZMod 2)[X] ⧸ Ideal.span {f i}) ∧
          Nat.card ((ZMod 2)[X] ⧸ Ideal.span {f i})=2^degrees d i := by
  intro n
  obtain ⟨odd,f,p,hf,m,deg,r2,sq,r3,ir,rank,real⟩ := construct d lo diff
  letI := Fact.mk ir
  let T := AdjoinRoot (p.map (algebraMap ℤ ℚ))
  letI : NumberField T := NumberField.of_module_finite ℚ _
  obtain ⟨x,hx,minp⟩ := generated p m
  have three := fibre x hx 3 (by rw [minp]; exact r3.squarefree)
  have two := fibre x hx 2 (by rw [minp]; exact sq)
  rw [minp,show ((3:ℕ):𝓞 T)=3 by norm_num] at three
  rw [minp,r2,show ((2:ℕ):𝓞 T)=2 by norm_num] at two
  obtain ⟨e⟩ := three
  obtain ⟨fld,card⟩ := size _ r3
  rw [m.natDegree_map,deg] at card
  refine ⟨odd,T,inferInstance,inferInstance,rank,real,e.toMulEquiv.isField _ fld,
    (Nat.card_congr e.toEquiv).trans card,f,?_,?_⟩
  · have cop (i j : Option I) (ne : i≠j) : IsCoprime (f i) (f j) := by
      apply (hf i).2.1.coprime_iff_not_dvd.mpr
      intro h
      apply ne
      apply (profile d lo diff).1
      rw [← (hf i).2.2,← (hf j).2.2]
      exact le_antisymm (natDegree_le_of_dvd h (hf j).1.ne_zero)
        (natDegree_le_of_dvd ((hf i).2.1.dvd_symm (hf j).2.1 h) (hf i).1.ne_zero)
    obtain ⟨e₂⟩ := two
    exact ⟨e₂.trans ((Ideal.quotEquivOfEq (Ideal.iInf_span_singleton cop).symm).trans
      (Ideal.quotientInfRingEquivPiQuotient _ (fun i j ne =>
        (Ideal.isCoprime_span_singleton_iff _ _).mpr (cop i j ne))))⟩
  · intro i
    rw [← (hf i).2.2]
    exact size _ (hf i).2.1

end
end MemoryProofs.GJConductor

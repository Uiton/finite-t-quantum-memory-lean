import MemoryProofs.GJReal

namespace MemoryProofs.GJField
open Polynomial NumberField MemoryProofs.GJPolynomial MemoryProofs.GJReal Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {I : Type*} [Fintype I]

theorem factors (d : I → ℕ) (pos : ∀ i, d i≠0) (diff : Function.Injective d) :
    ∃ f : I → (ZMod 2)[X],
      (∀ i, (f i).Monic ∧ Irreducible (f i) ∧ (f i).natDegree=d i) ∧
      Squarefree (∏ i, f i) ∧ (∏ i, f i).natDegree=∑ i, d i := by
  classical
  choose f hf using fun i => prime_poly 2 (d i) (pos i)
  have cop (i j : I) (ne : i≠j) : IsCoprime (f i) (f j) := by
    apply (hf i).2.1.coprime_iff_not_dvd.mpr
    intro h
    apply ne
    apply diff
    rw [← (hf i).2.2,← (hf j).2.2]
    exact le_antisymm (natDegree_le_of_dvd h (hf j).1.ne_zero)
      (natDegree_le_of_dvd ((hf i).2.1.dvd_symm (hf j).2.1 h) (hf i).1.ne_zero)
  refine ⟨f,hf,?_,?_⟩
  · suffices ∀ s : Finset I, Squarefree (∏ i ∈ s, f i) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,squarefree_mul_iff]
      exact ⟨(IsCoprime.prod_right (fun j hj => cop i j (by rintro rfl; exact hi hj))).isRelPrime,
        (hf i).2.1.squarefree,ih⟩
  · rw [natDegree_prod_of_monic _ _ (fun i _ => (hf i).1)]
    exact sum_congr rfl fun i _ => (hf i).2.2

def extra (d : I → ℕ) := if Even (∑ i, d i) then 1 else 2
def degrees (d : I → ℕ) : Option I → ℕ
  | none => extra d
  | some i => d i

theorem profile (d : I → ℕ) (lo : ∀ i, 3 ≤ d i) (diff : Function.Injective d) :
    Function.Injective (degrees d) ∧ (∀ i, degrees d i≠0) ∧ Odd (∑ i, degrees d i) := by
  have bound : 1 ≤ extra d ∧ extra d ≤ 2 := by unfold extra; split <;> decide
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) (_|j) eq <;> simp only [degrees] at eq
    · rfl
    · have := lo j; omega
    · have := lo i; omega
    · rw [diff eq]
  · rintro (_|i) <;> simp only [degrees]
    · omega
    · have := lo i; omega
  · rw [Fintype.sum_option]
    simp only [degrees,extra,Nat.even_iff,Nat.odd_iff]
    split <;> omega

/-- GJ 11.5 through the polynomial and real-embedding conclusions.
The final assertions describe the reductions of the defining polynomial. -/
theorem construct (d : I → ℕ) (lo : ∀ i, 3 ≤ d i) (diff : Function.Injective d) :
    let n := ∑ i, degrees d i
    Odd n ∧ ∃ (f : Option I → (ZMod 2)[X]) (p : ℤ[X]),
      (∀ i, (f i).Monic ∧ Irreducible (f i) ∧ (f i).natDegree=degrees d i) ∧
      p.Monic ∧ p.natDegree=n ∧ p.map (Int.castRingHom (ZMod 2))=∏ i, f i ∧
      Squarefree (p.map (Int.castRingHom (ZMod 2))) ∧
      Irreducible (p.map (Int.castRingHom (ZMod 3))) ∧
      ∃ hi : Irreducible (p.map (algebraMap ℤ ℚ)),
        letI := Fact.mk hi
        let T := AdjoinRoot (p.map (algebraMap ℤ ℚ))
        letI : NumberField T := NumberField.of_module_finite ℚ _
        Module.finrank ℚ T=n ∧ IsTotallyReal T := by
  intro n
  obtain ⟨inj,pos,odd⟩ := profile d lo diff
  obtain ⟨f,h,sq,deg⟩ := factors _ pos inj
  obtain ⟨p,mon,rank,e,i,r⟩ := lift_field (n:=n) (by have u : Odd n := odd; obtain ⟨k,hk⟩ := u; omega) _ (monic_prod_of_monic _ _
    (fun j _ => (h j).1)) deg
  exact ⟨odd,f,p,h,mon,rank,e,e.symm ▸ sq,i,r⟩

end
end MemoryProofs.GJField

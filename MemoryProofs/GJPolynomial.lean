import MemoryProofs.GJQuaternion
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.NumberField.Embeddings
import Mathlib.NumberTheory.KummerDedekind
import Mathlib.Algebra.Polynomial.Eval.Irreducible
open Polynomial NumberField NumberField.InfinitePlace
namespace MemoryProofs.GJPolynomial
open Finset Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem prime_poly (p n : ℕ) [Fact p.Prime] (pos : n≠0) :
    ∃ q : (ZMod p)[X], q.Monic ∧ Irreducible q ∧ q.natDegree=n := by
  obtain ⟨x,h⟩ := Field.exists_primitive_element_of_finite_bot (ZMod p) (GaloisField p n)
  have i := Algebra.IsIntegral.isIntegral (R:=ZMod p) x
  refine ⟨_,minpoly.monic i,minpoly.irreducible i,?_⟩
  rw [← IntermediateField.adjoin.finrank i,h,IntermediateField.finrank_top',GaloisField.finrank p pos]

def base (n t : ℕ) : ℤ[X] := ∏ i ∈ range n, (X-C (6*(t:ℤ)*i))
def adjust (n : ℕ) (z : ℕ → ℤ) : ℤ[X] := ∑ i ∈ range n, C (z i)*X^i
def poly (n t : ℕ) (z : ℕ → ℤ) := base n t+adjust n z

theorem shape (n t : ℕ) (z : ℕ → ℤ) :
    (poly n t z).Monic ∧ (poly n t z).natDegree=n := by
  have m : (base n t).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have d : (base n t).natDegree=n := by
    rw [base,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,Finset.sum_const,card_range,smul_eq_mul,mul_one]
  have lt : (adjust n z).degree < (base n t).degree := by
    rw [degree_eq_natDegree m.ne_zero,d]
    apply (degree_sum_le _ _).trans_lt
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast mem_range.mp hi)
  exact ⟨m.add_of_left lt,(natDegree_add_eq_left_of_degree_lt lt).trans d⟩

theorem reduction {p : ℕ} [Fact p.Prime] (hp : (6:ZMod p)=0) {n : ℕ}
    (q : (ZMod p)[X]) (mq : q.Monic) (dq : q.natDegree=n)
    (z : ℕ → ℤ) (hz : ∀ i, (z i : ZMod p)=q.coeff i) (t : ℕ) :
    (poly n t z).map (Int.castRingHom (ZMod p))=q := by
  have main : (base n t).map (Int.castRingHom (ZMod p))=X^n := by
    rw [base,Polynomial.map_prod]
    have small (i : ℕ) : (Int.castRingHom (ZMod p)) (6*(t:ℤ)*i)=0 := by simp [hp]
    simpa only [prod_const,card_range] using
      (show (∏ i ∈ range n, (X-C (6*(t:ℤ)*i)).map (Int.castRingHom (ZMod p))) =
        ∏ _i ∈ range n, (X : (ZMod p)[X]) from Finset.prod_congr rfl fun i _ => by
         rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,small,map_zero,sub_zero])
  rw [poly,Polynomial.map_add,main]
  ext i
  simp only [adjust,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,coeff_add,coeff_X_pow,finset_sum_coeff,
    coeff_C_mul_X_pow,Int.coe_castRingHom,hz,Finset.sum_ite_eq,mem_range]
  rcases lt_trichotomy i n with h|rfl|h
  · simp [h,h.ne]
  · simp [← dq,mq.coeff_natDegree]
  · simp [h.ne',not_lt.mpr h.le,coeff_eq_zero_of_natDegree_lt (dq.trans_lt h)]

theorem prescribe {n : ℕ}
    (u : (ZMod 2)[X]) (mu : u.Monic) (du : u.natDegree=n)
    (v : (ZMod 3)[X]) (mv : v.Monic) (dv : v.natDegree=n) :
    ∃ z, ∀ t, (poly n t z).map (Int.castRingHom (ZMod 2))=u ∧
      (poly n t z).map (Int.castRingHom (ZMod 3))=v := by
  let z (i : ℕ) : ℤ := 3*(u.coeff i).val-2*(v.coeff i).val
  refine ⟨z,fun t => ⟨reduction (by decide) _ mu du z ?_ t,reduction (by decide) _ mv dv z ?_ t⟩⟩
  · intro i
    simp [z,show (3:ZMod 2)=1 by decide,show (2:ZMod 2)=0 by decide]
  · intro i
    simp [z,show (3:ZMod 3)=0 by decide,show (2:ZMod 3)= -1 by decide]

end
end MemoryProofs.GJPolynomial

import MemoryProofs.GJChambers
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.GeomSum

namespace MemoryProofs.GJCoefficients
open Polynomial
open scoped Polynomial
noncomputable section
set_option autoImplicit false

local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem polynomial_dvd {d m : ℕ} (h : d ∣ m) :
    (X ^ 2^d - X : (ZMod 2)[X]) ∣ X ^ 2^m - X := by
  obtain ⟨l,rfl⟩ := h
  have factor (a : ℕ) : (X ^ 2^a - X : (ZMod 2)[X])=X*(X ^ (2^a-1)-1) := by
    have pos : 0 < (2:ℕ)^a := by positivity
    rw [mul_sub,mul_one,← pow_succ',Nat.sub_add_cancel pos]
  rw [factor,factor]
  have hd := nat_pow_one_sub_dvd_pow_mul_sub_one 2 d l
  obtain ⟨q,hq⟩ := hd
  apply mul_dvd_mul_left
  rw [hq,pow_mul]
  exact sub_one_dvd_pow_sub_one _ _

/-- A residue field of degree d embeds in a single finite coefficient
field whenever its degree divides the chosen common degree. -/
def embed (F : Type*) [Field F] [Fintype F] [CharP F 2]
    {d m : ℕ} (card : Fintype.card F=2^d) (hm : m≠0) (div : d ∣ m) :
    F →+* GaloisField 2 m := by
  letI : Algebra (ZMod 2) F := (ZMod.castHom (dvd_refl 2) F).toAlgebra
  let p : (ZMod 2)[X] := X ^ 2^d-X
  haveI : IsSplittingField (ZMod 2) F p := by
    unfold p
    rw [← card]
    infer_instance
  have h : Splits (algebraMap (ZMod 2) (GaloisField 2 m)) (X ^ 2^m-X) :=
    IsSplittingField.splits (GaloisField 2 m) (X ^ 2^m-X)
  have nz : (X ^ 2^m-X : (ZMod 2)[X])≠0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero _ hm (by decide)
  exact (IsSplittingField.lift F p (splits_of_splits_of_dvd _ nz h (polynomial_dvd div))).toRingHom

open GJBase GJRows GJActual NumberField
variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : Data I d K)

instance residueFinite (i : I) : Fintype (fieldAt A i) :=
  letI : Finite (fieldAt A i) := Nat.finite_of_card_ne_zero (by rw [field_card]; positivity)
  Fintype.ofFinite _

instance residueTwo (i : I) : CharP (fieldAt A i) 2 := two_char A (some i)

theorem residue_card (i : I) : Fintype.card (fieldAt A i)=2^d i := by
  rw [← Nat.card_eq_fintype_card,field_card]

include A in
theorem positive_degree (i : I) : 0<d i := by
  have h := Fintype.one_lt_card (α:=fieldAt A i)
  rw [residue_card] at h
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,pow_zero] at h
  exact (lt_irrefl _) h

def commonDegree (d : I → ℕ) := ∏ i, d i

include A in
theorem common_pos : 0<commonDegree d := by
  exact Finset.prod_pos (fun i _ => positive_degree A i)

abbrev Coeff (d : I → ℕ) := GaloisField 2 (commonDegree d)

include A in
theorem coefficient_card : Nat.card (Coeff d)=2^(commonDegree d) :=
  GaloisField.card 2 _ (common_pos A).ne'

def residueEmbedding (i : I) : fieldAt A i →+* Coeff d :=
  embed _ (residue_card A i) (common_pos A).ne'
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i))

end
end MemoryProofs.GJCoefficients

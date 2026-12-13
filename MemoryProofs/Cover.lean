import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace MemoryProofs.Cover
open scoped BigOperators

/- A degree-m cell cover has a fiber over each cell. The front/back incidence
lifts may permute sheets differently for each summand of the ordered diagonal.
Stalks and coefficient products are pulled back, as required in Section S6. -/
variable {C A B : Type*} {F : Type*} [Field F] [Fintype C]
variable {P : C → Type*} [∀ c, AddCommMonoid (P c)]
variable {D : C → Type*} {V : A → Type*} {W : B → Type*}
variable {Terms : C → Type*} [∀ c, Fintype (Terms c)]
variable (front : (c : C) → Terms c → A) (back : (c : C) → Terms c → B)
variable (product : ∀ c j, V (front c j) → W (back c j) → P c)
variable (a : ∀ f, V f) (b : ∀ f, W f)

def cup (c : C) : P c := ∑ j, product c j (a (front c j)) (b (back c j))

variable {Sheet : C → Type*} {LeftSheet : A → Type*} {RightSheet : B → Type*}
variable (frontLift : ∀ c j, Sheet c ≃ LeftSheet (front c j))
variable (backLift : ∀ c j, Sheet c ≃ RightSheet (back c j))

def pull {Z : Type*} {E S : Z → Type*} (v : ∀ z, E z) (z : Z) (_ : S z) : E z := v z

def liftedCup (c : C) (u : Sheet c) : P c :=
  ∑ j, product c j (pull a _ (frontLift c j u)) (pull b _ (backLift c j u))

omit [Fintype C] in
theorem cup_natural (c : C) (u : Sheet c) :
    liftedCup front back product a b frontLift backLift c u = cup front back product a b c := rfl

variable [∀ c, Fintype (Sheet c)] (pair : ∀ c, P c → D c → F) (ξ : ∀ c, D c)

/-- Evaluation against the transferred chain sums the pulled coefficient over
every lift. The equality already holds for cochains and chains before passage
to cohomology, so no closedness or normal-cover assumption is needed here. -/
theorem transfer_pairing (m : ℕ) (degree : ∀ c, Fintype.card (Sheet c) = m) :
    (∑ c, ∑ u : Sheet c, pair c (liftedCup front back product a b frontLift backLift c u) (ξ c)) =
      (m : F) * ∑ c, pair c (cup front back product a b c) (ξ c) := by
  simp only [cup_natural, Finset.sum_const, Finset.card_univ, degree, nsmul_eq_mul, Finset.mul_sum]

theorem odd_transfer [CharP F 2] (m : ℕ) (degree : ∀ c, Fintype.card (Sheet c) = m)
    (odd : Odd m) :
    (∑ c, ∑ u : Sheet c, pair c (liftedCup front back product a b frontLift backLift c u) (ξ c)) =
      ∑ c, pair c (cup front back product a b c) (ξ c) := by
  rw [transfer_pairing front back product a b frontLift backLift pair ξ m degree]
  obtain ⟨k,hk⟩ := odd
  rw [hk]
  push_cast
  have two : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [two]; ring

end MemoryProofs.Cover

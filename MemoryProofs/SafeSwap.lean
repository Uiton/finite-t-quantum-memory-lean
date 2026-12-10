import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

namespace MemoryProofs.SafeSwap
open Matrix
open scoped BigOperators

inductive Axis | X | Y | Z deriving DecidableEq, Fintype
def xbit : Axis → ℕ | .X | .Y => 1 | .Z => 0
def zbit : Axis → ℕ | .Y | .Z => 1 | .X => 0
variable {I L S T : Type*}
abbrev Word (I : Type*) := List (I × Axis)
def wx : Word I → ℕ | [] => 0 | a :: w => xbit a.2 + wx w
def wz : Word I → ℕ | [] => 0 | a :: w => zbit a.2 + wz w

theorem y_cost (i : I) (w : Word I) :
    wx ((i, .Y) :: w) = 1 + wx w ∧ wz ((i, .Y) :: w) = 1 + wz w := ⟨rfl,rfl⟩

variable [AddCommGroup S] [AddCommGroup T]
def syndrome (hx : I → S) (hz : I → T) : Word I → S × T
  | [] => 0
  | (i,a) :: w => (match a with
    | .X => (hx i,0)
    | .Y => (hx i,hz i)
    | .Z => (0,hz i)) + syndrome hx hz w

theorem y_syndrome (hx : I → S) (hz : I → T) (i : I) (w : Word I) :
    syndrome hx hz ((i,.Y) :: w) = (hx i,hz i) + syndrome hx hz w := rfl

def Safe (hx : I → S) (hz : I → T) (r : ℝ) (s : S × T) : Prop :=
  ∃ w : Word I, syndrome hx hz w = s ∧ (wx w : ℝ) ≤ r ∧ (wz w : ℝ) ≤ r

variable [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T]
abbrev Chip (L S T : Type*) := L × (S × T)
variable (A : I × Axis → Matrix (Chip L S T) (Chip L S T) ℂ)
def wordMatrix : Word I → Matrix (Chip L S T) (Chip L S T) ℂ
  | [] => 1
  | a :: w => A a * wordMatrix w

/-- The operational decoding radius. A correctable word maps the entire zero-syndrome
column to the section for its syndrome, up to one common nonzero scalar. -/
def Corrects (hx : I → S) (hz : I → T) (radius : ℝ) : Prop :=
  ∀ w : Word I, (wx w : ℝ) < radius → (wz w : ℝ) < radius →
    ∃ u : ℂ, u ≠ 0 ∧ ∀ (l : L) (j : Chip L S T),
      wordMatrix A w j (l,0) = if j = (l,syndrome hx hz w) then u else 0

/-- The outgoing column is controlled even when its destination lies outside Safe. -/
theorem safe_edge (hx : I → S) (hz : I → T) {r R : ℝ}
    (margin : r + 1 < R) (dec : Corrects A hx hz R)
    {s : S × T} (hs : Safe hx hz r s) (a : I × Axis) :
    ∃ t : S × T, ∃ u : ℂ, ∀ (l : L) (j : Chip L S T),
      A a j (l,s) = if j = (l,t) then u else 0 := by
  classical
  obtain ⟨w, hw, hX, hZ⟩ := hs
  have bx : (xbit a.2 : ℝ) ≤ 1 := by cases a.2 <;> norm_num [xbit]
  have bz : (zbit a.2 : ℝ) ≤ 1 := by cases a.2 <;> norm_num [zbit]
  obtain ⟨u,hu,cu⟩ := dec w (by linarith) (by linarith)
  obtain ⟨v,_,cv⟩ := dec (a :: w) (by simp only [wx, Nat.cast_add]; linarith)
    (by simp only [wz, Nat.cast_add]; linarith)
  refine ⟨syndrome hx hz (a :: w), v/u, ?_⟩
  intro l j
  have eq := cv l j
  simp only [wordMatrix, Matrix.mul_apply, cu, ← Finset.sum_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hw] at eq
  by_cases h : j = (l,syndrome hx hz (a :: w))
  · rw [if_pos h] at eq ⊢
    exact (eq_div_iff hu).2 eq
  · rw [if_neg h] at eq ⊢
    exact (mul_eq_zero.mp eq).resolve_right hu

abbrev Extended (L S T : Type*) := L × (L × (S × T))
def flip (p : Extended L S T) : Extended L S T := (p.2.1, p.1, p.2.2)
omit [AddCommGroup S] [AddCommGroup T] [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
@[simp] theorem flip_flip (p : Extended L S T) : flip (flip p) = p := rfl
omit [AddCommGroup S] [AddCommGroup T] [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem eq_flip_iff (p q : Extended L S T) : p = flip q ↔ q = flip p := by
  constructor <;> rintro rfl <;> simp

variable {B : Type*} [Ring B] [Algebra ℂ B]
def swap : Matrix (Extended L S T) (Extended L S T) B :=
  fun i j => if i = flip j then 1 else 0
noncomputable def proj (safe : S × T → Prop) : Matrix (Extended L S T) (Extended L S T) B :=
  by classical exact Matrix.diagonal (fun j => if safe j.2.2 then 1 else 0)
def liftTerm (P : Matrix (Chip L S T) (Chip L S T) ℂ) (b : B) :
    Matrix (Extended L S T) (Extended L S T) B :=
  fun i j => if i.1 = j.1 then algebraMap ℂ B (P i.2 j.2) * b else 0
def background (e : S × T → B) : Matrix (Extended L S T) (Extended L S T) B :=
  Matrix.diagonal (fun j => e j.2.2)
def EdgeInvariant (safe : S × T → Prop)
    (H : Matrix (Extended L S T) (Extended L S T) B) : Prop :=
  ∀ i j, safe j.2.2 → H i (flip j) = H (flip i) j

omit [AddCommGroup S] [AddCommGroup T] [Fintype L] [Fintype S] [Fintype T] in
theorem lift_invariant (safe : S × T → Prop)
    (P : Matrix (Chip L S T) (Chip L S T) ℂ) (b : B)
    (hc : ∀ s, safe s → ∃ t : S × T, ∃ u : ℂ, ∀ l j,
      P j (l,s) = if j = (l,t) then u else 0) : EdgeInvariant safe (liftTerm P b) := by
  rintro ⟨m,l,s'⟩ ⟨n,k,s⟩ hs
  obtain ⟨t,u,h⟩ := hc s hs
  by_cases h₁ : m = k <;> by_cases h₂ : l = n <;>
    simp [liftTerm, flip, h, h₁, h₂, Prod.mk.injEq]

omit [AddCommGroup S] [AddCommGroup T] [Fintype L] [Fintype S] [Fintype T] [Algebra ℂ B] in
theorem background_invariant (safe : S × T → Prop) (e : S × T → B) :
    EdgeInvariant (L := L) safe (background e) := by
  rintro i j _
  by_cases h : i = flip j
  · subst i; simp [background, flip]
  · have hh : flip i ≠ j := fun eq => h (by rw [← eq]; simp)
    simp [background, Matrix.diagonal_apply, h, hh]

omit [AddCommGroup S] [AddCommGroup T] [Algebra ℂ B] in
theorem projected_commutator {safe : S × T → Prop}
    {H : Matrix (Extended L S T) (Extended L S T) B} (h : EdgeInvariant safe H) :
    (H * swap - swap * H) * proj safe = 0 := by
  classical
  ext i j
  rw [proj, Matrix.mul_diagonal]
  by_cases hs : safe j.2.2
  · simp only [hs, if_true, mul_one, Matrix.sub_apply, Matrix.mul_apply, swap,
      mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    simp only [eq_flip_iff i, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact sub_eq_zero.mpr (h i j hs)
  · simp [hs]

/-- B may be the full bath matrix algebra or an endomorphism algebra on a common
invariant domain. Scalars in the bath algebra give arbitrary one-site disorder.
The background e(s) includes both check energies and the free bath Hamiltonian. -/
theorem total_safe_commutes [Fintype I] (hx : I → S) (hz : I → T)
    (c d α : ℝ) (margin : c*d+1 < α*d) (dec : Corrects A hx hz (α*d))
    (e : S × T → B) (coupling : I × Axis → B) :
    ((background e + ∑ a, liftTerm (A a) (coupling a)) * swap -
     swap * (background e + ∑ a, liftTerm (A a) (coupling a))) *
      proj (Safe hx hz (c*d)) = 0 := by
  apply projected_commutator
  intro i j hs
  simp only [Matrix.add_apply, Matrix.sum_apply]
  congr 1
  · exact background_invariant _ e i j hs
  · apply Finset.sum_congr rfl
    intro a _
    exact lift_invariant _ (A a) (coupling a) (fun _ hs' => safe_edge A hx hz margin dec hs' a) i j hs

end MemoryProofs.SafeSwap

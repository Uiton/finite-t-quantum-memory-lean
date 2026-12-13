import MemoryProofs.CSSAnchorSplit
import MemoryProofs.CSSFlagContraction
import MemoryProofs.CSSQuotientChecks

namespace MemoryProofs.CSSFlagGeometry
open Matrix Finset MemoryProofs.CSSFlagContraction
open scoped Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {K A B : Type*} [Field K] [CharP K 2]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def restrictTo (R : A → Prop) (d : Matrix A A K) : Matrix (Subtype R) (Subtype R) K :=
  d.submatrix Subtype.val Subtype.val

omit [DecidableEq A] [CharP K 2] in
/-- The complement of the flag set cannot contribute an intermediate
state to a product ending in a flag. -/
theorem restrict_mul (R : A → Prop) [DecidablePred R] (d e : Matrix A A K)
    (stable : ∀ i j, R i → d i j ≠ 0 → R j) :
    restrictTo R d * restrictTo R e=restrictTo R (d*e) := by
  ext i j
  have both := Fintype.sum_subtype_add_sum_subtype R (fun k => d i.val k*e k j.val)
  have vanish : (∑ k : {k // ¬ R k}, d i.val k.val * e k.val j.val)=0 := by
    apply sum_eq_zero
    intro k _
    have h : d i.val k.val=0 := by
      by_contra ne
      exact k.property (stable _ _ i.property ne)
    rw [h,zero_mul]
  rw [vanish,add_zero] at both
  exact both

omit [CharP K 2] in
/-- A flag records a lower face and an upper face with a stalk coordinate.
Horizontal incidence raises the lower face, dual vertical incidence lowers
the upper face. The two order-ideal conditions follow from transitivity. -/
theorem flag_differentials (R : A × B → Prop) [DecidablePred R]
    (a : Matrix A A K) (b : Matrix B B K)
    (a2 : a*a=0) (b2 : b*b=0)
    (down : ∀ i j k, R (i,k) → a i j ≠ 0 → R (j,k))
    (up : ∀ i j k, R (k,i) → b i j ≠ 0 → R (k,j)) :
    let H := restrictTo R (a ⊗ₖ (1 : Matrix B B K))
    let V := restrictTo R ((1 : Matrix A A K) ⊗ₖ b)
    H*H=0 ∧ V*V=0 ∧ H*V=V*H := by
  have hs : ∀ i j, R i → (a ⊗ₖ (1 : Matrix B B K)) i j≠0 → R j := by
    rintro ⟨i,k⟩ ⟨j,l⟩ hi nz
    by_cases h : k=l
    · subst l
      exact down i j k hi (by simpa [Matrix.kroneckerMap_apply] using nz)
    · simp [Matrix.kroneckerMap_apply,Matrix.one_apply,h] at nz
  have vs : ∀ i j, R i → ((1 : Matrix A A K) ⊗ₖ b) i j≠0 → R j := by
    rintro ⟨k,i⟩ ⟨l,j⟩ hi nz
    by_cases h : k=l
    · subst l
      exact up i j k hi (by simpa [Matrix.kroneckerMap_apply] using nz)
    · simp [Matrix.kroneckerMap_apply,Matrix.one_apply,h] at nz
  dsimp only
  rw [restrict_mul R _ _ hs,restrict_mul R _ _ vs,restrict_mul R _ _ hs,
    restrict_mul R _ _ vs]
  simp only [← mul_kronecker_mul,a2,b2,zero_kronecker,kronecker_zero,Matrix.mul_one,Matrix.one_mul]
  exact ⟨rfl,rfl,trivial⟩

omit [DecidableEq A] [CharP K 2] [Fintype B] [DecidableEq B] in
private theorem mul_entry {D : Type*} (d : Matrix A A K) (e : Matrix A D K)
    (i : A) (j : D) (nz : (d*e) i j≠0) :
    ∃ k, d i k≠0 ∧ e k j≠0 := by
  by_contra! none
  apply nz
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases h : d i k=0
  · rw [h,zero_mul]
  · rw [none _ h,mul_zero]

/-- A contraction at the extreme grade induces the second differential
on its retained coordinates. No chain map on that space is presumed. -/
theorem induced [Nonempty A] (x : Data K A B) (δ : Matrix A A K)
    (r2 : δ*δ=0) (comm : x.d*δ=δ*x.d)
    (grade rank : A → ℕ) (dim : ℕ)
    (bounded : ∀ i, rank i≤dim)
    (shift : ∀ i j, δ i j≠0 → grade i=grade j ∧ rank i<rank j)
    (hom : ∀ i j, x.h i j≠0 → grade i<grade j ∧ rank i=rank j)
    (atEnd : ∀ i j, x.i i j≠0 → grade i=0) :
    let b := x.p*δ*x.i
    let D := x.d+δ
    let S := ∑ j ∈ range (dim+1), (δ*x.h)^j
    let P := x.p*S
    let H := x.h*S
    b*b=0 ∧ P*x.i=1 ∧ D*x.i=x.i*b ∧ P*D=b*P ∧ D*H+H*D=1+x.i*P := by
  have lower (i j : A) (nz : (δ*x.h) i j≠0) : rank i<rank j := by
    obtain ⟨k,a,b⟩ := mul_entry δ x.h i j nz
    exact (shift _ _ a).2.trans_eq (hom _ _ b).2
  have zero : x.h*(δ*x.i)=0 := by
    ext i j
    rw [Matrix.zero_apply]
    by_contra nz
    obtain ⟨k,a,b⟩ := mul_entry x.h (δ*x.i) i j nz
    obtain ⟨l,c,d⟩ := mul_entry δ x.i k j b
    have lt := (hom _ _ a).1
    rw [(shift _ _ c).1,atEnd _ _ d] at lt
    exact Nat.not_lt_zero _ lt
  have cycle : x.d*(δ*x.i)=0 := by
    rw [← Matrix.mul_assoc,comm,Matrix.mul_assoc,x.closed,Matrix.mul_zero]
  have keep : δ*x.i=x.i*(x.p*δ*x.i) := by
    have eq := congrArg (fun M : Matrix A A K => M*(δ*x.i)) x.contract
    dsimp only at eq
    rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc x.h,zero,cycle,
      Matrix.mul_zero,Matrix.mul_zero,add_zero,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc x.p] at eq
    have neg : -(δ*x.i)=δ*x.i := by
      apply neg_eq_of_add_eq_zero_right
      ext i j
      rw [Matrix.add_apply,← two_mul,show (2:K)=0 from CharP.cast_eq_zero K 2,zero_mul]
      rfl
    exact neg.symm.trans (neg_eq_of_add_eq_zero_right eq.symm)
  exact perturbed x δ _ rank (dim+1) (fun i => Nat.lt_succ_of_le (bounded i)) lower r2 comm keep

/-- Only the lowering homotopy and the bottom inclusion are needed:
the projection need not preserve every positive grade. -/
structure Graded (x : Data K A B) (r : A → ℕ) : Prop where
  hom : ∀ i j, x.h i j≠0 → r i<r j
  base : ∀ i j, x.i i j≠0 → r i=0

variable {U W : Type*} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

/-- In the second tensor term the preceding projection lands at grade
zero. This proves strict lowering even when the first factor is large. -/
theorem tensor_grading (x : Data K A B) (y : Data K U W) (r : A → ℕ) (s : U → ℕ)
    (gx : Graded x r) (gy : Graded y s) :
    Graded (tensor x y) (fun z => r z.1 + s z.2) := by
  constructor
  · rintro ⟨i,k⟩ ⟨j,l⟩ ne
    change r i+s k < r j+s l
    by_cases a : x.h i j ≠ 0 ∧ k=l
    · rw [a.2]
      exact Nat.add_lt_add_right (gx.hom _ _ a.1) _
    have zero : x.h i j*(1 : Matrix U U K) k l=0 := by
      by_cases h : k=l
      · rw [show x.h i j=0 by by_contra nz; exact a ⟨nz,h⟩,zero_mul]
      · simp [Matrix.one_apply,h]
    change x.h i j*(1 : Matrix U U K) k l+(x.i*x.p) i j*y.h k l≠0 at ne
    rw [zero,zero_add] at ne
    obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp ne
    have low : r i=0 := by
      by_contra h
      apply nx
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro a _
      rw [show x.i i a=0 by by_contra n; exact h (gx.base _ _ n),zero_mul]
    rw [low,zero_add]
    exact (gy.hom _ _ ny).trans_le (Nat.le_add_left _ _)
  · rintro ⟨i,k⟩ ⟨j,l⟩ ne
    change x.i i j*y.i k l ≠ 0 at ne
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ne
    exact (congrArg₂ Nat.add (gx.base _ _ a) (gy.base _ _ b)).trans rfl

def intervalRank (i : Fin 3) : ℕ := if i=2 then 1 else 0

theorem interval_graded : Graded (interval K) intervalRank := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [intervalRank,interval]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [intervalRank,interval]

theorem coefficient_graded : Graded (coefficients K A) (fun _ => 0) := by
  constructor <;> simp [coefficients]

theorem cube_graded : Graded (cube4 K A)
    (fun z => intervalRank z.1 + (intervalRank z.2.1 +
      (intervalRank z.2.2.1 + (intervalRank z.2.2.2.1 + 0)))) :=
  tensor_grading _ _ _ _ interval_graded (tensor_grading _ _ _ _ interval_graded
    (tensor_grading _ _ _ _ interval_graded (tensor_grading _ _ _ _ interval_graded
      coefficient_graded)))

/-- Assemble facewise contractions. In four dimensions the second
differential changes the transverse rank at most four times. -/
theorem assembled_maps {T : Type*} [DecidableEq T] [Fintype T] {P Q : T → Type*}
    [∀ t, Fintype (P t)] [∀ t, Fintype (Q t)]
    [∀ t, DecidableEq (P t)] [∀ t, DecidableEq (Q t)] [Nonempty (Sigma P)]
    (x : ∀ t, Data K (P t) (Q t)) (grade : Sigma P → ℕ) (rank : T → ℕ)
    (localGrades : ∀ t, Graded (x t) (fun i => grade ⟨t,i⟩))
    (δ : Matrix (Sigma P) (Sigma P) K) (r2 : δ*δ=0)
    (comm : (assemble x).d*δ=δ*(assemble x).d)
    (bounded : ∀ t, rank t≤4)
    (shift : ∀ i j, δ i j≠0 → grade i=grade j ∧ rank i.1<rank j.1) :
    let a := assemble x
    let b := a.p*δ*a.i
    let D := a.d+δ
    let S := ∑ j ∈ range 5, (δ*a.h)^j
    let p := a.p*S
    let H := a.h*S
    b*b=0 ∧ p*a.i=1 ∧ D*a.i=a.i*b ∧ p*D=b*p ∧ D*H+H*D=1+a.i*p := by
  apply induced (assemble x) δ r2 comm grade (fun i => rank i.1) 4 (fun i => bounded i.1) shift
  · rintro ⟨t,i⟩ ⟨s,j⟩ h
    by_cases eq : t=s
    · subst s
      simp only [assemble,blockDiagonal'_apply_eq] at h
      exact ⟨(localGrades t).hom i j h,rfl⟩
    · simp [assemble,blockDiagonal'_apply',eq] at h
  · rintro ⟨t,i⟩ ⟨s,j⟩ h
    by_cases eq : t=s
    · subst s
      simp only [assemble,blockDiagonal'_apply_eq] at h
      exact (localGrades t).base i j h
    · simp [assemble,blockDiagonal'_apply',eq] at h

open MemoryProofs.CSSAnchorSplit

/-- In the dual complex the edge-coordinate summand is at grade zero
and the message summand is at grade one. -/
theorem vertical_grading (G : Matrix B A K) (inj : Function.Injective G.mulVec) :
    Graded (vertical G inj) (Sum.elim (fun _ => 1) (fun _ => 0)) := by
  have h := Classical.choose_spec (vertical_graded_exists G inj)
  constructor
  · intro i j nz
    obtain ⟨hi,hj⟩ := h.2.1 i j nz
    cases i <;> cases j <;> simp_all only [Sum.isRight_inl,Sum.isRight_inr,
      Sum.isLeft_inl,Sum.isLeft_inr,Bool.false_eq_true,Sum.elim_inl,Sum.elim_inr,zero_lt_one]
  · intro i j nz
    have hi := h.2.2 i j nz
    cases i <;> simp at hi ⊢

end
end MemoryProofs.CSSFlagGeometry

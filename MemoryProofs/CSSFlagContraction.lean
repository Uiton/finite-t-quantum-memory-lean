import MemoryProofs.CSSFinitePerturbation
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Matrix.Block

namespace MemoryProofs.CSSFlagContraction
open Matrix Finset
open scoped Kronecker
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K A B C E : Type*} [CommRing K] [CharP K 2]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]

/-- A contraction to a complex with zero differential on its retained space. -/
structure Data (K A B : Type*) [CommRing K] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] where
  d : Matrix A A K
  h : Matrix A A K
  i : Matrix A B K
  p : Matrix B A K
  square : d*d=0
  retract : p*i=1
  closed : d*i=0
  coclosed : p*d=0
  side : h*i=0
  contract : d*h+h*d=1+i*p

private theorem twice {R : Type*} [Ring R] [CharP R 2] (a : R) : a+a=0 := by
  rw [← two_mul,show (2:R)=0 from CharP.cast_eq_zero R 2,zero_mul]

def coefficients (K A : Type*) [CommRing K] [CharP K 2] [Fintype A] [DecidableEq A] :
    Data K A A where
  d := 0
  h := 0
  i := 1
  p := 1
  square := Matrix.zero_mul _
  retract := Matrix.one_mul _
  closed := Matrix.zero_mul _
  coclosed := Matrix.mul_zero _
  side := Matrix.zero_mul _
  contract := by
    ext i j
    simp only [Matrix.zero_mul,add_zero,Matrix.one_mul,Matrix.add_apply,Matrix.zero_apply,twice]

/-- The ordered tensor homotopy is h ⊗ 1 + ip ⊗ h. Cross terms cancel
in characteristic two, including terms from nontrivial projections. -/
def tensor (x : Data K A B) (y : Data K C E) : Data K (A × C) (B × E) where
  d := x.d ⊗ₖ (1 : Matrix C C K) + (1 : Matrix A A K) ⊗ₖ y.d
  h := x.h ⊗ₖ (1 : Matrix C C K) + (x.i*x.p) ⊗ₖ y.h
  i := x.i ⊗ₖ y.i
  p := x.p ⊗ₖ y.p
  square := by
    simp only [Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,x.square,y.square,
      Matrix.mul_one,Matrix.one_mul,zero_kronecker,kronecker_zero,zero_add,add_zero]
    ext i j
    rw [Matrix.add_apply,twice,Matrix.zero_apply]
  retract := by rw [← mul_kronecker_mul,x.retract,y.retract,one_kronecker_one]
  closed := by simp only [Matrix.add_mul,← mul_kronecker_mul,x.closed,y.closed,zero_kronecker,
    kronecker_zero,add_zero]
  coclosed := by simp only [Matrix.mul_add,← mul_kronecker_mul,x.coclosed,y.coclosed,
    zero_kronecker,kronecker_zero,add_zero]
  side := by simp only [Matrix.add_mul,← mul_kronecker_mul,x.side,y.side,zero_kronecker,
    kronecker_zero,add_zero]
  contract := by
    have l : x.d*(x.i*x.p)=0 := by rw [← Matrix.mul_assoc,x.closed,Matrix.zero_mul]
    have r : x.i*x.p*x.d=0 := by rw [Matrix.mul_assoc,x.coclosed,Matrix.mul_zero]
    simp only [Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,l,r,
      Matrix.mul_one,Matrix.one_mul,zero_kronecker,kronecker_zero,zero_add,add_zero]
    have cancel (a : Matrix (A × C) (A × C) K) : a+a=0 := by
      ext i j; rw [Matrix.add_apply,twice,Matrix.zero_apply]
    calc
      _ = ((x.d*x.h+x.h*x.d) ⊗ₖ (1 : Matrix C C K) +
          (x.i*x.p) ⊗ₖ (y.d*y.h+y.h*y.d)) + (x.h ⊗ₖ y.d + x.h ⊗ₖ y.d) := by
        rw [add_kronecker,kronecker_add]; abel
      _ = _ := by
        rw [cancel,add_zero,x.contract,y.contract,add_kronecker,kronecker_add,
          one_kronecker_one,← add_assoc,add_assoc 1,cancel,add_zero]

/-- Cochain order: left vertex, right vertex, edge. -/
def interval (K : Type*) [CommRing K] [CharP K 2] : Data K (Fin 3) (Fin 1) where
  d := !![0,0,0; 0,0,0; 1,1,0]
  h := !![0,0,0; 0,0,1; 0,0,0]
  i := !![1;1;0]
  p := !![1,0,0]
  square := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]
  retract := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply,Fin.sum_univ_succ]
  closed := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,twice]
  coclosed := by ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]
  side := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]
  contract := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,twice]

/-- A cube of four intervals with arbitrary stalk coordinates. -/
def cube4 (K A : Type*) [CommRing K] [CharP K 2] [Fintype A] [DecidableEq A] :=
  tensor (interval K) (tensor (interval K) (tensor (interval K)
    (tensor (interval K) (coefficients K A))))

/-- The second differential and its grading are the remaining inputs
to the perturbed retraction. There is no contracted-complex hypothesis. -/
theorem perturbed [Nonempty A] (x : Data K A B) (δ : Matrix A A K) (b : Matrix B B K)
    (rank : A → ℕ) (n : ℕ) (bounded : ∀ i, rank i<n)
    (lower : ∀ i j, (δ*x.h) i j≠0 → rank i<rank j)
    (r2 : δ*δ=0) (dr : x.d*δ=δ*x.d) (control : δ*x.i=x.i*b) :
    let D := x.d+δ
    let S := ∑ j ∈ range n, (δ*x.h)^j
    let P := x.p*S
    let H := x.h*S
    b*b=0 ∧ P*x.i=1 ∧ D*x.i=x.i*b ∧ P*D=b*P ∧ D*H+H*D=1+x.i*P :=
  CSSFinitePerturbation.chain_maps_from_contraction x.d δ x.h x.i x.p b n
    x.square r2 dr x.retract x.closed x.side control x.contract
    (CSSFinitePerturbation.nilpotent_by_grading _ rank lower n bounded)

/-- Independent local contractions on upper faces or on anchors assemble
even when different stalks have different dimensions. -/
def assemble {T : Type*} [DecidableEq T] [Fintype T] {P Q : T → Type*}
    [∀ t, Fintype (P t)] [∀ t, Fintype (Q t)]
    [∀ t, DecidableEq (P t)] [∀ t, DecidableEq (Q t)]
    (x : ∀ t, Data K (P t) (Q t)) : Data K (Sigma P) (Sigma Q) where
  d := blockDiagonal' (fun t => (x t).d)
  h := blockDiagonal' (fun t => (x t).h)
  i := blockDiagonal' (fun t => (x t).i)
  p := blockDiagonal' (fun t => (x t).p)
  square := by
    rw [← blockDiagonal'_mul]
    simp only [Data.square]
    exact blockDiagonal'_zero
  retract := by
    rw [← blockDiagonal'_mul]
    simp only [Data.retract]
    exact blockDiagonal'_one
  closed := by
    rw [← blockDiagonal'_mul]
    simp only [Data.closed]
    exact blockDiagonal'_zero
  coclosed := by
    rw [← blockDiagonal'_mul]
    simp only [Data.coclosed]
    exact blockDiagonal'_zero
  side := by
    rw [← blockDiagonal'_mul]
    simp only [Data.side]
    exact blockDiagonal'_zero
  contract := by
    rw [← blockDiagonal'_mul,← blockDiagonal'_mul,← blockDiagonal'_mul,
      ← blockDiagonal'_add]
    simp only [Pi.add_def,Data.contract]
    exact (blockDiagonal'_add (1 : ∀ t, Matrix (P t) (P t) K)
      (fun t => (x t).i*(x t).p)).trans (by rw [blockDiagonal'_one])

end MemoryProofs.CSSFlagContraction

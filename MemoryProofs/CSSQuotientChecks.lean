import MemoryProofs.CSSCongruenceLift
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace MemoryProofs.CSSQuotientChecks
open Matrix Finset MemoryProofs.CSSCongruenceLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {I J L K Q : Type*} [Field K] [CharP K 2] [Fintype J]

/-- The two intermediate faces of an interval of length two may have
different stalk dimensions. Sum over the stalk first, then pair faces. -/
theorem face_square {T : J → Type*} [∀ j, Fintype (T j)]
    (a : Matrix (Sigma T) I K) (b : Matrix L (Sigma T) K)
    (flip : L → I → J → J)
    (invol : ∀ l i j, flip l i (flip l i j)=j)
    (distinct : ∀ l i j, (∑ t, b l ⟨j,t⟩ * a ⟨j,t⟩ i) ≠ 0 → flip l i j ≠ j)
    (agree : ∀ l i j, (∑ t, b l ⟨j,t⟩ * a ⟨j,t⟩ i) =
      ∑ t, b l ⟨flip l i j,t⟩ * a ⟨flip l i j,t⟩ i) :
    b*a=0 := by
  ext l i
  rw [Matrix.mul_apply,Matrix.zero_apply,Fintype.sum_sigma]
  apply Finset.sum_ninvolution (flip l i) _ (distinct l i) (fun _ => mem_univ _) (invol l i)
  intro j
  rw [← agree l i j,← two_mul,show (2:K)=0 from CharP.cast_eq_zero K 2,zero_mul]

variable [Group Q] [DecidableEq Q] [Fintype Q]

omit [CharP K 2] in
/-- A lift in the upper star is unique. Transporting the second
incidence by the first therefore determines the composite voltage in
every finite quotient, independent of the intermediate face. -/
theorem lift_from_stars {Γ P : Type*} [Group Γ] [Preorder P] [MulAction Γ P]
    (π : Γ →* Q) (mono : ∀ g : Γ, Monotone (fun p : P => g • p))
    (x : I → P) (y : J → P) (z : L → P)
    (a : Matrix J I K) (b : Matrix L J K)
    (v : J → I → Γ) (w : L → J → Γ) (u : L → I → Γ)
    (vx : ∀ j i, a j i≠0 → x i ≤ v j i • y j)
    (wy : ∀ l j, b l j≠0 → y j ≤ w l j • z l)
    (unique : ∀ l i (g : Γ), x i ≤ g • z l → g=u l i) (chain : b*a=0) :
    liftTable b (fun l j => π (w l j))*liftTable a (fun j i => π (v j i))=0 := by
  apply lifted_chain _ _ _ _ (fun l i => π (u l i)) _ chain
  intro l j i nz
  obtain ⟨hb,ha⟩ := mul_ne_zero_iff.mp nz
  rw [← map_mul]
  apply congrArg π
  apply unique
  rw [MulAction.mul_smul]
  exact (vx j i ha).trans (mono _ (wy l j hb))

variable {S : Type*} [Fintype S] [DecidableEq S] [Algebra (ZMod 2) K]
variable (basis : Basis S (ZMod 2) K)

/-- Restriction of scalars uses the matrix of multiplication by each
entry. An entry is a whole binary block, including in the transpose. -/
def binary (a : Matrix J I K) : Matrix (J × S) (I × S) (ZMod 2) :=
  fun j i => Algebra.leftMulMatrix basis (a j.1 i.1) j.2 i.2

omit [CharP K 2] in
theorem binary_mul (a : Matrix J I K) (b : Matrix L J K) :
    binary basis b*binary basis a=binary basis (b*a) := by
  ext ⟨l,r⟩ ⟨i,s⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,binary,map_sum,
    map_mul,Matrix.sum_apply,Matrix.mul_apply]

omit [CharP K 2] in
theorem binary_orth (a : Matrix J I K) (b : Matrix L J K) (chain : b*a=0)
    (x : I × S) (z : L × S) :
    ∑ i, (binary basis a)ᵀ x i * binary basis b z i=0 := by
  simp only [Matrix.transpose_apply,mul_comm ((binary basis a) _ _),← Matrix.mul_apply,
    binary_mul,chain]
  simp [binary]

omit [CharP K 2] [Fintype J] in
theorem binary_width [Fintype I] [DecidableEq K] (a : Matrix J I K) (r : J × S) :
    (univ.filter fun i => binary basis a r i≠0).card ≤
      (univ.filter fun i => a r.1 i≠0).card * Fintype.card S := by
  rw [← Finset.card_univ,← Finset.card_product]
  apply Finset.card_le_card
  intro i hi
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
  intro h
  exact (mem_filter.mp hi).2 (by simp [binary,h])

omit [CharP K 2] in
theorem binary_degree [DecidableEq K] (a : Matrix J I K) (r : I × S) :
    (univ.filter fun j => binary basis a j r≠0).card ≤
      (univ.filter fun j => a j r.1≠0).card * Fintype.card S := by
  rw [← Finset.card_univ,← Finset.card_product]
  apply Finset.card_le_card
  intro j hj
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
  intro h
  exact (mem_filter.mp hj).2 (by simp [binary,h])

/-- Construct the two binary CSS arrays on the finite quotient. The
hypotheses concern the upper-star action and the two intermediate
faces of each square, with no lifted chain or orthogonality premise. -/
theorem quotient_rows {T : J → Type*} [∀ j, Fintype (T j)]
    {Γ P : Type*} [Group Γ] [Preorder P] [MulAction Γ P]
    (π : Γ →* Q) (mono : ∀ g : Γ, Monotone (fun p : P => g • p))
    (x : I → P) (y : Sigma T → P) (z : L → P)
    (a : Matrix (Sigma T) I K) (b : Matrix L (Sigma T) K)
    (v : Sigma T → I → Γ) (w : L → Sigma T → Γ) (u : L → I → Γ)
    (vx : ∀ j i, a j i≠0 → x i ≤ v j i • y j)
    (wy : ∀ l j, b l j≠0 → y j ≤ w l j • z l)
    (unique : ∀ l i (g : Γ), x i ≤ g • z l → g=u l i)
    (flip : L → I → J → J) (invol : ∀ l i j, flip l i (flip l i j)=j)
    (distinct : ∀ l i j, (∑ t, b l ⟨j,t⟩ * a ⟨j,t⟩ i) ≠ 0 → flip l i j ≠ j)
    (agree : ∀ l i j, (∑ t, b l ⟨j,t⟩ * a ⟨j,t⟩ i) =
      ∑ t, b l ⟨flip l i j,t⟩ * a ⟨flip l i j,t⟩ i) :
    let X := (binary basis (liftTable a (fun j i => π (v j i))))ᵀ
    let Z := binary basis (liftTable b (fun l j => π (w l j)))
    ∀ c d, ∑ i, X c i * Z d i=0 :=
  binary_orth basis _ _ (lift_from_stars π mono x y z a b v w u vx wy unique
    (face_square a b flip invol distinct agree))

end
end MemoryProofs.CSSQuotientChecks

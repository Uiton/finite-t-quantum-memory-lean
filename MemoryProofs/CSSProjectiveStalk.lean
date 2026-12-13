import MemoryProofs.CSSAnchorSplit
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Reduced

namespace MemoryProofs.CSSProjectiveStalk
open Matrix Finset MemoryProofs.CSSAnchorSplit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {F K : Type*} [Field F] [Fintype F] [CharP F 2] [Field K] [CharP K 2]
variable (φ : F →+* K)

/-- Row for the homogeneous monomials X^j Y^(u-j), twisted on the
arguments only. The coefficient field may be a proper extension. -/
def evaluate (h u : ℕ) (x y : F) (j : Fin (u+1)) : K :=
  φ ((x^(2^h))^j.val * (y^(2^h))^(u-j.val))

def encoder (h u : ℕ) : Matrix (Option F) (Fin (u+1)) K
  | none => evaluate φ h u 1 0
  | some x => evaluate φ h u x 1

omit [Fintype F] [CharP F 2] [CharP K 2] in
theorem homogeneous (h u : ℕ) (x y a : F) (j : Fin (u+1)) :
    evaluate φ h u (a*x) (a*y) j =
      φ (a^(2^h*u)) * evaluate φ h u x y j := by
  have le : j.val ≤ u := Nat.le_of_lt_succ j.isLt
  unfold evaluate
  rw [mul_pow,mul_pow a y,mul_pow,mul_pow (a^(2^h)) (y^(2^h)),mul_mul_mul_comm,
    ← pow_add,Nat.add_sub_of_le le,pow_mul,map_mul]

omit [Fintype F] [CharP F 2] [CharP K 2] in
theorem infinity (h u : ℕ) (m : Fin (u+1) → K) :
    (encoder φ h u *ᵥ m) none = m (Fin.last u) := by
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (Fin.last u)]
  · simp [encoder,evaluate]
  · intro i _ ne
    have lt : i.val < u := by
      have : i.val ≠ u := fun a => ne (Fin.ext a)
      omega
    simp [encoder,evaluate,zero_pow (Nat.sub_pos_of_lt lt).ne']
  · simp

omit [CharP K 2] in
/-- Any u+1 distinct affine points suffice. This includes both endpoints
of the construction, with h=0 at the untwisted endpoint. -/
theorem injective (h u : ℕ) (small : u < Fintype.card F) :
    Function.Injective (encoder φ h u).mulVec := by
  let pick : Fin (u+1) ↪ F := (Fin.castLEEmb small).trans (Fintype.equivFin F).symm.toEmbedding
  let f (j : Fin (u+1)) : K := φ (iterateFrobenius F 2 h (pick j))
  have one : Function.Injective f :=
    φ.injective.comp ((iterateFrobenius_inj F 2 h).comp pick.injective)
  intro m n eq
  have z : encoder φ h u *ᵥ (m-n)=0 := by rw [Matrix.mulVec_sub,eq,sub_self]
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero one
  intro j
  have a := congrFun z (some (pick j))
  simpa [Matrix.mulVec,dotProduct,encoder,evaluate,f,iterateFrobenius_def] using a

def low (q h : ℕ) := (q-1)/(2^h+1)
def high (q h : ℕ) := q-1-2^h*low q h

theorem degrees (q h : ℕ) (hq : 0 < q) :
    low q h < q ∧ high q h < q ∧ 2^h*low q h+high q h=q-1 := by
  have le : 2^h*low q h ≤ q-1 := by
    have b := Nat.div_mul_le_self (q-1) (2^h+1)
    rw [Nat.mul_comm,Nat.add_mul,one_mul] at b
    exact (Nat.le_add_right _ _).trans b
  exact ⟨lt_of_le_of_lt (Nat.div_le_self _ _) (by omega),
    lt_of_le_of_lt (Nat.sub_le _ _) (by omega),Nat.add_sub_of_le le⟩

omit [CharP K 2] [CharP F 2] in
/-- The two endpoint evaluation characters agree for opposite diagonal
actions of a nonzero residue field element. -/
theorem endpoint_character (h : ℕ) (a : F) (ha : a≠0) :
    φ ((a⁻¹)^(2^h*low (Fintype.card F) h)) = φ (a^high (Fintype.card F) h) := by
  have eq := (degrees (Fintype.card F) h Fintype.card_pos).2.2
  apply congrArg φ
  rw [inv_pow]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add,eq,FiniteField.pow_card_sub_one_eq_one a ha]

variable [DecidableEq F]
/-- Construct the anchored differential for either projective stalk. -/
def anchor (h u : ℕ) (small : u < Fintype.card F) :=
  vertical (encoder φ h u) (injective φ h u small)

theorem anchor_differential (h u : ℕ) (small : u < Fintype.card F) :
    (anchor φ h u small).d=fromBlocks 0 (encoder φ h u)ᵀ 0 0 :=
  vertical_matrix _ _

omit [CharP K 2] in
/-- Dual encoders are exactly the annihilator of the primal ones. They
can be used as the input of the second family of anchored contractions. -/
theorem annihilator {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (G : Matrix B A K) (inj : Function.Injective G.mulVec) :
    ∃ Q : Matrix B (KernelIndex Gᵀ) K, Function.Injective Q.mulVec ∧
      ∀ v : B → K, (∃ m, Q *ᵥ m=v) ↔ Gᵀ *ᵥ v=0 := by
  obtain ⟨S,hs⟩ := dual_section G inj
  obtain ⟨Q,P,pq,dq,qp⟩ := kernel_coordinates Gᵀ S hs
  refine ⟨Q,?_,?_⟩
  · intro x y e
    have h := congrArg P.mulVec e
    simpa only [Matrix.mulVec_mulVec,pq,Matrix.one_mulVec] using h
  · intro v
    constructor
    · rintro ⟨m,rfl⟩
      rw [Matrix.mulVec_mulVec,dq,Matrix.zero_mulVec]
    · intro h
      exact ⟨P *ᵥ v,by rw [Matrix.mulVec_mulVec,qp,Matrix.sub_mulVec,Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero,sub_zero]⟩

/-- Both physical endpoint diagrams have a split vertical differential.
The complementary diagrams are built from the actual dual subspaces. -/
theorem endpoints (h : ℕ) :
    let q := Fintype.card F
    let G₀ := encoder φ h (low q h)
    let G₁ := encoder φ 0 (high q h)
    Function.Injective G₀.mulVec ∧ Function.Injective G₁.mulVec ∧
    ∃ (Q₀ : Matrix (Option F) (KernelIndex G₀ᵀ) K)
      (Q₁ : Matrix (Option F) (KernelIndex G₁ᵀ) K),
      Function.Injective Q₀.mulVec ∧ Function.Injective Q₁.mulVec ∧
      (∀ v, (∃ m, Q₀ *ᵥ m=v) ↔ G₀ᵀ *ᵥ v=0) ∧
      (∀ v, (∃ m, Q₁ *ᵥ m=v) ↔ G₁ᵀ *ᵥ v=0) ∧
      (∃ x : CSSFlagContraction.Data K (KernelIndex G₀ᵀ ⊕ Option F) (KernelIndex Q₀ᵀ ⊕ Empty),
        x.d=fromBlocks 0 Q₀ᵀ 0 0) ∧
      (∃ x : CSSFlagContraction.Data K (KernelIndex G₁ᵀ ⊕ Option F) (KernelIndex Q₁ᵀ ⊕ Empty),
        x.d=fromBlocks 0 Q₁ᵀ 0 0) := by
  intro q G₀ G₁
  obtain ⟨a,b,_⟩ := degrees q h Fintype.card_pos
  have h₀ := injective φ h _ a
  have h₁ := injective φ 0 _ b
  obtain ⟨Q₀,i₀,e₀⟩ := annihilator G₀ h₀
  obtain ⟨Q₁,i₁,e₁⟩ := annihilator G₁ h₁
  exact ⟨h₀,h₁,Q₀,Q₁,i₀,i₁,e₀,e₁,vertical_exists Q₀ i₀,vertical_exists Q₁ i₁⟩

end
end MemoryProofs.CSSProjectiveStalk

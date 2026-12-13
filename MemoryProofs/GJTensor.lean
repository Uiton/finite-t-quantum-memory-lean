import MemoryProofs.CSSAnchorSplit
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MemoryProofs.GJTensor
open Matrix
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {A B C : I → Type*}

/-- Matrix of a tensor of maps in the product bases, with a separate
index type for each factor. -/
def tensor (F : ∀ i, Matrix (A i) (B i) k) : Matrix (∀ i, A i) (∀ i, B i) k :=
  fun a b => ∏ i, F i (a i) (b i)

omit [DecidableEq I] in
theorem tensor_transpose (F : ∀ i, Matrix (A i) (B i) k) :
    (tensor F)ᵀ=tensor (fun i => (F i)ᵀ) := rfl

theorem tensor_mul [∀ i, Fintype (B i)]
    (F : ∀ i, Matrix (A i) (B i) k) (G : ∀ i, Matrix (B i) (C i) k) :
    tensor F * tensor G = tensor (fun i => F i * G i) := by
  classical
  ext a c
  simp only [Matrix.mul_apply,tensor,← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableEq I] in
theorem tensor_one [∀ i, DecidableEq (A i)] :
    tensor (fun i => (1 : Matrix (A i) (A i) k)) = 1 := by
  classical
  ext a b
  by_cases e : a=b
  · subst b
    simp [tensor,Matrix.one_apply]
  · have h : ∃ i, a i≠b i := by
      by_contra! q
      exact e (funext q)
    obtain ⟨i,hi⟩ := h
    rw [tensor,Matrix.one_apply_ne e]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.one_apply_ne hi

theorem injective_of_left_inverse {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (F : Matrix B A k) (L : Matrix A B k) (h : L*F=1) :
    Function.Injective F.mulVec := by
  intro x y eq
  have z := congrArg L.mulVec eq
  simpa only [Matrix.mulVec_mulVec,h,Matrix.one_mulVec] using z

theorem tensor_injective [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (F : ∀ i, Matrix (B i) (A i) k) (inj : ∀ i, Function.Injective (F i).mulVec) :
    Function.Injective (tensor F).mulVec := by
  classical
  have H (i : I) : ∃ L : Matrix (A i) (B i) k, L * F i=1 := by
    obtain ⟨R,h⟩ := CSSAnchorSplit.dual_section (F i) (inj i)
    exact ⟨Rᵀ,by
      have ht := congrArg Matrix.transpose h
      simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using ht⟩
  choose L hl using H
  apply injective_of_left_inverse _ (tensor L)
  rw [tensor_mul,show (fun i => L i * F i)=(fun i => 1) from funext hl,tensor_one]

theorem weighted_pullback {Q X Y : Type*} [Fintype Q] [Fintype X]
    (b : Q ≃ X) (w : Q → k) (nz : ∀ q, w q ≠ 0) (G : Matrix X Y k) [Fintype Y]
    (inj : Function.Injective G.mulVec) :
    Function.Injective (Matrix.mulVec (fun q y => w q * G (b q) y : Matrix Q Y k)) := by
  intro m n h
  apply inj
  funext x
  obtain ⟨q,rfl⟩ := b.surjective x
  have z := congrFun h q
  simp only [Matrix.mulVec,dotProduct,mul_assoc,← Finset.mul_sum] at z ⊢
  exact mul_left_cancel₀ (nz q) z

theorem transpose_nullity {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Matrix B A k) (inj : Function.Injective G.mulVec) :
    Module.finrank k (LinearMap.ker (Matrix.toLin' Gᵀ)) = Fintype.card B - Fintype.card A := by
  classical
  obtain ⟨R,h⟩ := CSSAnchorSplit.dual_section G inj
  have surj : Function.Surjective (Matrix.toLin' Gᵀ) := by
    intro m
    refine ⟨R *ᵥ m,?_⟩
    simp only [Matrix.toLin'_apply,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  have eq := (Matrix.toLin' Gᵀ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at eq
  omega

section DualFibers

variable {R U M : I → Type*}

/-- The local dual condition tests a single coordinate with all other
coordinates held fixed. -/
def FiberKernel [∀ i, Fintype (R i)] (G : ∀ i, Matrix (R i) (M i) k)
    (v : (∀ i, R i) → k) : Prop :=
  ∀ i x a, ∑ y, G i y a * v (Function.update x i y)=0

theorem tensor_col_fiber [∀ i, Fintype (R i)]
    (G : ∀ i, Matrix (R i) (M i) k) (J : ∀ i, Matrix (R i) (U i) k)
    (zero : ∀ i, (G i)ᵀ*J i=0) (s : ∀ i, U i) :
    FiberKernel G (fun x => tensor J x s) := by
  classical
  intro i x a
  let w := ∏ j ∈ (Finset.univ : Finset I).erase i, J j (x j) (s j)
  have fac (y : R i) : (∏ j, J j (Function.update x i y j) (s j))=w*J i y (s i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [tensor,fac,mul_left_comm (G i _ _),← Finset.mul_sum]
  have h := congrFun (congrFun (zero i) a) (s i)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.zero_apply] at h
  rw [h,mul_zero]

theorem tensor_fiber [∀ i, Fintype (R i)] [∀ i, Fintype (U i)]
    (G : ∀ i, Matrix (R i) (M i) k) (J : ∀ i, Matrix (R i) (U i) k)
    (zero : ∀ i, (G i)ᵀ*J i=0) (v : (∀ i, U i) → k) :
    FiberKernel G ((tensor J).mulVec v) := by
  intro i x a
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [tensor_col_fiber G J zero s i x a,zero_mul]

end DualFibers

section AxisMaps

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

def oneAxis (M : ∀ i, Matrix (A i) (A i) k) (j : I) :
    Matrix (∀ i, A i) (∀ i, A i) k :=
  tensor (fun i => if i=j then M i else 1)

theorem oneAxis_square (M : ∀ i, Matrix (A i) (A i) k) (j : I) (zero : M j*M j=0) :
    oneAxis M j * oneAxis M j=0 := by
  unfold oneAxis
  rw [tensor_mul]
  ext s t
  change (∏ i, _) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [zero]

theorem oneAxis_commutes (M : ∀ i, Matrix (A i) (A i) k) {j l : I} (ne : j≠l) :
    oneAxis M j * oneAxis M l=oneAxis M l * oneAxis M j := by
  unfold oneAxis
  rw [tensor_mul,tensor_mul]
  ext a b
  apply Finset.prod_congr rfl
  intro i _
  by_cases hj : i=j
  · subst i
    simp [ne]
  · by_cases hl : i=l <;> simp [hj,hl]

end AxisMaps

section TensorProjection

variable {R U M : I → Type*}
variable [∀ i, Fintype (R i)] [∀ i, Fintype (U i)] [∀ i, Fintype (M i)]
variable [∀ i, DecidableEq (R i)]

theorem axis_apply (P : ∀ i, Matrix (R i) (R i) k) (j : I)
    (v : (∀ i, R i) → k) (x : ∀ i, R i) :
    (oneAxis P j *ᵥ v) x = ∑ y, P j (x j) y * v (Function.update x j y) := by
  classical
  let good (t : ∀ i, R i) := ∀ i, i ≠ j → t i=x i
  have eq (t : ∀ i, R i) : oneAxis P j x t = if good t then P j (x j) (t j) else 0 := by
    by_cases hg : good t
    · rw [if_pos hg]
      have hprod : (∏ i ∈ Finset.univ.erase j, (if i=j then P i else 1) (x i) (t i)) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have h := Finset.ne_of_mem_erase hi
        rw [if_neg h,hg i h,Matrix.one_apply_eq]
      unfold oneAxis tensor
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),hprod,one_mul]
      simp
    · rw [if_neg hg]
      dsimp only [good] at hg
      push_neg at hg
      obtain ⟨i,ij,xi⟩ := hg
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [ij,Matrix.one_apply,Ne.symm xi]
  simp only [Matrix.mulVec,dotProduct,eq,ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun y _ => Function.update x j y)
  · intro y _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i ij => Function.update_of_ne ij _ _⟩
  · intro y z _ _ h
    simpa only [Function.update_self] using congrFun h j
  · intro t ht
    have hg := (Finset.mem_filter.mp ht).2
    refine ⟨t j, Finset.mem_univ _,funext fun i => ?_⟩
    by_cases h : i=j
    · subst i
      simp
    · rw [Function.update_of_ne h,hg i h]
  · intro y _
    rw [Function.update_self]

theorem tensor_fixes (P : ∀ i, Matrix (R i) (R i) k) (v : (∀ i, R i) → k)
    (hfix : ∀ i, oneAxis P i *ᵥ v=v) :
    tensor P *ᵥ v=v := by
  classical
  have sub (s : Finset I) : tensor (fun i => if i∈s then P i else 1) *ᵥ v=v := by
    induction s using Finset.induction_on with
    | empty => simp [tensor_one]
    | @insert a s ha ih =>
      have e : tensor (fun i => if i∈insert a s then P i else 1) =
          oneAxis P a * tensor (fun i => if i∈s then P i else 1) := by
        rw [oneAxis,tensor_mul]
        ext x y
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i=a
        · subst i
          simp [ha]
        · simp [hi]
      rw [e,← Matrix.mulVec_mulVec,ih,hfix]
  simpa only [Finset.mem_univ,if_true] using sub Finset.univ

theorem fiber_eq_range (G : ∀ i, Matrix (R i) (M i) k)
    (J : ∀ i, Matrix (R i) (U i) k) (R' : ∀ i, Matrix (U i) (R i) k)
    (S : ∀ i, Matrix (R i) (M i) k)
    (zero : ∀ i, (G i)ᵀ * J i=0)
    (split : ∀ i, J i*R' i=1-S i*(G i)ᵀ)
    (v : (∀ i, R i) → k) :
    FiberKernel G v ↔ ∃ z : (∀ i, U i) → k, tensor J *ᵥ z=v := by
  refine ⟨fun h => ?_,?_⟩
  · let P := fun i => J i*R' i
    have fix (i : I) : oneAxis P i *ᵥ v=v := by
      funext x
      rw [axis_apply]
      change (P i *ᵥ (fun y => v (Function.update x i y))) (x i)=v x
      change ((J i*R' i) *ᵥ _) (x i)=_
      have z : (G i)ᵀ *ᵥ (fun y => v (Function.update x i y))=0 := funext fun a => h i x a
      rw [split,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,z,Matrix.mulVec_zero,sub_zero,Matrix.one_mulVec]
      exact congrArg v (Function.update_eq_self i x)
    refine ⟨tensor R' *ᵥ v,?_⟩
    rw [Matrix.mulVec_mulVec,tensor_mul]
    exact tensor_fixes P v fix
  · rintro ⟨z,rfl⟩
    exact tensor_fiber G J zero z

end TensorProjection

end
end MemoryProofs.GJTensor

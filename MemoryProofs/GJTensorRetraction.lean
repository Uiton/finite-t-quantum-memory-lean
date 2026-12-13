import MemoryProofs.GJAnchorTensor

namespace MemoryProofs.GJTensorRetraction
open Matrix CSSFlagContraction CSSFlagGeometry GJCubical GJTensor
open scoped BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {F : Type*} [Field F] [CharP F 2]

def finite : {m : ℕ} → {A B : Fin m → Type*} →
    [∀ i, Fintype (A i)] → [∀ i, DecidableEq (A i)] →
    [∀ i, Fintype (B i)] → [∀ i, DecidableEq (B i)] →
    (∀ i, Data F (A i) (B i)) → Data F (∀ i, A i) (∀ i, B i)
  | 0, _, _, _, _, _, _, _ =>
    permute (coefficients F (Fin 1)) (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)
  | m+1, A, B, _, _, _, _, C =>
    permute (tensor (C 0) (finite (m:=m) (fun i => C i.succ)))
      (Fin.consEquiv A).symm (Fin.consEquiv B).symm

theorem finite_graded {m : ℕ} {A B : Fin m → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (C : ∀ i, Data F (A i) (B i)) (r : ∀ i, A i → ℕ) (g : ∀ i, Graded (C i) (r i)) :
    Graded (finite C) (fun x => ∑ i, r i (x i)) := by
  induction m with
  | zero =>
    have h := permute_graded (coefficients F (Fin 1)) (Equiv.ofUnique (∀ i, A i) (Fin 1))
      (Equiv.ofUnique (∀ i, B i) (Fin 1)) (fun _ => 0) (coefficient_graded (K:=F) (A:=Fin 1))
    exact (show ((fun _ : Fin 1 => 0) ∘ (Equiv.ofUnique (∀ i, A i) (Fin 1))) =
      (fun x => ∑ i, r i (x i)) by funext x; simp) ▸ h
  | succ m ih =>
    have gh := ih (fun i => C i.succ) (fun i => r i.succ) (fun i => g i.succ)
    have H := tensor_grading (C 0) (finite (fun i => C i.succ)) _ _ (g 0) gh
    have L := permute_graded _ (Fin.consEquiv A).symm (Fin.consEquiv B).symm _ H
    have e : (fun x : A 0 × (∀ i : Fin m, A i.succ) => r 0 x.1 + ∑ i, r i.succ (x.2 i)) ∘
        (Fin.consEquiv A).symm = (fun x => ∑ i, r i (x i)) := by
      funext x
      simp [Fin.sum_univ_succ,Fin.tail]
    exact e ▸ L

theorem finite_d {m : ℕ} {A B : Fin m → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (C : ∀ i, Data F (A i) (B i)) :
    (finite C).d=∑ i, oneAxis (fun j => (C j).d) i := by
  ext x y
  induction m with
  | zero => simp [finite,permute,coefficients]
  | succ m ih =>
    let t (z : ∀ i, A i) := fun i : Fin m => z i.succ
    change (C 0).d (x 0) (y 0) * (1 : Matrix _ _ F) (t x) (t y) +
      (1 : Matrix (A 0) (A 0) F) (x 0) (y 0) *
        (finite (fun i : Fin m => C i.succ)).d (t x) (t y)=_
    rw [ih,Matrix.sum_apply,Matrix.sum_apply,Fin.sum_univ_succ,Finset.mul_sum]
    congr 1
    · change _=(∏ i, (if i=0 then (C i).d else 1) (x i) (y i))
      rw [Fin.prod_univ_succ]
      symm
      simp only [if_pos rfl,Fin.succ_ne_zero,if_false]
      congr 1
      by_cases h : t x=t y
      · rw [h,Matrix.one_apply_eq]
        apply Finset.prod_eq_one
        intro i _
        have eq : x i.succ=y i.succ := congrFun h i
        rw [eq,Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne h]
        have ne : ∃ i, t x i≠t y i := by
          by_contra hz
          push_neg at hz
          exact h (funext hz)
        obtain ⟨i,hi⟩ := ne
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
    · apply Finset.sum_congr rfl
      intro i _
      change _=(∏ j, (if j=i.succ then (C j).d else 1) (x j) (y j))
      rw [Fin.prod_univ_succ]
      simp [oneAxis,GJTensor.tensor,t,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero i)]

section Similarity

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Transport a contraction through an invertible matrix on the source. -/
def basisChange (C : Data F X Y) (U V : Matrix X X F) (uv : U*V=1) :
    Data F X Y where
  d := V*C.d*U
  h := V*C.h*U
  i := V*C.i
  p := C.p*U
  square := by simp only [Matrix.mul_assoc,← Matrix.mul_assoc U,uv,Matrix.one_mul,
    ← Matrix.mul_assoc C.d,C.square,Matrix.zero_mul,Matrix.mul_zero]
  retract := by rw [Matrix.mul_assoc,← Matrix.mul_assoc U,uv,Matrix.one_mul,C.retract]
  closed := by rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc U,uv,Matrix.one_mul,C.closed,Matrix.mul_zero]
  coclosed := by
    calc
      _ = (C.p*(U*V))*C.d*U := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [uv,Matrix.mul_one,C.coclosed,Matrix.zero_mul]
  side := by rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc U,uv,Matrix.one_mul,C.side,Matrix.mul_zero]
  contract := by
    have cancel (S T : Matrix X X F) : V*S*U*(V*T*U)=V*(S*T)*U := by
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc U,uv,Matrix.one_mul]
    rw [cancel,cancel,← Matrix.add_mul,← Matrix.mul_add,C.contract,Matrix.mul_add,
      Matrix.add_mul,Matrix.mul_one,(Matrix.mul_eq_one_comm.mp uv)]
    congr 1
    simp only [Matrix.mul_assoc]

end Similarity

end
end MemoryProofs.GJTensorRetraction

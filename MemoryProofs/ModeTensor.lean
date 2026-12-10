import MemoryProofs.Modes
import MemoryProofs.TensorDynamics

namespace MemoryProofs.ModeTensor
open Matrix Finset MemoryProofs.Thermal
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
variable {J K A : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-- Tensor product written in the joint number basis. -/
def tensor (f : J → Mat K) : Mat (J → K) := fun x y => ∏ j, f j (x j) (y j)

omit [DecidableEq K] in
theorem mul (f g : J → Mat K) : tensor f*tensor g=tensor (fun j => f j*g j) := by
  ext x y
  simp only [Matrix.mul_apply,tensor,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun j i => f j (x j) i*g j i (y j))).symm

omit [DecidableEq J] [Fintype K] in
theorem one : tensor (fun _ : J => (1:Mat K))=1 := by
  classical
  ext x y
  by_cases h : x=y
  · subst y; simp [tensor,Matrix.one_apply]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    simp only [Matrix.one_apply,if_neg h,tensor]
    exact prod_eq_zero (mem_univ j) (if_neg hj)

omit [DecidableEq K] in
theorem trace (f : J → Mat K) : (tensor f).trace=∏ j, (f j).trace :=
  (Fintype.prod_sum (fun j i => f j i i)).symm

omit [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem adjoint (f : J → Mat K) : (tensor f)ᴴ=tensor (fun j => (f j)ᴴ) := by
  ext x y; simp [tensor,Matrix.conjTranspose_apply,Complex.star_def]

def localOp (j : J) (B : Mat K) : Mat (J → K) :=
  tensor (fun i => if j=i then B else 1)

omit [Fintype K] in
theorem local_adjoint (j : J) (A : Mat K) : (localOp j A)ᴴ=localOp j Aᴴ := by
  unfold localOp; rw [adjoint]; apply congrArg tensor; funext i; by_cases h : j=i <;> simp [h]

omit [Fintype K] in
theorem diag_local (j : J) (B : Mat K) (x : J → K) : localOp j B x x=B (x j) (x j) := by
  classical
  unfold localOp tensor
  rw [prod_eq_single j]
  · simp
  · intro i _ ne; simp [Ne.symm ne]
  · simp

def word (f : J → A → Mat K) (w : List (J×A)) := (w.map (fun p => localOp p.1 (f p.1 p.2))).prod

/-- Separate a labelled operator word into modes without permuting the
letters that act on a common mode. -/
theorem word_eq (f : J → A → Mat K) (w : List (J×A)) :
    word f w=tensor (fun j => ((MemoryProofs.Modes.letters w j).map (fun p => f j p.2)).prod) := by
  induction w with
  | nil => simpa [word,MemoryProofs.Modes.letters] using (one (J := J) (K := K)).symm
  | cons p w ih =>
    change localOp p.1 (f p.1 p.2)*word f w=_
    rw [ih,localOp,mul]
    apply congrArg tensor
    funext j
    by_cases h : p.1=j <;> simp [MemoryProofs.Modes.letters,List.filter_cons,h]

theorem weighted (b : J → Mat K) (f : J → A → Mat K) (w : List (J×A)) :
    (tensor b*word f w).trace=∏ j, (b j*((MemoryProofs.Modes.letters w j).map (fun p => f j p.2)).prod).trace := by
  rw [word_eq,mul,trace]

/-- Multilinearity keeps every assignment of one oscillator mode to each slot. -/
theorem assignments (f : J → A → Mat K) : ∀ n (w : Fin n → A),
    (List.ofFn (fun i => ∑ j, localOp j (f j (w i)))).prod=
      ∑ u : Fin n → J, word f (List.ofFn (fun i => (u i,w i)))
  | 0,w => by simp [word]
  | n+1,w => by
    rw [List.ofFn_succ,List.prod_cons,assignments f n]
    simp only [Matrix.sum_mul,Matrix.mul_sum]
    rw [sum_comm]
    symm
    have e := MemoryProofs.LabelledDyson.head_sum n (fun j (u : Fin n → J) =>
      localOp j (f j (w 0))*word f (List.ofFn (fun i => (u i,w i.succ))))
    simpa only [List.ofFn_succ,word,List.map_cons,List.prod_cons,Fin.tail] using e

end
end MemoryProofs.ModeTensor

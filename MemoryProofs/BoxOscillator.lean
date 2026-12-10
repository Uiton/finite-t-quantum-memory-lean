import MemoryProofs.Modes
import MemoryProofs.BranchExpansion

namespace MemoryProofs.BoxOscillator
open Matrix Finset MemoryProofs.Thermal MemoryProofs.NumberCutoff MemoryProofs.NumberCore
open MemoryProofs.BranchExpansion MemoryProofs.Modes
open scoped BigOperators Matrix.L2OpNorm
noncomputable section

/-- A linear field on the first k number states, in the orthonormal Fock basis. -/
def field (k : ℕ) (a : Field) : Mat (Fin k) := fun i j =>
  (if j.val=i.val+1 then a.1*root (i.val+1) else 0) +
  (if i.val=j.val+1 then a.2*root i.val else 0)

@[simp] theorem centered (k : ℕ) (a : Field) (i : Fin k) : field k a i i=0 := by
  simp [field]

theorem field_adjoint (k : ℕ) (a : Field) :
    (field k a)ᴴ=field k (star a.2,star a.1) := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  unfold field
  by_cases up : j.val=i.val+1
  · have dn : i.val≠j.val+1 := by omega
    simp only [if_pos up,if_neg dn,zero_add,add_zero]
    rw [up]; simp [root,Complex.star_def]
  · by_cases dn : i.val=j.val+1
    · simp only [if_neg up,if_pos dn,zero_add,add_zero]
      rw [dn]; simp [root,Complex.star_def]
    · simp [up,dn,field]

def levels (k : ℕ) (ω : ℝ) := MemoryProofs.Diagonal.realDiag (fun i : Fin k => ω*i.val)

theorem diagonal_heat {I : Type*} [Fintype I] [DecidableEq I] (E : I → ℝ) (z : ℂ) :
    heat (MemoryProofs.Diagonal.realDiag E) z=Matrix.diagonal (fun i => Complex.exp (z*(E i:ℂ))) := by
  unfold heat MemoryProofs.Diagonal.realDiag
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  apply congrArg Matrix.diagonal
  funext i
  exact congrFun Complex.exp_eq_exp_ℂ.symm _

def translate (z : ℂ) (ω : ℝ) (a : Field) : Field :=
  ((timed ω z).1*a.1,(timed ω z).2*a.2)

/-- Finite compression respects complex-time free conjugation, including both
signs of imaginary time and arbitrary real-time phases. -/
theorem rotated (k : ℕ) (ω : ℝ) (z : ℂ) (a : Field) :
    heat (levels k ω) z * field k a * heat (levels k ω) (-z)=field k (translate z ω a) := by
  unfold levels
  rw [diagonal_heat,diagonal_heat]
  ext i j
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,field,translate,timed,Complex.ofReal_mul,Complex.ofReal_natCast]
  have shift (u v : ℕ) (h : v=u+1) :
      Complex.exp (z*((ω:ℂ)*u))*Complex.exp (-z*((ω:ℂ)*v))=Complex.exp (-z*ω) := by
    rw [← Complex.exp_add,h,Nat.cast_succ]; congr 1; ring
  have back (u v : ℕ) (h : u=v+1) :
      Complex.exp (z*((ω:ℂ)*u))*Complex.exp (-z*((ω:ℂ)*v))=Complex.exp (z*ω) := by
    rw [← Complex.exp_add,h,Nat.cast_succ]; congr 1; ring
  by_cases hi : j.val=i.val+1
  · have hn : i.val≠j.val+1 := by omega
    simp only [if_pos hi,if_neg hn,add_zero]
    rw [← shift _ _ hi]; ring
  · by_cases hj : i.val=j.val+1
    · simp only [if_neg hi,if_pos hj,zero_add]
      rw [← back _ _ hj]; ring
    · simp [hi,hj]

def product (k : ℕ) (n : ℕ) (w : Fin n → Field) : Mat (Fin k) :=
  (List.ofFn (fun i => field k (w i))).prod

private theorem outside (k n : ℕ) (w : Fin n → Field) (i j : ℕ) (h : k ≤ i) :
    fock k n w i j=0 := by cases n <;> simp [fock,not_lt.mpr h]

private theorem row_step (k : ℕ) (a : Field) (v : ℕ → ℂ) (outside : ∀ i, k ≤ i → v i=0) (i : Fin k) :
    (∑ j : Fin k, field k a i j*v j.val)=
      a.1*(root (i.val+1)*v (i.val+1))+a.2*(if i.val=0 then 0 else root i.val*v (i.val-1)) := by
  simp only [field,add_mul,sum_add_distrib,ite_mul,zero_mul]
  congr 1
  · by_cases h : i.val+1<k
    · let t : Fin k := ⟨i.val+1,h⟩
      have cond (j : Fin k) : j.val=i.val+1 ↔ j=t := by change j.val=t.val ↔ j=t; exact Fin.ext_iff.symm
      simp only [cond,sum_ite_eq',mem_univ,if_true,t,mul_assoc]
    · rw [outside _ (by omega),mul_zero,mul_zero]
      exact sum_eq_zero (fun j _ => if_neg (by have := j.isLt; omega))
  · by_cases z : i.val=0
    · simp only [if_pos z,mul_zero]
      exact sum_eq_zero (fun j _ => if_neg (by omega))
    · let t : Fin k := ⟨i.val-1,by have := i.isLt; omega⟩
      have cond (j : Fin k) : i.val=j.val+1 ↔ j=t := by
        rw [Fin.ext_iff]; change _ ↔ j.val=i.val-1; omega
      simp only [cond,sum_ite_eq',mem_univ,if_true,if_neg z,t,mul_assoc]

/-- Every ordinary matrix product sums exactly the physical paths in the number box. -/
theorem product_entry (k : ℕ) : ∀ n (w : Fin n → Field) (i j : Fin k),
    product k n w i j=fock k n w i.val j.val
  | 0,w,i,j => by simp [product,fock,Matrix.one_apply,i.isLt,Fin.ext_iff]
  | n+1,w,i,j => by
    unfold product
    rw [List.ofFn_succ,List.prod_cons,Matrix.mul_apply]
    change (∑ t : Fin k, field k (w 0) i t * product k n (Fin.tail w) t j)=_
    simp only [product_entry k n]
    rw [row_step _ _ _ (fun t ht => outside k n (Fin.tail w) t j.val ht)]
    simp [fock,i.isLt]

def weight (r : ℝ) (k : ℕ) : Mat (Fin k) := Matrix.diagonal (fun i => (r:ℂ)^i.val)

theorem trace_paths (r : ℝ) (k n : ℕ) (w : Fin n → Field) :
    (weight r k * product k n w).trace=∑' i : ℕ, (r:ℂ)^i*compressed k n w i i := by
  classical
  rw [tsum_eq_sum (s := range k) (fun i hi => by
    have h : k ≤ i := Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))
    rw [← fock_diagonal,outside _ _ _ _ _ h,mul_zero])]
  simp only [Matrix.trace,Matrix.diag,weight,Matrix.diagonal_mul,product_entry,fock_diagonal]
  exact Fin.sum_univ_eq_sum_range (fun i => (r:ℂ)^i*compressed k n w i i) k

theorem partition_eq (r : ℝ) (k : ℕ) : (weight r k).trace=(partition r k:ℂ) := by
  simp only [weight,Matrix.trace_diagonal,partition,Complex.ofReal_sum,Complex.ofReal_pow]
  exact Fin.sum_univ_eq_sum_range _ k

theorem trace_word (r : ℝ) (k n : ℕ) (w : Fin n → Field) :
    (weight r k * product k n w).trace/(weight r k).trace=finiteTrace r k n w := by
  rw [partition_eq,trace_paths]; rfl

end
end MemoryProofs.BoxOscillator

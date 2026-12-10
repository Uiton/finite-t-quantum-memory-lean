import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic

namespace MemoryProofs.NumberCore
open Polynomial Finset
open scoped BigOperators
noncomputable section
abbrev Op := Module.End ℂ ℂ[X]
abbrev Field := ℂ × ℂ
def lower : Op := Polynomial.derivative
def raise : Op := LinearMap.mulLeft ℂ X
def field (s : Field) : Op := s.1 • lower + s.2 • raise
def entry (U : Op) (i j : ℕ) : ℂ := (U (X^j)).coeff i
def word : (n : ℕ) → (Fin n → Field) → Op
  | 0,_ => 1
  | n+1,w => field (w 0) * word n (Fin.tail w)

theorem ccr : lower*raise-raise*lower=1 := by
  apply LinearMap.ext; intro p
  change Polynomial.derivative (X*p)-X*Polynomial.derivative p=p
  simp [Polynomial.derivative_mul]

theorem left_lower (U : Op) (i j : ℕ) : entry (lower*U) i j = entry U (i+1) j*(i+1:ℂ) := by
  exact Polynomial.coeff_derivative _ _
theorem right_lower (U : Op) (i j : ℕ) : entry (U*lower) i j = (j:ℂ)*entry U i (j-1) := by
  change (U (Polynomial.derivative (X^j))).coeff i = _
  rw [Polynomial.derivative_X_pow,Polynomial.C_mul',map_smul,coeff_smul]; rfl
theorem left_raise (U : Op) (i j : ℕ) : entry (raise*U) (i+1) j = entry U i j := by
  exact Polynomial.coeff_X_mul _ _
theorem left_raise_zero (U : Op) (j : ℕ) : entry (raise*U) 0 j=0 := by
  change (X*U (X^j)).coeff 0=0; simp
theorem right_raise (U : Op) (i j : ℕ) : entry (U*raise) i j = entry U i (j+1) := by
  simp [entry,raise,Module.End.mul_apply,LinearMap.mulLeft_apply,pow_succ']
theorem entry_plus (U V : Op) (i j : ℕ) : entry (U+V) i j=entry U i j+entry V i j := by simp [entry]
theorem entry_scale (a : ℂ) (U : Op) (i j : ℕ) : entry (a • U) i j=a*entry U i j := by simp [entry]

/-- Column estimates on the polynomial number core, in the monomial basis.
Rescaling monomials by √(n!) gives the usual normalized occupation basis and
does not change diagonal entries of products. -/
def Growth (U : Op) := ∃ (d : ℕ) (C : ℝ), 0≤C ∧ ∀ i j, ‖entry U i j‖≤C*((j:ℝ)+1)^d

theorem growth_id : Growth 1 := by
  refine ⟨0,1,by norm_num,?_⟩
  intro i j; simp [entry,Polynomial.coeff_X_pow]; split_ifs <;> simp

theorem growth_append {U : Op} (h : Growth U) (s : Field) : Growth (U*field s) := by
  obtain ⟨d,C,hC,h⟩ := h
  refine ⟨d+1,(‖s.1‖+‖s.2‖*2^d)*C,by positivity,?_⟩
  intro i j
  have form : entry (U*field s) i j =
      s.1*((j:ℂ)*entry U i (j-1))+s.2*entry U i (j+1) := by
    rw [field,mul_add,mul_smul_comm,mul_smul_comm,entry_plus,entry_scale,entry_scale,right_lower,right_raise]
  have down : ((↑(j-1):ℝ)+1)^d ≤ ((j:ℝ)+1)^d := by
    gcongr; exact_mod_cast Nat.sub_le j 1
  have up : ((↑(j+1):ℝ)+1)^d ≤ (2:ℝ)^d*((j:ℝ)+1)^d := by
    rw [← mul_pow]; gcongr; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [form]
  apply (norm_add_le ..).trans
  simp only [norm_mul,Complex.norm_natCast]
  have lo := (h i (j-1)).trans (mul_le_mul_of_nonneg_left down hC)
  have hi := (h i (j+1)).trans (mul_le_mul_of_nonneg_left up hC)
  calc _ ≤ ‖s.1‖*((j:ℝ)*(C*((j:ℝ)+1)^d)) + ‖s.2‖*(C*(2^d*((j:ℝ)+1)^d)) := by gcongr
       _ ≤ _ := by
         rw [pow_succ]; nlinarith [mul_nonneg (norm_nonneg s.1) (mul_nonneg hC (show 0≤((j:ℝ)+1)^d by positivity)),
           mul_nonneg (show 0≤‖s.2‖*(C*((2:ℝ)^d*((j:ℝ)+1)^d)) by positivity) (Nat.cast_nonneg (α := ℝ) j)]

theorem growth_prefix : ∀ n w (U : Op), Growth U → Growth (U*word n w)
  | 0,_,U,h => by simpa [word] using h
  | n+1,w,U,h => by rw [word,← mul_assoc]; exact growth_prefix n _ _ (growth_append h _)

theorem growth_word (n : ℕ) (w : Fin n → Field) : Growth (word n w) := by
  simpa using growth_prefix n w 1 growth_id

def diagWeight (r : ℝ) (U : Op) (n : ℕ) := (r:ℂ)^n * entry U n n
def thermal (r : ℝ) (U : Op) := ((1-r:ℝ):ℂ)*∑' n, diagWeight r U n

theorem sum_weight {r : ℝ} (hr : 0<r) (hlt : r<1) {U : Op} (h : Growth U) : Summable (diagWeight r U) := by
  obtain ⟨d,C,hC,h⟩ := h
  have geo := summable_pow_mul_geometric_of_norm_lt_one d (r := r) (by simpa [Real.norm_of_nonneg hr.le] using hlt)
  have shifted := (summable_nat_add_iff 1).mpr geo
  have dom : Summable (fun n : ℕ => (C/r)*(((n+1:ℕ):ℝ)^d*r^(n+1))) := shifted.mul_left _
  apply Summable.of_norm_bounded _ dom
  intro n
  rw [diagWeight,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,pow_succ]
  push_cast
  calc _ ≤ r^n*(C*((n:ℝ)+1)^d) := by gcongr; exact h n n
       _ = _ := by field_simp; ring

theorem thermal_id {r : ℝ} (hr : 0<r) (hlt : r<1) : thermal r 1=1 := by
  have geo := hasSum_geometric_of_norm_lt_one (ξ := (r:ℂ)) (by simpa [Real.norm_of_nonneg hr.le] using hlt)
  simp only [thermal,diagWeight,entry,Module.End.one_apply,coeff_X_pow,if_true,mul_one,geo.tsum_eq]
  push_cast; exact mul_inv_cancel₀ (by exact_mod_cast sub_ne_zero.mpr hlt.ne')

theorem trace_plus {r : ℝ} {U V : Op} (u : Summable (diagWeight r U)) (v : Summable (diagWeight r V)) :
    thermal r (U+V) = thermal r U + thermal r V := by
  have f n : diagWeight r (U+V) n=diagWeight r U n+diagWeight r V n := by simp [diagWeight,entry_plus,mul_add]
  simp only [thermal,f,u.tsum_add v,mul_add]

theorem trace_scale (r : ℝ) (a : ℂ) (U : Op) : thermal r (a • U)=a*thermal r U := by
  have f n : diagWeight r (a • U) n=a*diagWeight r U n := by simp [diagWeight,entry_scale,mul_left_comm]
  simp only [thermal,f,tsum_mul_left,mul_left_comm]

/-- KMS cycling is an index shift of the absolutely summable number trace. -/
theorem cycle_lower {r : ℝ} (U : Op) (h : Summable (diagWeight r (U*lower))) :
    thermal r (U*lower)=(r:ℂ)*thermal r (lower*U) := by
  have z : diagWeight r (U*lower) 0=0 := by simp [diagWeight,right_lower]
  have f n : diagWeight r (U*lower) (n+1)=(r:ℂ)*diagWeight r (lower*U) n := by
    simp [diagWeight,right_lower,left_lower,pow_succ]; ring
  simp only [thermal,h.tsum_eq_zero_add,z,zero_add,f,tsum_mul_left,mul_left_comm]

theorem cycle_raise {r : ℝ} (U : Op) (h : Summable (diagWeight r (raise*U))) :
    thermal r (raise*U)=(r:ℂ)*thermal r (U*raise) := by
  have z : diagWeight r (raise*U) 0=0 := by simp [diagWeight,left_raise_zero]
  have f n : diagWeight r (raise*U) (n+1)=(r:ℂ)*diagWeight r (U*raise) n := by
    simp [diagWeight,right_raise,left_raise,pow_succ]; ring
  simp only [thermal,h.tsum_eq_zero_add,z,zero_add,f,tsum_mul_left,mul_left_comm]

end
end MemoryProofs.NumberCore

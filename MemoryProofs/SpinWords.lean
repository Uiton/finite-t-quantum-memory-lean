import MemoryProofs.TraceEstimates
namespace MemoryProofs.SpinWords
open Matrix MemoryProofs.Thermal MemoryProofs.Diagonal
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def heat (e : I → ℝ) (t : ℝ) := realDiag (fun i => Real.exp (-t*e i))
def rotate (e : I → ℝ) (t : ℝ) (A : Mat I) := heat e (-t)*A*heat e t

theorem rotate_entry (e : I → ℝ) (t : ℝ) (A : Mat I) (i j : I) :
    rotate e t A i j = (Real.exp (t*(e i-e j)):ℂ)*A i j := by
  simp only [rotate,heat,realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,neg_neg]
  rw [mul_right_comm,← Complex.ofReal_mul,← Real.exp_add]
  congr 3; ring

/-- In a joint check eigenbasis a term that commutes with the remote checks
has nonzero entries only between equal remote energies. They cancel exactly. -/
theorem remote_cancel (near far : I → ℝ) (t : ℝ) (A : Mat I)
    (comm : Commute (realDiag far) A) : rotate (near+far) t A = rotate near t A := by
  ext i j; rw [rotate_entry,rotate_entry]; by_cases h : A i j=0
  · simp [h]
  have hc := congrFun (congrFun comm.eq i) j
  simp only [realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal] at hc
  have eq : (far i:ℂ)=(far j:ℂ) := (mul_left_inj' h).mp (hc.trans (mul_comm ..))
  have fr : far i=far j := by exact_mod_cast eq
  simp only [Pi.add_apply,fr,add_sub_add_right_eq_sub]

theorem heat_norm (e : I → ℝ) (t q : ℝ) (low : ∀ i, 0≤e i) (high : ∀ i, e i≤q) :
    ‖heat e t‖≤Real.exp ((max (-t) 0)*q) := by
  apply diag_norm_le _ (Real.exp_pos _).le
  intro i; simp only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (low i)).trans
    (mul_le_mul_of_nonneg_left (high i) (le_max_right _ _))

/-- The exact local imaginary-time cost uses the incident spectral width q,
even when the number of remote checks grows with the system. -/
theorem local_norm (near far : I → ℝ) (t q : ℝ) (A : Mat I) (low : ∀ i, 0≤near i)
    (high : ∀ i, near i≤q) (comm : Commute (realDiag far) A) :
    ‖rotate (near+far) t A‖≤Real.exp (|t| * q)*‖A‖ := by
  rw [remote_cancel near far t A comm,rotate]
  apply (Matrix.l2_opNorm_mul ..).trans
  have hl := (Matrix.l2_opNorm_mul (heat near (-t)) A).trans (mul_le_mul_of_nonneg_right (heat_norm near (-t) q low high) (norm_nonneg _))
  apply (mul_le_mul hl (heat_norm near t q low high) (norm_nonneg _) (by positivity)).trans_eq
  rw [mul_right_comm,← Real.exp_add,← add_mul,neg_neg]
  congr 3
  rcases le_total 0 t with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]

def above (e : I → ℝ) (c : ℝ) (X : Mat I) := ∀ i j, e i<c → X i j=0
def band (e : I → ℝ) (q : ℝ) (A : Mat I) := ∀ i j, e i<e j-q → A i j=0

omit [DecidableEq I] in
theorem advance {e : I → ℝ} {q c : ℝ} {A X : Mat I} (ha : band e q A) (hx : above e c X) :
    above e (c-q) (A*X) := by
  intro i j hi; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
  by_cases h : e k<c
  · rw [hx k j h,mul_zero]
  · rw [ha i k (by linarith),zero_mul]

theorem heat_preserves {e : I → ℝ} {c : ℝ} {X : Mat I} (hx : above e c X) (t : ℝ) :
    above e c (heat e t*X) := by
  intro i j hi; simp [heat,realDiag,Matrix.diagonal_mul,hx i j hi]

theorem restricted_heat {e : I → ℝ} {c t : ℝ} {X : Mat I} (ht : 0≤t) (hx : above e c X) :
    ‖heat e t*X‖≤Real.exp (-t*c)*‖X‖ := by
  let v := fun i => if e i<c then (0:ℂ) else (Real.exp (-t*e i):ℂ)
  have eq : heat e t*X=Matrix.diagonal v*X := by
    ext i j
    by_cases h : e i<c
    · simp [heat,realDiag,Matrix.diagonal_mul,v,h,hx i j h]
    · simp [heat,realDiag,Matrix.diagonal_mul,v,h]
  have b i : ‖v i‖≤Real.exp (-t*c) := by
    by_cases h : e i<c
    · simp [v,h,(Real.exp_pos _).le]
    · simp only [v,if_neg h,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) ht]
  rw [eq]; exact (Matrix.l2_opNorm_mul ..).trans (mul_le_mul_of_nonneg_right (diag_norm_le _ (Real.exp_pos _).le b) (norm_nonneg _))

def history (e : I → ℝ) : List (ℝ × Mat I) → Mat I → Mat I
  | [],X => X
  | (u,A)::xs,X => history e xs (A*(heat e u*X))

/-- All short histories started above c pay the full interval heat penalty,
provided even their last step leaves the energy at or above the floor. -/
theorem short_history (e : I → ℝ) (q floor : ℝ) (hq : 0≤q) (steps : List (ℝ × Mat I)) :
    ∀ c (X : Mat I), above e c X → floor≤c-steps.length*q →
    (∀ v∈steps, 0≤v.1 ∧ band e q v.2) →
    ‖history e steps X‖ ≤ Real.exp (-(steps.map Prod.fst).sum*floor)*(steps.map (fun v => ‖v.2‖)).prod*‖X‖ := by
  induction steps with
  | nil => intro c X hx room allowed; simp [history]
  | cons v xs ih =>
    obtain ⟨u,A⟩ := v
    intro c X hx room allowed
    obtain ⟨hu,ha⟩ := allowed (u,A) (by simp)
    simp only [List.length_cons,Nat.cast_succ] at room
    have left : floor≤c-q-(xs.length:ℝ)*q := by linarith
    have fc : floor≤c := by nlinarith [mul_nonneg (Nat.cast_nonneg xs.length : 0≤(xs.length:ℝ)) hq]
    have upper := ih (c-q) _ (advance ha (heat_preserves hx u)) left (fun v h => allowed v (List.mem_cons_of_mem _ h))
    have prodpos (ls : List (ℝ × Mat I)) : 0≤(ls.map (fun v => ‖v.2‖)).prod := by
      induction ls with
      | nil => simp
      | cons a as ih => exact mul_nonneg (norm_nonneg _) ih
    have prod0 := prodpos xs
    have expOrd : Real.exp (-u*c)≤Real.exp (-u*floor) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left fc hu])
    have step := (Matrix.l2_opNorm_mul A (heat e u*X)).trans (mul_le_mul_of_nonneg_left
      ((restricted_heat hu hx).trans (mul_le_mul_of_nonneg_right expOrd (norm_nonneg _))) (norm_nonneg _))
    apply upper.trans ((mul_le_mul_of_nonneg_left step (mul_nonneg (Real.exp_pos _).le prod0)).trans_eq _)
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    rw [neg_add_rev,add_mul,Real.exp_add]; ring

end
end MemoryProofs.SpinWords

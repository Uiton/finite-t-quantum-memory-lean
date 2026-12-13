import MemoryProofs.ContourSpinCost
import Mathlib.Analysis.Complex.Hadamard

namespace MemoryProofs.ThermalHolder
open Matrix Finset Complex.HadamardThreeLines MemoryProofs.Thermal
open MemoryProofs.Diagonal MemoryProofs.SpinWords MemoryProofs.OrderedVolume
open scoped Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 1000000
variable {I : Type*} [Fintype I] [DecidableEq I]

def kernel (e : I → ℝ) (z : ℂ) : Mat I :=
  Matrix.diagonal fun i => Complex.exp (-z * e i)

omit [Fintype I] in
theorem kernel_real (e : I → ℝ) (t : ℝ) : kernel e t = heat e t := by
  simp [kernel,heat,realDiag,Complex.ofReal_exp]

theorem kernel_add (e : I → ℝ) (z w : ℂ) :
    kernel e (z+w) = kernel e z * kernel e w := by
  simp [kernel,Matrix.diagonal_mul_diagonal,neg_add,mul_comm,add_mul,mul_add,Complex.exp_add]

theorem kernel_phase (e : I → ℝ) (z : ℂ) (h : z.re = 0) : ‖kernel e z‖ ≤ 1 := by
  apply diag_norm_le _ zero_le_one
  intro i
  simp [Complex.norm_exp,h]

private theorem kernel_bound (e : I → ℝ) (S : ℝ) (z : ℂ)
    (lo : 0 ≤ z.re) (hi : z.re ≤ S) :
    ‖kernel e z‖ ≤ Real.exp (S * ∑ i, |e i|) := by
  apply diag_norm_le _ (Real.exp_pos _).le
  intro i
  simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Real.exp_le_exp]
  rw [neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_le_abs _) lo |>.trans
    ((mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => |e i|)
        (fun _ _ => abs_nonneg _) (mem_univ i)) (lo.trans hi)))

/-- Transfer between two adjacent gaps. Imaginary displacements act on
the intervening operator on opposite sides and preserve its norm budget. -/
theorem split_gap (e : I → ℝ) (X W : Mat I) {t s R : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 ≤ R)
    (left : ∀ B : Mat I, ‖B‖ ≤ ‖X‖ → ‖(B * heat e (t+s) * W).trace‖ ≤ R)
    (right : ∀ B : Mat I, ‖B‖ ≤ ‖X‖ → ‖(heat e (t+s) * B * W).trace‖ ≤ R) :
    ‖(heat e t * X * heat e s * W).trace‖ ≤ R := by
  let S := t+s
  have hS : 0 ≤ S := add_nonneg ht hs
  rcases hS.eq_or_lt with h|h
  · have tz : t=0 := by dsimp [S] at h; linarith
    subst t
    simpa [heat,realDiag,Matrix.diagonal_one] using left X le_rfl
  let f := fun z : ℂ =>
    (kernel e (z*S) * X * kernel e ((S:ℂ)-z*S) * W).trace
  have hd : Differentiable ℂ f := by
    unfold f
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,kernel,Matrix.diagonal_apply]
    apply Differentiable.sum
    intro i _
    apply Differentiable.sum
    intro j _
    apply Differentiable.mul _ (differentiable_const _)
    apply Differentiable.sum
    intro k _
    apply Differentiable.mul
    · apply Differentiable.sum
      intro l _
      split <;> fun_prop
    · split <;> fun_prop
  let C := Real.exp (S * ∑ i, |e i|)
  have bd : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨Fintype.card I * (C * ‖X‖ * C * ‖W‖), ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change 0 ≤ z.re ∧ z.re ≤ 1 at hz
    have g : 0 ≤ (z*S).re ∧ (z*S).re ≤ S := by
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact ⟨mul_nonneg hz.1 hS,mul_le_of_le_one_left hS hz.2⟩
    have a := kernel_bound e S _ g.1 g.2
    have b := kernel_bound e S ((S:ℂ)-z*S) (by simpa using g.2)
      (by simpa using g.1)
    apply (trace_bound _).trans
    gcongr
    apply (Matrix.l2_opNorm_mul ..).trans
    gcongr
    apply (Matrix.l2_opNorm_mul ..).trans
    exact mul_le_mul ((Matrix.l2_opNorm_mul ..).trans (mul_le_mul_of_nonneg_right a
      (norm_nonneg _))) b (norm_nonneg _) (by unfold C; positivity)
  have phase (z : ℂ) (hz : z.re = 0) :
      ‖kernel e z * X * kernel e (-z)‖ ≤ ‖X‖ := by
    apply (Matrix.l2_opNorm_mul ..).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (kernel_phase e _ (by simp [hz]))).trans
    exact (Matrix.l2_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) (kernel_phase e z hz))
  have h0 (z : ℂ) (hz : z.re = 0) : ‖f z‖ ≤ R := by
    unfold f
    rw [sub_eq_neg_add,kernel_add,kernel_real,← Matrix.mul_assoc]
    exact left _ (phase _ (by simp [hz]))
  have h1 (z : ℂ) (hz : z.re = 1) : ‖f z‖ ≤ R := by
    let w := z*S-(S:ℂ)
    have eq := right _ (phase w (by simp [w,hz]))
    have p : kernel e (z*S) = heat e S * kernel e w := by
      rw [← kernel_real, ← kernel_add]; simp [w]
    unfold f
    rw [p,show (S:ℂ)-z*S = -w by simp [w]]
    simpa only [Matrix.mul_assoc,S] using eq
  let y : ℂ := ((t/S:ℝ):ℂ)
  have hy : 0 ≤ y.re ∧ y.re ≤ 1 := by
    simp only [y,Complex.ofReal_re]
    exact ⟨div_nonneg ht h.le,(div_le_one h).mpr (by unfold S; linarith)⟩
  have bound := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := y)
    (a := R) (b := R) hy hd.diffContOnCl bd h0 h1
  rw [← Real.rpow_add_of_nonneg hr (sub_nonneg.mpr hy.2) hy.1, sub_add_cancel,
    Real.rpow_one] at bound
  have eq : y * S = (t:ℂ) := by unfold y; rw [← Complex.ofReal_mul,div_mul_cancel₀ _ h.ne']
  unfold f at bound
  rw [eq,show (S:ℂ)-t = s by simp [S],kernel_real,kernel_real] at bound
  exact bound

def word (e : I → ℝ) (w : List (ℝ × Mat I)) :=
  (w.map fun v => heat e v.1 * v.2).prod

def cost (w : List (ℝ × Mat I)) := (w.map fun v => ‖v.2‖).prod

def partition (e : I → ℝ) (β : ℝ) := ∑ i, Real.exp (-β*e i)

omit [DecidableEq I] in
theorem partition_pos [Nonempty I] (e : I → ℝ) (β : ℝ) : 0 < partition e β :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem trace_one_gap (e : I → ℝ) (t : ℝ) (X : Mat I) :
    ‖(heat e t * X).trace‖ ≤ partition e t * ‖X‖ := by
  apply (norm_sum_le _ _).trans
  rw [partition, Finset.sum_mul]
  apply sum_le_sum
  intro i _
  simp only [Matrix.diag_apply, heat,realDiag,Matrix.diagonal_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (entry_le_norm _ _ _) (Real.exp_pos _).le

private theorem nonneg_cost (w : List (ℝ × Mat I)) : 0 ≤ cost w := by
  induction w with
  | nil => simp [cost]
  | cons a w ih => exact mul_nonneg (norm_nonneg _) ih

/-- Noncommutative thermal Hölder inequality in the free energy basis.
There is no restriction on the signs of the energies, on degeneracy,
or on the order, commutation or normality of the inserted matrices. -/
theorem thermal_holder (e : I → ℝ) (t : ℝ) (X Y : Mat I)
    (w : List (ℝ × Mat I)) (ht : 0 ≤ t) (hw : ∀ v ∈ w, 0 ≤ v.1) :
    ‖(heat e t * X * word e w * Y).trace‖ ≤
      partition e (t+(w.map Prod.fst).sum) * ‖X‖ * cost w * ‖Y‖ := by
  induction w generalizing t X Y with
  | nil =>
    simp only [word,cost,List.map_nil,List.prod_nil,List.sum_nil,add_zero,mul_one,Matrix.mul_assoc]
    exact (trace_one_gap e t _).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul ..)
        (sum_nonneg (fun _ _ => (Real.exp_pos _).le)))
  | cons a w ih =>
    obtain ⟨s,B⟩ := a
    have hs := hw (s,B) (by simp)
    have tail : ∀ v ∈ w, 0 ≤ v.1 := fun v hv => hw _ (List.mem_cons_of_mem _ hv)
    let Z := partition e (t+s+(w.map Prod.fst).sum)
    have hz : 0 ≤ Z := sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    have hc := nonneg_cost w
    rw [show word e ((s,B)::w) = heat e s * B * word e w by simp [word],
      show cost ((s,B)::w) = ‖B‖ * cost w by simp [cost]]
    simp only [List.map_cons,List.sum_cons,← add_assoc]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ B,Matrix.mul_assoc _ (B * word e w)]
    apply split_gap e X _ ht hs (by change 0 ≤ Z * _ * _ * _; positivity)
    · intro U hu
      rw [Matrix.mul_assoc U, Matrix.trace_mul_comm U]
      have b := ih (t+s) B (Y*U) (add_nonneg ht hs) tail
      simp only [Matrix.mul_assoc] at b ⊢
      apply b.trans
      calc
        _ ≤ Z * ‖B‖ * cost w * (‖Y‖*‖X‖) := mul_le_mul_of_nonneg_left
          ((Matrix.l2_opNorm_mul ..).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) (by
            change 0 ≤ Z * _ * _; positivity)
        _ = _ := by unfold Z; ring
    · intro U hu
      have b := ih (t+s) (U*B) Y (add_nonneg ht hs) tail
      simp only [Matrix.mul_assoc] at b ⊢
      apply b.trans
      calc
        _ ≤ Z * (‖X‖ * ‖B‖) * cost w * ‖Y‖ := by
          change Z * _ * _ * _ ≤ _
          gcongr
          exact (Matrix.l2_opNorm_mul ..).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
        _ = _ := by unfold Z; ring

/-- The endpoint observable can be a power of a pinned field at any
real time. Its norm is charged once, independently of the number of gaps. -/
theorem normalized_pinned [Nonempty I] (e : I → ℝ) (t : ℝ)
    (w : List (ℝ × Mat I)) (ht : 0 ≤ t) (hw : ∀ v ∈ w, 0 ≤ v.1)
    (B : Mat I) (n : ℕ) {M : ℝ} (hB : ‖B‖ ≤ M) (cap : ∀ v ∈ w, ‖v.2‖ ≤ M) :
    ‖(heat e t * word e w * B^n).trace‖ / partition e (t+(w.map Prod.fst).sum) ≤
      M^w.length * M^n := by
  have hm := (norm_nonneg B).trans hB
  have hc : cost w ≤ M^w.length := by
    clear hw
    induction w with
    | nil => simp [cost]
    | cons a w ih =>
      rw [List.length_cons,pow_succ']
      exact mul_le_mul (cap _ (by simp)) (ih fun v hv => cap _ (List.mem_cons_of_mem _ hv))
        (nonneg_cost w) hm
  have hp : ‖B^n‖ ≤ M^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; exact norm_unitary_le (by simp)
    | succ n ih =>
      rw [pow_succ,pow_succ]
      exact (Matrix.l2_opNorm_mul ..).trans (mul_le_mul ih hB (norm_nonneg _) (by positivity))
  have b := thermal_holder e t 1 (B^n) w ht hw
  rw [mul_one] at b
  have hz := partition_pos e (t+(w.map Prod.fst).sum)
  rw [div_le_iff₀ hz,mul_comm _ (partition ..), ← mul_assoc]
  apply b.trans
  have unit : ‖(1:Mat I)‖ ≤ 1 := norm_unitary_le (by simp)
  have hc0 := nonneg_cost w
  exact mul_le_mul (mul_le_mul (mul_le_of_le_one_right hz.le unit) hc hc0 hz.le)
    hp (norm_nonneg _) (by positivity)

end
end MemoryProofs.ThermalHolder

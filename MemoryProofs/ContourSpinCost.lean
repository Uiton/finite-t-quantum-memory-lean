import MemoryProofs.SpinWords
import MemoryProofs.OrderedVolume

namespace MemoryProofs.ContourSpinCost
open Matrix MemoryProofs.Thermal MemoryProofs.Diagonal MemoryProofs.SpinWords
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The check energy splits into a bounded incident part and a remote part
commuting with this particular insertion. The split may vary at every letter. -/
def Local (e : I → ℝ) (q : ℝ) (A : Mat I) : Prop :=
  ∃ near far : I → ℝ, e = near + far ∧ (∀ i, 0 ≤ near i) ∧
    (∀ i, near i ≤ q) ∧ Commute (realDiag far) A

theorem local_of_checks {J : Type*} [Fintype J] [DecidableEq J]
    (e : J → I → ℝ) (A : Mat I) (inside : Finset J)
    (zero_le : ∀ j i, 0 ≤ e j i) (le_one : ∀ j i, e j i ≤ 1)
    (remote : ∀ j, j ∉ inside → Commute (realDiag (e j)) A) {q : ℝ}
    (width : (inside.card : ℝ) ≤ q) :
    Local (∑ j, e j) q A := by
  classical
  let outside := Finset.univ \ inside
  refine ⟨∑ j ∈ inside, e j, ∑ j ∈ outside, e j, ?_, ?_, ?_, ?_⟩
  · rw [add_comm]; exact (Finset.sum_sdiff (Finset.subset_univ inside)).symm
  · intro i; simp only [Finset.sum_apply]; exact Finset.sum_nonneg fun j _ => zero_le j i
  · intro i; simp only [Finset.sum_apply]
    exact (Finset.sum_le_sum fun j (_ : j ∈ inside) => le_one j i).trans (by simpa using width)
  · have diag_sum : realDiag (∑ j ∈ outside, e j) = ∑ j ∈ outside, realDiag (e j) := by
      ext i k
      by_cases h : i = k
      · subst k; simp [realDiag, Finset.sum_apply,Matrix.sum_apply]
      · simp [realDiag, Matrix.diagonal_apply, h, Finset.sum_apply,Matrix.sum_apply]
    rw [diag_sum]
    exact Commute.sum_left _ _ _ fun j hj => remote j (Finset.mem_sdiff.mp hj).2

theorem local_band {e : I → ℝ} {q : ℝ} {A : Mat I} (h : Local e q A) : band e q A := by
  obtain ⟨near,far,rfl,low,high,co⟩ := h
  intro i j too_low
  by_contra nonzero
  have eq := congrFun (congrFun co.eq i) j
  simp only [realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at eq
  have same : (far i : ℂ) = (far j : ℂ) := (mul_left_inj' nonzero).mp (eq.trans (mul_comm ..))
  have hf : far i = far j := by exact_mod_cast same
  simp only [Pi.add_apply] at too_low
  linarith [low i, high j]

/-- A product starting at the actual diagonal high-energy projector pays the
strip penalty through all short histories, including the final free gap. -/
theorem pinned_short_trace (e : I → ℝ) (b q floor last : ℝ) (hq : 0 ≤ q)
    (steps : List (ℝ × Mat I)) (hLast : 0 ≤ last)
    (allowed : ∀ v ∈ steps, 0 ≤ v.1 ∧ Local e q v.2)
    (room : floor ≤ b - steps.length * q) (rest : Mat I) :
    let Q := Matrix.diagonal fun i => if b ≤ e i then (1:ℂ) else 0
    ‖(rest * (heat e last * history e steps Q)).trace‖ ≤
      Fintype.card I * ‖rest‖ * Real.exp (-((steps.map Prod.fst).sum + last) * floor) *
        (steps.map (fun v => ‖v.2‖)).prod := by
  classical
  dsimp only
  let Q := Matrix.diagonal fun i => if b ≤ e i then (1:ℂ) else 0
  have start : above e b Q := by
    intro i j hi; simp [Q, Matrix.diagonal_apply, if_neg (not_le.mpr hi)]
  have qnorm : ‖Q‖ ≤ 1 := by
    apply diag_norm_le _ zero_le_one
    intro i; split <;> simp
  have endBound : ‖heat e last * history e steps Q‖ ≤
      Real.exp (-((steps.map Prod.fst).sum + last)*floor) * (steps.map (fun v => ‖v.2‖)).prod := by
    -- The last free gap needs no additional loss of band width.
    have keep (xs : List (ℝ × Mat I)) (c : ℝ) (X : Mat I) (hx : above e c X)
        (hc : floor ≤ c - xs.length*q) (ok : ∀ v ∈ xs, 0 ≤ v.1 ∧ Local e q v.2) :
        above e floor (history e xs X) := by
      induction xs generalizing c X with
      | nil => intro i j hi; apply hx i j; simp only [List.length_nil,Nat.cast_zero,zero_mul,sub_zero] at hc; linarith
      | cons v xs ih =>
        obtain ⟨t,A⟩ := v
        have ha := (ok (t,A) (by simp)).2
        apply ih (c-q) _ (advance (local_band ha) (heat_preserves hx t))
        · simp only [List.length_cons,Nat.cast_succ] at hc; linarith
        · intro v hv; exact ok v (List.mem_cons_of_mem _ hv)
    have hs := short_history e q floor hq steps b Q start room
      (fun v hv => ⟨(allowed v hv).1,local_band (allowed v hv).2⟩)
    have posProd (xs : List (ℝ × Mat I)) : 0 ≤ (xs.map (fun v => ‖v.2‖)).prod := by
      induction xs with
      | nil => simp
      | cons a as ih => exact mul_nonneg (norm_nonneg _) ih
    have pre := posProd steps
    have hh := restricted_heat hLast (keep steps b Q start room allowed)
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left (hs.trans (mul_le_of_le_one_right
      (mul_nonneg (Real.exp_pos _).le pre) qnorm)) (Real.exp_pos _).le).trans_eq
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have bound := (MemoryProofs.OrderedVolume.trace_bound _).trans
    (mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul ..).trans
      (mul_le_mul_of_nonneg_left endBound (norm_nonneg rest))) (Nat.cast_nonneg _))
  simpa only [mul_assoc] using bound

def word (e : I → ℝ) (offset : ℝ) (xs : List (ℝ × Mat I)) : Mat I :=
  (xs.map (fun v => rotate e (v.1-offset) v.2)).prod

def budget (width time : ℝ) (xs : List (ℝ × Mat I)) : ℝ :=
  (xs.map (fun v => Real.exp (time*width) * ‖v.2‖)).prod

theorem shift_word (e : I → ℝ) (u : ℝ) (xs : List (ℝ × Mat I)) :
    heat e u * word e 0 xs = word e u xs * heat e u := by
  have shift (t : ℝ) (A : Mat I) : heat e u * rotate e t A = rotate e (t-u) A * heat e u := by
    ext i j
    simp only [heat,realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,rotate_entry]
    rw [mul_right_comm _ (A i j),← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,
      ← Real.exp_add,← Real.exp_add]
    congr 3; ring
  induction xs with
  | nil => simp [word]
  | cons v xs ih =>
    change heat e u * (rotate e (v.1-0) v.2 * word e 0 xs) =
      rotate e (v.1-u) v.2 * word e u xs * heat e u
    rw [sub_zero,← Matrix.mul_assoc,shift,Matrix.mul_assoc,ih,Matrix.mul_assoc]

private theorem word_bound (e : I → ℝ) (q T offset : ℝ) (hq : 0 ≤ q) (xs : List (ℝ × Mat I))
    (valid : ∀ v ∈ xs, |v.1-offset| ≤ T ∧ Local e q v.2) :
    ‖word e offset xs‖ ≤ budget q T xs := by
  induction xs with
  | nil => exact Diagonal.norm_unitary_le (G := (1:Mat I)) (by simp)
  | cons v xs ih =>
    obtain ⟨clock,near,far,he,lo,hi,comm⟩ := valid v (by simp)
    have cost := local_norm near far (v.1-offset) q v.2 lo hi comm
    rw [← he] at cost
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
      (cost.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right clock hq)) (norm_nonneg _)))
      (ih (fun w hw => valid w (List.mem_cons_of_mem _ hw))) (norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))

/-- Bound the spin trace in the four-branch work expansion by a single
weighted endpoint norm and local costs. The lists retain the contour order. -/
theorem four_branch_trace (e : I → ℝ) (u r q T : ℝ) (hq : 0 ≤ q) (G : Mat I)
    (unitary : Gᴴ*G=1) (first middle final : List (ℝ × Mat I))
    (f : ∀ v ∈ first, |v.1-u| ≤ T ∧ Local e q v.2)
    (m : ∀ v ∈ middle, |v.1-0| ≤ T ∧ Local e q v.2)
    (l : ∀ v ∈ final, |v.1-0| ≤ T ∧ Local e q v.2) :
    ‖(heat e u * word e 0 first * Gᴴ * heat e (-r) * word e 0 middle * G * word e 0 final).trace‖ ≤
      Fintype.card I * ‖heat e u * Gᴴ * heat e (-r)‖ * budget q T first *
        budget q T middle * budget q T final := by
  rw [shift_word]
  let E := heat e u * Gᴴ * heat e (-r)
  have reorder : word e u first * heat e u * Gᴴ * heat e (-r) * word e 0 middle * G * word e 0 final =
      word e u first * E * word e 0 middle * G * word e 0 final := by simp only [E,Matrix.mul_assoc]
  rw [reorder]
  have hs := OrderedVolume.spin_trace
    [word e u first, E, word e 0 middle, G, word e 0 final]
  simp only [List.prod_cons,List.map_cons,List.prod_nil,List.map_nil,Matrix.mul_one,mul_one,
    ← Matrix.mul_assoc] at hs
  apply hs.trans
  have b1 := word_bound e q T u hq first f
  have b2 := word_bound e q T 0 hq middle m
  have b3 := word_bound e q T 0 hq final l
  have nonneg₁ := (norm_nonneg _).trans b1
  have nonneg₂ := (norm_nonneg _).trans b2
  have bg := Diagonal.norm_unitary_le unitary
  calc
    _ ≤ (Fintype.card I : ℝ) *
          (budget q T first * (‖E‖ * (budget q T middle * (1 * budget q T final)))) := by
        gcongr
    _ = _ := by dsimp [E]; ring

end
end MemoryProofs.ContourSpinCost


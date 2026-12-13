import MemoryProofs.ResonantPackets
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace MemoryProofs.PacketConcentration
open Finset Real
open scoped BigOperators
noncomputable section

/-- The logarithmic moment of a binary outcome has second derivative at most
one quarter, uniformly in its success probability, including p=0 and p=1. -/
theorem binary_moment {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) :
    1-p+p*exp t ≤ exp (p*t+t^2/8) := by
  let Z := fun s : ℝ => 1-p+p*exp s
  let q := fun s : ℝ => p*exp s/Z s
  have pos (s : ℝ) : 0 < Z s := by
    dsimp [Z]; rcases hp.eq_or_lt with h|h
    · rw [← h]; simp
    · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h (exp_pos _))
  have dz (s : ℝ) : HasDerivAt Z (p*exp s) s := by
    simpa [Z] using ((hasDerivAt_const s (1-p)).add ((hasDerivAt_exp s).const_mul p))
  have dq (s : ℝ) : HasDerivAt q (q s*(1-q s)) s := by
    convert (((hasDerivAt_exp s).const_mul p).div (dz s) (pos s).ne') using 1
    dsimp [q]; field_simp [(pos s).ne']; ring
  have da (s : ℝ) : HasDerivAt (fun y => p+y/4-q y) (1/4-q s*(1-q s)) s := by
    simpa using (((hasDerivAt_const s p).add ((hasDerivAt_id s).div_const 4)).sub (dq s))
  have slope := monotone_of_hasDerivAt_nonneg da
    (fun s => by dsimp; nlinarith [sq_nonneg (q s - 1/2)])
  have first (s : ℝ) (hs : 0 ≤ s) : 0 ≤ p+s/4-q s := by
    have atZero : p+0/4-q 0=0 := by simp [q,Z]
    simpa only [atZero] using slope hs
  let gap := fun s : ℝ => p*s+s^2/8-log (Z s)
  have dg (s : ℝ) : HasDerivAt gap (p+s/4-q s) s := by
    convert ((((hasDerivAt_id s).const_mul p).add ((hasDerivAt_pow 2 s).div_const 8)).sub
      ((dz s).log (pos s).ne')) using 1
    dsimp [q]; ring
  have inc : MonotoneOn gap (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici _) (fun s _ => (dg s).continuousAt.continuousWithinAt)
    (fun s _ => (dg s).hasDerivWithinAt)
    (fun s hs => first s (interior_subset hs))
  have g0 : gap 0=0 := by simp [gap,Z]
  have g := inc (Set.left_mem_Ici) ht ht
  rw [g0] at g
  exact (Real.log_le_iff_le_exp (pos t)).mp (by dsimp [gap] at g; linarith)

variable {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]

def avg (p : Ω → ℝ) (f : Ω → ℝ) := ∑ o, p o*f o

/-- A normalized exponential Jensen inequality couples arbitrary color
classes. Dependence across different colors is unrestricted. -/
theorem across_colors (p : Ω → ℝ) (hp : ∀ o, 0 ≤ p o) (Y : C → Ω → ℝ) (b : C → ℝ)
    (each : ∀ c, avg p (fun o => exp ((Fintype.card C:ℝ)*Y c o)) ≤ exp ((Fintype.card C:ℝ)*b c)) :
    avg p (fun o => exp (∑ c, Y c o)) ≤ exp (∑ c, b c) := by
  let N := (Fintype.card C:ℝ)
  have npos : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := C))
  have count : (∑ _ : C, N⁻¹) = 1 := by simp [N,npos.ne',Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  let Z := fun c o => N*(Y c o-b c)
  have point (o : Ω) : exp (∑ c, (Y c o-b c)) ≤ ∑ c, N⁻¹*exp (Z c o) := by
    have h := convexOn_exp.map_sum_le (t := univ) (w := fun _ : C => N⁻¹)
      (fun _ _ => inv_nonneg.mpr npos.le) count (fun c _ => Set.mem_univ (Z c o))
    simpa only [Z,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ npos.ne',one_mul] using h
  have normalized (c : C) : avg p (fun o => exp (Z c o)) ≤ 1 := by
    have eq : avg p (fun o => exp (Z c o)) =
        avg p (fun o => exp (N*Y c o)) * exp (-(N*b c)) := by
      unfold avg; rw [sum_mul]; simp only [Z,mul_sub,Real.exp_sub,Real.exp_neg]
      apply sum_congr rfl; intro o _; ring
    change avg p (fun o => exp (Z c o)) ≤ 1
    rw [eq]
    apply (mul_le_mul_of_nonneg_right (each c) (exp_pos _).le).trans_eq
    rw [← exp_add,add_neg_cancel,exp_zero]
  have shifted : avg p (fun o => exp (∑ c, (Y c o-b c))) ≤ 1 := calc
    _ ≤ ∑ o, p o * ∑ c, N⁻¹*exp (Z c o) := sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (point o) (hp o))
    _ = ∑ c, N⁻¹ * avg p (fun o => exp (Z c o)) := by
      simp only [avg,mul_sum]; rw [sum_comm]; congr 1; ext c; apply sum_congr rfl; intro o _; ring
    _ ≤ ∑ _ : C, N⁻¹ := sum_le_sum (fun c _ => by simpa using mul_le_mul_of_nonneg_left (normalized c) (inv_nonneg.mpr npos.le))
    _ = 1 := count
  have eq : avg p (fun o => exp (∑ c, (Y c o-b c))) =
      avg p (fun o => exp (∑ c, Y c o)) / exp (∑ c, b c) := by
    unfold avg; rw [sum_div]; simp only [sum_sub_distrib,exp_sub,mul_div_assoc]
  exact (div_le_one (exp_pos _)).mp (eq ▸ shifted)

variable {J : C → Type*} [∀ c, Fintype (J c)]

/-- Independent check measurements within one color, as finite tests of their
Boolean outcomes in a fixed syndrome. No condition is imposed across colors. -/
def WithinColor (p : Ω → ℝ) (hit : (c : C) → J c → Ω → Bool) : Prop :=
  ∀ c (f : J c → Bool → ℝ), avg p (fun o => ∏ j, f j (hit c j o)) =
    ∏ j, avg p (fun o => f j (hit c j o))

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem colored_moment (p : Ω → ℝ) (hp : ∀ o, 0 ≤ p o) (total : ∑ o, p o = 1)
    (hit : (c : C) → J c → Ω → Bool) (indep : WithinColor p hit)
    (a : (c : C) → J c → ℝ) (ha : ∀ c j, 0 ≤ a c j) {θ : ℝ} (ht : 0 ≤ θ) :
    let energy := fun c o => ∑ j, a c j * bit (hit c j o)
    let mean := ∑ c, ∑ j, a c j * avg p (fun o => bit (hit c j o))
    avg p (fun o => exp (θ*∑ c, energy c o)) ≤
      exp (θ*mean+(Fintype.card C:ℝ)*θ^2/8 * ∑ c, ∑ j, (a c j)^2) := by
  let N := (Fintype.card C:ℝ)
  let prob := fun c (j : J c) => avg p (fun o => bit (hit c j o))
  let z := fun c (j : J c) => N*θ*a c j
  let Y := fun c o => θ * ∑ j, a c j * bit (hit c j o)
  let b := fun c => ∑ j, (θ*a c j*prob c j+N*θ^2/8*(a c j)^2)
  have oneCheck (c : C) (j : J c) :
      avg p (fun o => exp (z c j*bit (hit c j o))) ≤ exp (prob c j*z c j+(z c j)^2/8) := by
    have nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
    have atMost (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]
    have low : 0 ≤ prob c j := sum_nonneg (fun o _ => mul_nonneg (hp o) (nonneg _))
    have high : prob c j ≤ 1 := by
      rw [← total]; exact sum_le_sum (fun o _ => mul_le_of_le_one_right (hp o) (atMost _))
    have lin (o : Ω) : p o * exp (z c j*bit (hit c j o)) =
        p o - p o*bit (hit c j o) + p o*bit (hit c j o)*exp (z c j) := by
      cases h : hit c j o <;> simp [h,bit]
    have eq : avg p (fun o => exp (z c j*bit (hit c j o))) =
        1-prob c j+prob c j*exp (z c j) := by
      simp only [avg,prob,lin,sum_add_distrib,sum_sub_distrib,← sum_mul,total]
    exact eq.trans_le (binary_moment low high (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) (ha c j)))
  have each (c : C) : avg p (fun o => exp (N*Y c o)) ≤ exp (N*b c) := by
    have form (o : Ω) : exp (N*Y c o) = ∏ j, exp (z c j * bit (hit c j o)) := by
      unfold Y z; rw [← Real.exp_sum,← mul_assoc,mul_sum]; congr 1; apply sum_congr rfl; intro j _; ring
    simp_rw [form]; rw [indep c (fun j t => exp (z c j*bit t))]
    apply (prod_le_prod (fun j _ => sum_nonneg (fun o _ => mul_nonneg (hp o) (exp_pos _).le)) (fun j _ => oneCheck c j)).trans_eq
    rw [← Real.exp_sum]; congr 1; unfold b z; rw [mul_sum]; apply sum_congr rfl; intro j _; ring
  have result := across_colors p hp Y b each
  dsimp only
  convert result using 1
  · simp only [Y,mul_sum]
  · congr 1; simp only [b,prob,mul_sum,sum_add_distrib]; congr 1
    apply sum_congr rfl; intro c _; apply sum_congr rfl; intro j _; ring

/-- From checks to the return probability. Only the energy-mean, width and
physical transfer estimates need to be supplied at this stage. -/
theorem physical_return {I : Type*} [Fintype I]
    (p : Ω → ℝ) (hp : ∀ o, 0 ≤ p o) (total : ∑ o, p o = 1)
    (hit : (c : C) → J c → Ω → Bool) (indep : WithinColor p hit)
    (a : (c : C) → J c → ℝ) (ha : ∀ c j, 0 ≤ a c j)
    (out e : I → ℝ) (hout : ∀ i, 0 ≤ out i) (M : ℕ) (θ μ d v x : ℝ)
    (ht : 0 < θ) (margin : μ+d+θ*v < x)
    (mean : (∑ c, ∑ j, a c j * avg p (fun o => bit (hit c j o))) ≤ μ*M)
    (width : (Fintype.card C:ℝ)*(∑ c, ∑ j, (a c j)^2)/8 ≤ v*M)
    (transfer_bound : (∑ i, out i * exp (θ*e i)) ≤ exp (θ*d*M) *
      avg p (fun o => exp (θ*∑ c, ∑ j, a c j * bit (hit c j o)))) :
    0 < θ*(x-μ-d-θ*v) ∧
      (∑ i, if x*M < e i then out i else 0) ≤ exp (-(θ*(x-μ-d-θ*v))*M) := by
  apply ResonantPackets.return_tail out e hout M θ μ d v x _ ht margin _ transfer_bound
  apply (colored_moment p hp total hit indep a ha ht.le).trans
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left mean ht.le, mul_le_mul_of_nonneg_left width (sq_nonneg θ)]

end
end MemoryProofs.PacketConcentration

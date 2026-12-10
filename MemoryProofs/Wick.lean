import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

namespace MemoryProofs.Wick
open Finset Filter
open scoped Topology BigOperators
noncomputable section

/-- All ordered Wick pairings. Pair slot zero with one of the remaining slots,
delete those two slots, and keep the original order of every other slot. -/
def word {A R : Type*} [Semiring R] (C : A → A → R) : (n : ℕ) → (Fin n → A) → R
  | 0, _ => 1
  | 1, _ => 0
  | n+2, w => ∑ j : Fin (n+1), C (w 0) (w j.succ) * word C n (fun i => w (j.succAbove i).succ)

theorem majorize {A : Type*} (C : A → A → ℂ) (B : A → A → ℝ)
    (hb : ∀ i j, ‖C i j‖ ≤ B i j) : ∀ n w, ‖word C n w‖ ≤ word B n w
  | 0, _ => by simp [word]
  | 1, _ => by simp [word]
  | n+2, w => by
    rw [word,word]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro j _
    rw [norm_mul]
    exact mul_le_mul (hb ..) (majorize C B hb n _) (norm_nonneg _) ((norm_nonneg _).trans (hb ..))

theorem naturality {A B R : Type*} [Semiring R] (C : B → B → R) (f : A → B) :
    ∀ n (w : Fin n → A), word (fun a b => C (f a) (f b)) n w = word C n (f ∘ w)
  | 0, _ => rfl
  | 1, _ => rfl
  | n+2, w => by
    simp only [word, Function.comp_apply]
    exact sum_congr rfl (fun _ _ => congrArg _ (naturality C f n _))

theorem word_tendsto {A : Type*} (C : ℕ → A → A → ℂ) (D : A → A → ℂ)
    (h : ∀ a b, Tendsto (fun k => C k a b) atTop (𝓝 (D a b))) :
    ∀ n w, Tendsto (fun k => word (C k) n w) atTop (𝓝 (word D n w))
  | 0, _ => tendsto_const_nhds
  | 1, _ => tendsto_const_nhds
  | n+2, w => by
    simp only [word]
    exact tendsto_finset_sum _ (fun _ _ => (h ..).mul (word_tendsto C D h n _))

/-- Ordered times require the strip and convergence only for pairs that can
actually be contracted, with the earlier slot on the left. -/
theorem ordered_tendsto {A : Type*} (C : ℕ → A → A → ℂ) (D : A → A → ℂ) :
    ∀ n (w : Fin n → A), (∀ i j, i<j →
      Tendsto (fun k => C k (w i) (w j)) atTop (𝓝 (D (w i) (w j)))) →
      Tendsto (fun k => word (C k) n w) atTop (𝓝 (word D n w))
  | 0,_,_ => tendsto_const_nhds
  | 1,_,_ => tendsto_const_nhds
  | n+2,w,h => by
    simp only [word]
    apply tendsto_finset_sum; intro j _
    exact (h 0 j.succ (Fin.succ_pos _)).mul (ordered_tendsto C D n _ (fun i l ord =>
      h _ _ (Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove j ord))))

def equalLabel {J : Type*} [DecidableEq J] (v : ℝ) (i j : J) := if i=j then v else 0

/-- Centered scalar Gaussian moments (Wick recurrence). -/
def moment (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1:ℝ)*v*moment v n

theorem pick {J R : Type*} [AddCommMonoid R] [Fintype J] {n : ℕ} (j : Fin (n+1))
    (f : J → (Fin n → J) → R) :
    (∑ w : Fin (n+1) → J, f (w j) (j.removeNth w)) = ∑ a, ∑ w, f a w := by
  let e := (Fin.insertNthEquiv (fun _ : Fin (n+1) => J) j).symm
  simpa only [Fintype.sum_prod_type] using e.sum_comp (fun p => f p.1 p.2)

theorem pick_two {J R : Type*} [AddCommMonoid R] [Fintype J] {n : ℕ} (j : Fin (n+1))
    (f : J → J → (Fin n → J) → R) :
    (∑ w : Fin (n+2) → J, f (w 0) (w j.succ) (fun i => w (j.succAbove i).succ)) =
      ∑ a, ∑ b, ∑ w, f a b w := by
  let g := fun a (w : Fin (n+1) → J) => f a (w j) (j.removeNth w)
  calc _ = ∑ a, ∑ w, g a w := by simpa [g,Fin.removeNth] using pick (0 : Fin (n+2)) g
       _ = _ := sum_congr rfl (fun a _ => pick j (f a))

/-- The label sum is extensive. Each surviving pair contributes one free
choice of reservoir, independent of all other pairs. -/
theorem label_sum (J : Type*) [Fintype J] [DecidableEq J] (v : ℝ) :
    ∀ n, (∑ w : Fin n → J, word (equalLabel v) n w) = moment (Fintype.card J*v) n
  | 0 => by simp [word,moment]
  | 1 => by simp [word,moment]
  | n+2 => by
    simp only [word,moment]; rw [Finset.sum_comm]
    have per (j : Fin (n+1)) :
        (∑ w : Fin (n+2) → J, equalLabel v (w 0) (w j.succ) *
          word (equalLabel v) n (fun i => w (j.succAbove i).succ)) =
        Fintype.card J*v*moment (Fintype.card J*v) n := by
      rw [pick_two j (fun a b w => equalLabel v a b * word (equalLabel v) n w)]
      simp only [← Finset.mul_sum,label_sum J v n]
      simp [equalLabel,ite_mul,Finset.sum_ite_eq, mul_assoc]
    simp_rw [per]
    simp [mul_assoc]

theorem even_coeff (v x : ℝ) (k : ℕ) :
    x^(2*k) / (Nat.factorial (2*k):ℝ) * moment v (2*k) = (v*x^2/2)^k/(Nat.factorial k:ℝ) := by
  induction k with
  | zero => simp [moment]
  | succ k ih =>
    calc _ = (x^(2*k) / (Nat.factorial (2*k):ℝ) * moment v (2*k)) *
               (v*x^2/2) / ((k:ℝ)+1) := by
                rw [show 2*(k+1)=2*k+2 by omega,moment,Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),pow_add]
                push_cast; field_simp; ring
         _ = _ := by rw [ih,pow_succ,Nat.factorial_succ]; push_cast; field_simp; ring

theorem odd_moment (v : ℝ) (k : ℕ) : moment v (2*k+1)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2*(k+1)+1=(2*k+1)+2 by omega,moment,ih,mul_zero]

theorem gaussian_sum (v x : ℝ) :
    HasSum (fun n => x^n/(Nat.factorial n:ℝ)*moment v n) (Real.exp (v*x^2/2)) := by
  rw [← add_zero (Real.exp _)]
  apply HasSum.even_add_odd
  · simp_rw [even_coeff]
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ℝ (v*x^2/2)
  · simpa [odd_moment] using (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0)

end
end MemoryProofs.Wick

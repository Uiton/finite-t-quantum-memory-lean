import MemoryProofs.PinnedWick
import Mathlib.Data.List.OfFn
namespace MemoryProofs.WickLists
open Finset MemoryProofs.Wick
open scoped BigOperators
noncomputable section
variable {A : Type*}

/-- Sum over choices of one position. Equal entries at different positions
remain distinct choices and all surviving entries retain their order. -/
def select (f : A → List A → ℂ) : List A → ℂ
  | [] => 0
  | a::w => f a w + select (fun b t => f b (a::t)) w

theorem select_congr (w : List A) (f g : A → List A → ℂ)
    (h : ∀ a t, t.length+1 = w.length → f a t=g a t) : select f w=select g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons a w ih =>
    rw [select,select,h a w rfl]; congr 1
    exact ih _ _ (fun b t ht => h b (a::t) (by simp only [List.length_cons]; omega))

theorem ofFn_delete {n : ℕ} (w : Fin (n+2) → A) (j : Fin (n+1)) :
    List.ofFn (j.succ.removeNth w) = w 0 :: List.ofFn (j.removeNth (Fin.tail w)) := by
  rw [List.ofFn_succ]; congr 1
  · simp [Fin.removeNth,Fin.succ_succAbove_zero]
  · apply congrArg List.ofFn; funext i; exact congrArg w (Fin.succ_succAbove_succ j i)

theorem select_ofFn : ∀ n (w : Fin (n+1) → A) (f : A → List A → ℂ),
    select f (List.ofFn w) = ∑ j, f (w j) (List.ofFn (j.removeNth w))
  | 0,w,f => by simp [List.ofFn_succ,select]
  | n+1,w,f => by
    rw [List.ofFn_succ,select,select_ofFn n (fun i => w i.succ),Fin.sum_univ_succ (f := fun j => f (w j) (List.ofFn (j.removeNth w)))]
    simp only [Fin.removeNth_zero,ofFn_delete,Fin.tail]; rfl

def eval (C : A → A → ℂ) (w : List A) := word C w.length w.get

theorem eval_ofFn (C : A → A → ℂ) {n : ℕ} (w : Fin n → A) : eval C (List.ofFn w) = word C n w := by
  have transport {m n : ℕ} (h : m=n) (a : Fin m → A) (b : Fin n → A)
      (same : ∀ i, a i=b (Fin.cast h i)) : word C m a = word C n b := by
    subst n; exact congrArg _ (funext same)
  exact transport List.length_ofFn _ w (by intro i; simp [List.get_eq_getElem]; rfl)

theorem eval_cons (C : A → A → ℂ) (x : A) (w : List A) :
    eval C (x::w)=select (fun y t => C x y * eval C t) w := by
  have step {n : ℕ} (v : Fin n → A) :
      eval C (x::List.ofFn v)=select (fun y t => C x y*eval C t) (List.ofFn v) := by
    have h : List.ofFn (Fin.cons x v) = x::List.ofFn v := by rw [List.ofFn_succ]; simp
    rw [← h,eval_ofFn]
    cases n with
    | zero => simp [word,select]
    | succ n =>
      rw [word,select_ofFn]
      apply sum_congr rfl; intro j _
      rw [eval_ofFn]; rfl
  simpa using step w.get

private theorem select_split (P : A → Bool) (xs : List A) (f : A → List A → ℂ) (g : List A → ℂ) :
    select (fun y t => if P y then f y (t.filter P)*g (t.filter (fun x => !(P x))) else 0) xs =
    select f (xs.filter P)*g (xs.filter (fun x => !(P x))) := by
  induction xs generalizing f g with
  | nil => simp [select]
  | cons a xs ih =>
    cases ha : P a with
    | false =>
      simpa [select,List.filter_cons,ha] using ih f (fun t => g (a::t))
    | true =>
      simp only [select,List.filter_cons,ha,Bool.not_true,if_true,Bool.false_eq_true,if_false,add_mul]
      congr 1
      simpa [select,List.filter_cons,ha] using ih (fun y t => f y (a::t)) g

private theorem peel (C : A → A → ℂ) (P : A → Bool) (x : A) (xs : List A) (px : P x=true)
    (cross : ∀ a b, P a≠P b → C a b=0)
    (ih : ∀ t : List A, t.length+1=xs.length →
      eval C t=eval C (t.filter P)*eval C (t.filter (fun i => !(P i)))) :
    eval C (x::xs)=eval C ((x::xs).filter P)*eval C ((x::xs).filter (fun i => !(P i))) := by
  rw [eval_cons]
  simp only [List.filter_cons,px,if_true,Bool.not_true,Bool.false_eq_true,if_false,eval_cons]
  rw [← select_split]
  apply select_congr
  intro a t ht; rw [ih t ht]
  cases pa : P a with
  | false => simp [cross x a (by simp [px,pa])]
  | true => simp [mul_assoc]

theorem split (C : A → A → ℂ) (P : A → Bool) (xs : List A)
    (cross : ∀ a b, P a≠P b → C a b=0) :
    eval C xs=eval C (xs.filter P)*eval C (xs.filter (fun x => !(P x))) := by
  cases xs with
  | nil => simp [eval,word]
  | cons a xs =>
    cases h : P a with
    | true => exact peel C P a xs h cross (fun t ht => split C P t cross)
    | false =>
      have aux := peel C (fun x => !(P x)) a xs (by simp [h])
        (fun x y hp => cross x y (fun e => hp (congrArg Bool.not e)))
        (fun t ht => by simpa [mul_comm] using split C P t cross)
      simpa [mul_comm] using aux
termination_by xs.length
decreasing_by all_goals (simp_all; omega)

/-- Independent oscillator traces factor for interleaved, time-ordered words. -/
theorem independent_product {J : Type*} [Fintype J] [DecidableEq J] (C : A → A → ℂ) (label : A → J)
    (cross : ∀ a b, label a≠label b → C a b=0) (w : List A) :
    eval C w = ∏ j, eval C (w.filter (fun x => decide (label x=j))) := by
  classical
  have factor (s : Finset J) : ∀ t : List A, (∀ x∈t, label x∈s) →
      eval C t = ∏ j ∈ s, eval C (t.filter (fun x => decide (label x=j))) := by
    induction s using Finset.induction_on with
    | empty =>
      intro t ht
      cases t with
      | nil => simp [eval,word]
      | cons x xs => exact False.elim (by simpa using ht x (by simp))
    | insert j s hj ih =>
      intro t ht
      let P := fun x : A => decide (label x=j)
      let u := t.filter (fun x => !(P x))
      have cr a b (h : P a≠P b) : C a b=0 := cross _ _ (fun e => h (by simp [P,e]))
      rw [split C P t cr,prod_insert hj]
      congr 1
      have hu : ∀ a∈u, label a ∈ s := by
        intro a ha; obtain ⟨hat,ne⟩ := List.mem_filter.mp ha
        have hs := ht a hat; change label a∈insert j s at hs
        exact (mem_insert.mp hs).resolve_left (by simpa [P] using ne)
      change eval C u=_
      rw [ih u hu]; apply prod_congr rfl; intro k hk
      apply congrArg (eval C)
      unfold u P; rw [List.filter_filter]
      apply List.filter_congr; intro x _
      by_cases h : label x=k <;> simp [h,ne_of_mem_of_not_mem hk hj]
  exact factor univ w (by simp)

theorem select_prefix (f : A → List A → ℂ) (b : A) (xs : List A) (k : ℕ) :
    select f (List.replicate k b ++ xs) =
      (k:ℂ)*f b (List.replicate (k-1) b ++ xs) +
      select (fun y t => f y (List.replicate k b ++ t)) xs := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,select,ih (fun y t => f y (b::t))]
    cases k with
    | zero => simp
    | succ k => simp [List.replicate_succ]; ring

/-- Coincident pinned insertions are ordinary slots of the original ordered word. -/
theorem eval_pinned (C : A → A → ℂ) (b : A) : ∀ p n (w : Fin n → A),
    eval C (List.replicate p b ++ List.ofFn w)=PinnedWick.pinned C b p n w
  | 0,n,w => by simpa [PinnedWick.pinned] using eval_ofFn C w
  | 1,0,w => by rw [List.ofFn_zero]; rfl
  | 1,n+1,w => by
    simp only [List.replicate_one,List.singleton_append,eval_cons,select_ofFn,eval_ofFn,PinnedWick.pinned]
  | p+2,0,w => by
    rw [List.replicate_succ,List.cons_append,eval_cons,select_prefix]
    simp only [List.ofFn_zero,select,add_zero,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one,PinnedWick.pinned]
    rw [← eval_pinned C b p 0 w]; simp [mul_assoc]
  | p+2,n+1,w => by
    rw [List.replicate_succ,List.cons_append,eval_cons,select_prefix,select_ofFn,PinnedWick.pinned]
    simp only [Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one,eval_pinned C b p (n+1),
      eval_pinned C b (p+1) n,mul_assoc]

end
end MemoryProofs.WickLists

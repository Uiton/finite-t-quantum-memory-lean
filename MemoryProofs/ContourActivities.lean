import MemoryProofs.OrderedVolume
import MemoryProofs.LabelledDyson
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

namespace MemoryProofs.ContourActivities
open Finset MemoryProofs.MomentEstimates MemoryProofs.OrderedVolume
open scoped BigOperators
noncomputable section
variable {A J : Type*} {N : ℕ}

/-- The two subsequences use the increasing ranks of their slots. -/
def weave (T : Finset (Fin N)) (a : Fin Tᶜ.card → A) (w : Fin T.card → J)
    (i : Fin N) : A ⊕ J :=
  if h : i ∈ T then .inr (w ((T.orderIsoOfFin rfl).symm ⟨i,h⟩))
  else .inl (a ((Tᶜ.orderIsoOfFin rfl).symm ⟨i,mem_compl.mpr h⟩))

theorem field_rank (T : Finset (Fin N)) (a : Fin Tᶜ.card → A) (w : Fin T.card → J)
    (j : Fin T.card) : weave T a w (T.orderIsoOfFin rfl j) = .inr (w j) := by
  let e := T.orderIsoOfFin (k := T.card) rfl
  change weave T a w (e j) = _
  simp only [weave, (e j).property, dif_pos]
  exact congrArg (fun x => Sum.inr (w x)) (e.symm_apply_apply j)

theorem scalar_rank (T : Finset (Fin N)) (a : Fin Tᶜ.card → A) (w : Fin T.card → J)
    (j : Fin Tᶜ.card) : weave T a w (Tᶜ.orderIsoOfFin rfl j) = .inl (a j) := by
  let e := Tᶜ.orderIsoOfFin (k := Tᶜ.card) rfl
  change weave T a w (e j) = _
  simp only [weave, mem_compl.mp (e j).property, dif_neg]
  exact congrArg (fun x => Sum.inl (a x)) (e.symm_apply_apply j)

/-- Every native word has a unique pair of ordered label lists once its field
slots are read. Scalar labels can vary independently of the field word. -/
theorem reconstruct (f : Fin N → A ⊕ J) (T : Finset (Fin N))
    (tags : ∀ i, i ∈ T ↔ ∃ j, f i = .inr j) :
    ∃! p : (Fin Tᶜ.card → A) × (Fin T.card → J), weave T p.1 p.2 = f := by
  classical
  let es := Tᶜ.orderIsoOfFin (k := Tᶜ.card) rfl
  let ef := T.orderIsoOfFin (k := T.card) rfl
  have hs (j : Fin Tᶜ.card) : ∃ a, f (es j) = .inl a := by
    cases h : f (es j) with
    | inl a => exact ⟨a,rfl⟩
    | inr b => exact False.elim (mem_compl.mp (es j).property ((tags _).mpr ⟨b,h⟩))
  choose a ha using hs
  choose w hw using fun j : Fin T.card => (tags _).mp (ef j).property
  refine ⟨(a,w), ?_, ?_⟩
  · funext i
    by_cases hi : i ∈ T
    · let j := ef.symm ⟨i,hi⟩
      have hij : (ef j : Fin N) = i := congrArg Subtype.val (ef.apply_symm_apply ⟨i,hi⟩)
      rw [← hij,field_rank,hw]
    · let j := es.symm ⟨i,mem_compl.mpr hi⟩
      have hij : (es j : Fin N) = i := congrArg Subtype.val (es.apply_symm_apply _)
      rw [← hij,scalar_rank,ha]
  · rintro ⟨a',w'⟩ hp
    apply Prod.ext
    · funext j
      exact Sum.inl.inj ((scalar_rank T a' w' j).symm.trans ((congrFun hp (es j)).trans (ha j)))
    · funext j
      exact Sum.inr.inj ((field_rank T a' w' j).symm.trans ((congrFun hp (ef j)).trans (hw j)))

noncomputable def fieldSlots (f : Fin N → A ⊕ J) : Finset (Fin N) := by
  classical exact univ.filter (fun i => ∃ j, f i = .inr j)

theorem unique_labels (f : Fin N → A ⊕ J) :
    let T := fieldSlots f
    ∃! p : (Fin Tᶜ.card → A) × (Fin T.card → J), weave T p.1 p.2 = f := by
  classical
  exact reconstruct f _ (by simp [fieldSlots])

/-- For a fixed ordered field word, count masks, sum the independent scalar
labels, and divide by the factorial of the entire branch order. Rates include
the branch duration. -/
def branch [Fintype A] (rate : A → ℝ) (x : ℝ) (k n : ℕ) : ℝ :=
  (∑ _T ∈ (univ : Finset (Fin (k+n))).powersetCard n,
    (∑ a : Fin k → A, ∏ i, rate (a i)) * x^n) / ((k+n).factorial:ℝ)

theorem branch_volume [Fintype A] (rate : A → ℝ) (x : ℝ) (k n : ℕ) :
    branch rate x k n = coeff (∑ a, rate a) k * coeff x n := by
  simp only [branch,Finset.sum_const,card_powersetCard,card_univ,Fintype.card_fin,
    nsmul_eq_mul,LabelledDyson.weight_sum]
  have h := interleavings x (∑ a, rate a) (k+n) n (by omega)
  rw [Nat.add_sub_cancel] at h
  simpa only [mul_comm,mul_left_comm,mul_assoc] using h

/-- Sum both insertion counts over contiguous branches before applying the
single Wick functional to their concatenated field sequence. -/
def allocation : List (ℝ × ℝ) → ℕ → ℕ → ℝ
  | [], k, n => coeff 0 k * coeff 0 n
  | a::as, k, n => ∑ i ∈ range (k+1), ∑ j ∈ range (n+1),
      (coeff a.1 i * coeff a.2 j) * allocation as (k-i) (n-j)

theorem allocation_sum (b : List (ℝ × ℝ)) (k n : ℕ) :
    allocation b k n = coeff (b.map Prod.fst).sum k * coeff (b.map Prod.snd).sum n := by
  induction b generalizing k n with
  | nil => rfl
  | cons a as ih =>
    simp only [allocation,ih,List.map_cons,List.sum_cons]
    rw [← join_branches a.1 _ k, ← join_branches a.2 _ n, Finset.sum_mul]
    apply sum_congr rfl; intro i _
    rw [Finset.mul_sum]; apply sum_congr rfl; intro j _; ring

/-- Start from the slot counts and individual scalar labels on each branch. -/
def labeledAllocation [Fintype A] : List ((A → ℝ) × ℝ) → ℕ → ℕ → ℝ
  | [], k, n => coeff 0 k * coeff 0 n
  | a::as, k, n => ∑ i ∈ range (k+1), ∑ j ∈ range (n+1),
      branch a.1 a.2 i j * labeledAllocation as (k-i) (n-j)

theorem collapse_labels [Fintype A] (b : List ((A → ℝ) × ℝ)) (k n : ℕ) :
    labeledAllocation b k n = allocation (b.map (fun a => (∑ i, a.1 i, a.2))) k n := by
  induction b generalizing k n with
  | nil => rfl
  | cons a as ih =>
    simp only [labeledAllocation,List.map_cons,allocation,branch_volume,ih]

theorem wick_orders (J : Type*) [Fintype J] [DecidableEq J] (b : List (ℝ × ℝ))
    (v : ℝ) (k n : ℕ) :
    (∑ w : Fin n → J, allocation b k n * Wick.word (Wick.equalLabel v) n w) =
      coeff (b.map Prod.fst).sum k * coeff (b.map Prod.snd).sum n *
        Wick.moment (Fintype.card J * v) n := by
  rw [← mul_sum,Wick.label_sum,allocation_sum]

def pulse (M A β τ q ε g : ℝ) : List (ℝ × ℝ) :=
  [(2*β*(M*A*ε),2*β*(g*A)),(τ*(M*A*(q+ε)),τ*(g*A)),
   (β*(M*A*ε),β*(g*A)),(τ*(M*A*(q+ε)),τ*(g*A))]

/-- Bare check activity appears on the two real-time branches only. -/
theorem pulse_orders (J : Type*) [Fintype J] [DecidableEq J]
    (M A β τ q ε g v : ℝ) (k n : ℕ) :
    (∑ w : Fin n → J, allocation (pulse M A β τ q ε g) k n *
      Wick.word (Wick.equalLabel v) n w) =
      coeff (M*A*(2*q*τ+(3*β+2*τ)*ε)) k * coeff (g*A*(3*β+2*τ)) n *
      Wick.moment (Fintype.card J*v) n := by
  rw [wick_orders]; simp only [pulse,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  congr 3 <;> ring

/-- Summing both grades yields the scalar exponential times the Gaussian
moment-generating function for one global ordered field word. -/
theorem pulse_sum (J : Type*) [Fintype J] [DecidableEq J] (M A β τ q ε g v : ℝ) :
    HasSum (fun k => ∑' n, ∑ w : Fin n → J, allocation (pulse M A β τ q ε g) k n *
        Wick.word (Wick.equalLabel v) n w)
      (Real.exp (M*A*(2*q*τ+(3*β+2*τ)*ε)) *
        Real.exp ((Fintype.card J*v)*(g*A*(3*β+2*τ))^2/2)) := by
  let s := M*A*(2*q*τ+(3*β+2*τ)*ε)
  let x := g*A*(3*β+2*τ)
  let V := (Fintype.card J:ℝ)*v
  simp_rw [pulse_orders]
  change HasSum (fun k => ∑' n, coeff s k * coeff x n * Wick.moment V n)
    (Real.exp s * Real.exp (V*x^2/2))
  have row (k : ℕ) : (∑' n, coeff s k * coeff x n * Wick.moment V n) =
      coeff s k * Real.exp (V*x^2/2) := by
    simp_rw [mul_assoc]
    rw [tsum_mul_left]
    exact congrArg _ (Wick.gaussian_sum V x).tsum_eq
  simp_rw [row]
  simpa only [coeff, Real.exp_eq_exp_ℝ] using
    (NormedSpace.expSeries_div_hasSum_exp ℝ s).mul_right (Real.exp (V*x^2/2))

end
end MemoryProofs.ContourActivities

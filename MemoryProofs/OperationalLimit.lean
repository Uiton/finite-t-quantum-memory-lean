import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
namespace MemoryProofs.OperationalLimit
open Finset Matrix Filter
open scoped Topology BigOperators ComplexConjugate ComplexOrder
noncomputable section

abbrev Channel (I O : Type*) := I → I → O → O → ℂ
variable {I O : Type*} [Fintype I] [Fintype O]

def amplitude {D : Type*} [Fintype D] {r : ℕ} (u : D → Fin r → ℂ) :=
  Real.sqrt (∑ a, ∑ i, ‖u a i‖^2)
def insertBlock {D : Type*} [DecidableEq D] {r : ℕ} (a : D) (u : Fin r → ℂ) (b : D) :=
  if b=a then u else 0
def form {r : ℕ} (B : O → Fin r → O → Fin r → ℂ) (x y : O → Fin r → ℂ) :=
  ∑ a, ∑ i, ∑ b, ∑ j, conj (x a i)*B a i b j*y b j

/-- Variational diamond tests. Left and right vectors describe a rank-one
input on system plus a finite reference. B is a contraction on output plus
the same reference. Both vectors range independently in the Euclidean unit ball. -/
structure Test (I O : Type*) [Fintype I] [Fintype O] where
  r : ℕ
  x : I → Fin r → ℂ
  y : I → Fin r → ℂ
  nx : amplitude x ≤ 1
  ny : amplitude y ≤ 1
  obs : O → Fin r → O → Fin r → ℂ
  contract : ∀ u v, ‖form obs u v‖ ≤ amplitude u*amplitude v

variable [DecidableEq O]
def evaluate (T : Channel I O) (P : Test I O) :=
  ∑ i, ∑ j, ∑ a, ∑ b, T i j a b * form P.obs (insertBlock b (P.y j)) (insertBlock a (P.x i))

theorem block_le_one {r : ℕ} (x : I → Fin r → ℂ) (h : amplitude x ≤ 1) (i : I) (a : O) :
    amplitude (insertBlock a (x i)) ≤ 1 := by
  classical
  have eq : amplitude (insertBlock a (x i)) = Real.sqrt (∑ t, ‖x i t‖^2) := by
    unfold amplitude
    have part b : (∑ t, ‖insertBlock a (x i) b t‖^2) = if b=a then ∑ t, ‖x i t‖^2 else 0 := by
      by_cases hb : b=a <;> simp [insertBlock,hb]
    simp [part]
  rw [eq]
  exact (Real.sqrt_le_sqrt (single_le_sum (fun j _ => show 0≤∑ t, ‖x j t‖^2 by positivity) (mem_univ i))).trans h

def entryBound (T : Channel I O) := ∑ i, ∑ j, ∑ a, ∑ b, ‖T i j a b‖

theorem evaluate_bound (T : Channel I O) (P : Test I O) : ‖evaluate T P‖ ≤ entryBound T := by
  unfold evaluate entryBound
  iterate 4
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro _ _
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply (P.contract _ _).trans
  simpa only [one_mul] using mul_le_mul (block_le_one _ P.ny _ _) (block_le_one _ P.nx _ _)
    (Real.sqrt_nonneg _) zero_le_one

def tests (T : Channel I O) : Set ℝ := insert 0 (Set.range (fun P : Test I O => ‖evaluate T P‖))
def diamond (T : Channel I O) : ℝ := sSup (tests T)

theorem diamond_bounds (T : Channel I O) : 0≤diamond T ∧ diamond T≤entryBound T := by
  have upper : ∀ y ∈ tests T, y≤entryBound T := by
    rintro y (rfl | ⟨P,rfl⟩)
    · unfold entryBound; positivity
    · exact evaluate_bound T P
  exact ⟨le_csSup ⟨_,upper⟩ (Set.mem_insert _ _), csSup_le ⟨_,Set.mem_insert _ _⟩ upper⟩

theorem test_le_diamond (T : Channel I O) (P : Test I O) : ‖evaluate T P‖ ≤ diamond T := by
  apply le_csSup
  · refine ⟨entryBound T,?_⟩
    rintro y (rfl | ⟨p,rfl⟩)
    · unfold entryBound; positivity
    · exact evaluate_bound T p
  · exact Set.mem_insert_of_mem _ ⟨P,rfl⟩

/-- Entrywise convergence controls the supremum uniformly over all finite
reference dimensions. There is no reference-dimension factor in the estimate. -/
theorem diamond_converges (T : ℕ → Channel I O) (S : Channel I O)
    (lim : ∀ i j a b, Tendsto (fun k => T k i j a b) atTop (𝓝 (S i j a b))) :
    Tendsto (fun k => diamond (T k-S)) atTop (𝓝 0) := by
  have h : Tendsto (fun k => entryBound (T k-S)) atTop (𝓝 0) := by
    have e i j a b : Tendsto (fun k => ‖T k i j a b-S i j a b‖) atTop (𝓝 0) := by
      simpa using ((lim i j a b).sub_const (S i j a b)).norm
    simpa [entryBound] using tendsto_finset_sum univ (fun i _ => tendsto_finset_sum univ fun j _ =>
      tendsto_finset_sum univ fun a _ => tendsto_finset_sum univ fun b _ => e i j a b)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => (diamond_bounds _).1) (fun k => (diamond_bounds _).2)

theorem closed_uniform_bound (T : ℕ → Channel I O) (S : Channel I O) {E : ℝ} (he : 0≤E)
    (lim : ∀ i j a b, Tendsto (fun k => T k i j a b) atTop (𝓝 (S i j a b)))
    (bound : ∀ k, diamond (T k)≤E) : diamond S≤E := by
  apply csSup_le ⟨_,Set.mem_insert _ _⟩
  rintro y (rfl | ⟨P,rfl⟩)
  · exact he
  · have t : Tendsto (fun k => evaluate (T k) P) atTop (𝓝 (evaluate S P)) :=
      tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ fun j _ =>
        tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => (lim i j a b).mul_const _)
    exact le_of_tendsto t.norm (Eventually.of_forall fun k => (test_le_diamond (T k) P).trans (bound k))

def amplify {r : ℕ} (T : Channel I O) (X : Matrix (I × Fin r) (I × Fin r) ℂ) :
    Matrix (O × Fin r) (O × Fin r) ℂ := fun a b => ∑ i, ∑ j, T i j a.1 b.1 * X (i,a.2) (j,b.2)

def CP (T : Channel I O) := ∀ r (X : Matrix (I × Fin r) (I × Fin r) ℂ), X.PosSemidef → (amplify T X).PosSemidef
def TP [DecidableEq I] (T : Channel I O) := ∀ i j, ∑ a, T i j a a = if i=j then 1 else 0

private theorem psd_limit {D : Type*} [Fintype D] (U : ℕ → Matrix D D ℂ) (A : Matrix D D ℂ)
    (lim : ∀ i j, Tendsto (fun k => U k i j) atTop (𝓝 (A i j)))
    (h : ∀ k, (U k).PosSemidef) : A.PosSemidef := by
  constructor
  · ext i j
    have t := (Complex.continuous_conj.continuousAt.tendsto.comp (lim j i))
    exact tendsto_nhds_unique (t.congr' (Eventually.of_forall fun k => congrFun (congrFun (h k).1.eq i) j)) (lim i j)
  · intro x
    have t : Tendsto (fun k => dotProduct (star x) (U k *ᵥ x)) atTop (𝓝 (dotProduct (star x) (A *ᵥ x))) :=
      tendsto_finset_sum _ (fun i _ => tendsto_const_nhds.mul (tendsto_finset_sum _ fun j _ => (lim i j).mul_const _))
    apply Complex.nonneg_iff.mpr
    constructor
    · exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp t)
        (Eventually.of_forall fun k => (Complex.nonneg_iff.mp ((h k).2 x)).1)
    · exact tendsto_nhds_unique ((tendsto_const_nhds (x := (0:ℝ))).congr' (Eventually.of_forall fun k =>
        (Complex.nonneg_iff.mp ((h k).2 x)).2)) (Complex.continuous_im.continuousAt.tendsto.comp t)

omit [DecidableEq O] in
theorem cptp_closed [DecidableEq I] (T : ℕ → Channel I O) (S : Channel I O)
    (lim : ∀ i j a b, Tendsto (fun k => T k i j a b) atTop (𝓝 (S i j a b)))
    (h : ∀ k, CP (T k) ∧ TP (T k)) : CP S ∧ TP S := by
  constructor
  · intro r X hx
    exact psd_limit (fun k => amplify (T k) X) _ (fun a b => tendsto_finset_sum _ (fun i _ =>
      tendsto_finset_sum _ (fun j _ => (lim i j a.1 b.1).mul_const _))) (fun k => (h k).1 r X hx)
  · intro i j
    exact tendsto_nhds_unique (tendsto_finset_sum _ fun a _ => lim i j a a)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun k => ((h k).2 i j).symm))

end
end MemoryProofs.OperationalLimit

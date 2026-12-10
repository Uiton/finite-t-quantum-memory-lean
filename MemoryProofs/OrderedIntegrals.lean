import MemoryProofs.ForwardSamples
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace MemoryProofs.OrderedIntegrals
open MeasureTheory Filter MemoryProofs.LabelledDyson
open scoped Topology
noncomputable section

def simplex : (n : ℕ) → ((Fin n → ℝ) → ℂ) → ℝ → ℂ
  | 0,f,_ => f Fin.elim0
  | n+1,f,T => ∫ u in (0:ℝ)..T, simplex n (fun s => f (Fin.cons u s)) u

def Ordered {n : ℕ} (T : ℝ) (s : Fin n → ℝ) := Antitone s ∧ ∀ i, s i∈Set.Icc 0 T

theorem cons {n : ℕ} {u T : ℝ} {s : Fin n → ℝ} (hu : u∈Set.Icc 0 T) (hs : Ordered u s) :
    Ordered T (Fin.cons u s) := by
  refine ⟨?_,?_⟩
  · intro i; refine Fin.cases ?_ (fun a => ?_) i
    · intro j; exact Fin.cases (fun _ => le_rfl) (fun b _ => (hs.2 b).2) j
    · intro j; exact Fin.cases (fun h => False.elim ((not_le_of_gt (Fin.succ_pos a)) h))
          (fun b h => hs.1 (Fin.succ_le_succ_iff.mp h)) j
  · intro i; exact Fin.cases hu (fun a => ⟨(hs.2 a).1,(hs.2 a).2.trans hu.2⟩) i

theorem cont {X : Type*} [TopologicalSpace X] (n : ℕ) (f : X → (Fin n → ℝ) → ℂ) (t : X → ℝ)
    (hc : Continuous f.uncurry) (ht : Continuous t) : Continuous fun x => simplex n (f x) (t x) := by
  induction n generalizing X with
  | zero => exact hc.comp (continuous_id.prodMk continuous_const)
  | succ n ih =>
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (s := t) _ ht
    apply ih (fun x : X×ℝ => fun s => f x.1 (Fin.cons x.2 s)) (fun x => x.2) _ continuous_snd
    have append : Continuous (fun q : (X×ℝ) × (Fin n → ℝ) => Fin.cons (α := fun _ : Fin (n+1) => ℝ) q.1.2 q.2) :=
      (continuous_snd.comp continuous_fst).finCons (π := fun _ : Fin (n+1) => ℝ) continuous_snd
    exact hc.comp ((continuous_fst.comp continuous_fst).prodMk append)

theorem size : ∀ n (f : (Fin n → ℝ) → ℂ) {T C : ℝ}, 0≤T → 0≤C →
    (∀ s, Ordered T s → ‖f s‖≤C) → ‖simplex n f T‖≤C*T^n
  | 0,f,T,C,hT,hC,b => by
    simpa [simplex] using b Fin.elim0 ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | n+1,f,T,C,hT,hC,b => by
    have h (u : ℝ) (hu : u∈Set.Icc 0 T) : ‖simplex n (fun s => f (Fin.cons u s)) u‖≤C*T^n :=
      (size n _ hu.1 hC (fun s hs => b _ (cons hu hs))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 n) hC)
    unfold simplex
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := T)
      (fun u hu => h u (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le hT] using hu)))
    simpa [pow_succ,abs_of_nonneg hT,mul_assoc] using hh

/-- Dominated convergence inside every time-ordered integral. Only ordered
tuples require a pointwise bound or a limit; no convergence off the strip is used. -/
theorem limit : ∀ n (f : ℕ → (Fin n → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ) {T C : ℝ},
    0≤T → 0≤C → (∀ k, Continuous (f k)) → (∀ k s, Ordered T s → ‖f k s‖≤C) →
    (∀ s, Ordered T s → Tendsto (fun k => f k s) atTop (𝓝 (g s))) →
    Tendsto (fun k => simplex n (f k) T) atTop (𝓝 (simplex n g T))
  | 0,f,g,T,C,hT,hC,hf,b,l => l Fin.elim0 ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | n+1,f,g,T,C,hT,hC,hf,b,l => by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C*T^n)
    · apply Eventually.of_forall; intro k
      exact (cont n (fun u s => f k (Fin.cons u s)) id ((hf k).comp (continuous_fst.finCons (π := fun _ : Fin (n+1) => ℝ) continuous_snd)) continuous_id).aestronglyMeasurable
    · apply Eventually.of_forall; intro k
      apply Eventually.of_forall; intro u hu
      have h : u∈Set.Icc 0 T := Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le hT] using hu)
      exact (size n _ h.1 hC (fun s hs => b k _ (cons h hs))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 n) hC)
    · exact intervalIntegrable_const
    · apply Eventually.of_forall; intro u hu
      have h : u∈Set.Icc 0 T := Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le hT] using hu)
      exact limit n (fun k s => f k (Fin.cons u s)) (fun s => g (Fin.cons u s)) h.1 hC
        (fun k => (hf k).comp (continuous_const.finCons (π := fun _ : Fin (n+1) => ℝ) continuous_id))
        (fun k s hs => b k _ (cons h hs)) (fun s hs => l _ (cons h hs))

/-- Every scalar test of a matrix Dyson coefficient is this nested integral,
with its original ordered matrix product as integrand. -/
theorem tested {J E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (K : J → ℝ → E) (continuousK : ∀ j, Continuous (K j)) : ∀ n w t (f : E →L[ℝ] ℂ),
    f (term K n w t)=simplex n (fun s => f (List.ofFn (fun i => K (w i) (s i))).prod) t
  | 0,w,t,f => by simp [term,simplex]
  | n+1,w,t,f => by
    rw [term,← f.intervalIntegral_comp_comm (((continuousK _).mul (continuous_term K continuousK n _)).intervalIntegrable ..),simplex]
    apply intervalIntegral.integral_congr
    intro u _
    have ih := tested K continuousK n (Fin.tail w) u (f.comp (ContinuousLinearMap.mul ℝ E (K (w 0) u)))
    simpa only [List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ,Fin.tail,ContinuousLinearMap.comp_apply] using ih

end
end MemoryProofs.OrderedIntegrals

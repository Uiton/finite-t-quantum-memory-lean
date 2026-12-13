import MemoryProofs.PacketSupport
import MemoryProofs.ReverseGibbs

namespace MemoryProofs.PacketBoundaryPaths
open Finset Filter MeasureTheory MemoryProofs.MomentEstimates
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1050000
variable {X : Type*}

def advance (adj : X → Finset X) (v : X → ℝ) (i : X) := ∑ j ∈ adj i, v j

def counts (adj : X → Finset X) (seed : X → ℝ) : ℕ → X → ℝ
  | 0 => seed
  | n+1 => advance adj (counts adj seed n)

def reaches (adj : X → Finset X) (hit : X → Prop) : ℕ → X → Prop
  | 0,i => hit i
  | n+1,i => ∃ j ∈ adj i, reaches adj hit n j

theorem counts_vanish (adj : X → Finset X) (hit : X → Prop) (seed : X → ℝ)
    (support : ∀ i, ¬hit i → seed i=0) :
    ∀ n i, ¬reaches adj hit n i → counts adj seed n i=0
  | 0,_,h => support _ h
  | n+1,_,h => sum_eq_zero fun j hj => counts_vanish adj hit seed support n j (fun hr => h ⟨j,hj,hr⟩)

theorem counts_bounds (adj : X → Finset X) (seed : X → ℝ) {d K : ℝ}
    (hd : 0 ≤ d) (hK : 0 ≤ K) (deg : ∀ i, (adj i).card ≤ d)
    (hseed : ∀ i, 0 ≤ seed i ∧ seed i ≤ K) :
    ∀ n i, 0 ≤ counts adj seed n i ∧ counts adj seed n i ≤ K*d^n
  | 0,i => by simpa [counts] using hseed i
  | n+1,i => by
    constructor
    · exact sum_nonneg fun j _ => (counts_bounds adj seed hd hK deg hseed n j).1
    · calc
        _ ≤ ∑ _j ∈ adj i, K*d^n := sum_le_sum fun j _ => (counts_bounds adj seed hd hK deg hseed n j).2
        _ = (adj i).card*(K*d^n) := by simp
        _ ≤ _ := (mul_le_mul_of_nonneg_right (deg i) (by positivity)).trans_eq (by rw [pow_succ]; ring)

private theorem coeff_integral (n : ℕ) (a T : ℝ) :
    (∫ t in (0:ℝ)..T, coeff (a*t) n) = T * coeff (a*T) n / (n+1:ℕ) := by
  have eq : (fun t : ℝ => coeff (a*t) n) = fun t => (a^n/(n.factorial:ℝ))*t^n := by
    funext t; simp only [coeff,mul_pow]; ring
  rw [eq,intervalIntegral.integral_const_mul,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,coeff,mul_pow,pow_succ,Nat.cast_succ]
  ring

private theorem next (n : ℕ) (a T : ℝ) :
    a*(∫ t in (0:ℝ)..T, coeff (a*t) n) = coeff (a*T) (n+1) := by
  rw [coeff_integral n a T]
  simp only [coeff,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring

/-- Iterate a local Volterra inequality. The remainder uses any uniform
finite-volume cap, which disappears after all orders are included. -/
theorem volterra_iterate (adj : X → Finset X) (seed : X → ℝ) (f : X → ℝ → ℝ)
    {T a d cap : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : 0 ≤ cap)
    (deg : ∀ i, (adj i).card ≤ d) (cont : ∀ i, Continuous (f i))
    (normCap : ∀ i t, t ∈ Set.Icc 0 T → f i t ≤ cap)
    (ineq : ∀ i t, t ∈ Set.Icc 0 T →
       f i t ≤ seed i + a*(∫ s in (0:ℝ)..t, advance adj (fun j => f j s) i)) :
    ∀ N i t, t ∈ Set.Icc 0 T →
      f i t ≤ (∑ k ∈ range N, coeff (a*t) k * counts adj seed k i) + coeff (a*d*t) N*cap := by
  intro N
  induction N with
  | zero =>
    intro i t ht
    simpa [coeff] using normCap i t ht
  | succ N ih =>
    intro i t ht
    let p (u : ℝ) := (∑ k ∈ range N, coeff (a*u) k * counts adj seed (k+1) i) + d*(coeff (a*d*u) N*cap)
    have cap' (u : ℝ) (hu : u ∈ Set.Icc 0 t) :
        advance adj (fun j => f j u) i ≤ p u := by
      have hu0 := hu.1
      unfold advance p
      calc _ ≤ ∑ j ∈ adj i, ((∑ k ∈ range N, coeff (a*u) k * counts adj seed k j) +
          coeff (a*d*u) N*cap) := sum_le_sum fun j _ => ih j u ⟨hu.1,hu.2.trans ht.2⟩
           _ = (∑ k ∈ range N, coeff (a*u) k*counts adj seed (k+1) i) +
               (adj i).card*(coeff (a*d*u) N*cap) := by
                 rw [sum_add_distrib,sum_comm]
                 simp only [counts,advance,mul_sum,sum_const,nsmul_eq_mul]
           _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right (deg i) (by unfold coeff; positivity)) _
    have cf : Continuous (fun u : ℝ => advance adj (fun j => f j u) i) := by
      unfold advance
      exact continuous_finset_sum _ (fun j _ => cont j)
    have cp : Continuous p := by unfold p coeff; fun_prop
    have compare := intervalIntegral.integral_mono_on ht.1 (cf.intervalIntegrable (μ := volume) 0 t) (cp.intervalIntegrable (μ := volume) 0 t) cap'
    refine (ineq i t ht).trans ((add_le_add_left (mul_le_mul_of_nonneg_left compare ha) _).trans_eq ?_)
    have hp1 : Continuous (fun u : ℝ => ∑ k ∈ range N, coeff (a*u) k * counts adj seed (k+1) i) := by
      unfold coeff; fun_prop
    have hp2 : Continuous (fun u : ℝ => d*(coeff (a*d*u) N*cap)) := by unfold coeff; fun_prop
    unfold p
    rw [intervalIntegral.integral_add (hp1.intervalIntegrable (μ := volume) 0 t) (hp2.intervalIntegrable (μ := volume) 0 t),
      intervalIntegral.integral_finset_sum (fun k _ => (by unfold coeff; fun_prop :
        Continuous (fun u : ℝ => coeff (a*u) k*counts adj seed (k+1) i)).intervalIntegrable (μ := volume) 0 t)]
    simp_rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
    rw [mul_add,mul_sum]
    have row (k : ℕ) :
        a*((∫ u in (0:ℝ)..t, coeff (a*u) k)*counts adj seed (k+1) i) =
        coeff (a*t) (k+1)*counts adj seed (k+1) i := by
      rw [← mul_assoc,next k a t]
    simp_rw [row]
    rw [sum_range_succ',intervalIntegral.integral_mul_const,← mul_assoc a d,← mul_assoc (a*d),next N (a*d) t]
    simp [counts,coeff,pow_zero,add_assoc,add_comm,add_left_comm]

/-- A factorial tail follows from the local commutator inequality and
absence of paths shorter than r. The constants contain only a bound on the
neighbor count and the coefficient of the time integral. -/
theorem factorial_boundary (adj : X → Finset X) (hit : X → Prop) (seed : X → ℝ) (f : X → ℝ → ℝ)
    {T a d K cap μ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hc : 0 ≤ cap) (hμ : 0 ≤ μ) (deg : ∀ i, (adj i).card ≤ d)
    (support : ∀ i, ¬hit i → seed i=0) (hseed : ∀ i, 0 ≤ seed i ∧ seed i ≤ K)
    (cont : ∀ i, Continuous (f i))
    (normCap : ∀ i t, t ∈ Set.Icc 0 T → f i t ≤ cap)
    (ineq : ∀ i t, t ∈ Set.Icc 0 T →
      f i t ≤ seed i + a*(∫ s in (0:ℝ)..t, advance adj (fun j => f j s) i))
    (i : X) (r : ℕ) (distance : ∀ k < r, ¬reaches adj hit k i) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    f i t ≤ K * Real.exp (-μ*(r:ℝ)) * Real.exp (a*d*t*Real.exp μ) := by
  have ht0 := ht.1
  let tail (n : ℕ) := if r ≤ n then coeff (a*d*t) n else 0
  have powers : (fun k => coeff (a*d*t) k) = fun k => coeff (a*t) k*d^k := by
    funext k
    unfold coeff
    rw [show a*d*t=(a*t)*d by ring,mul_pow]
    ring
  have expSum : HasSum (fun k => coeff (a*d*t) k) (Real.exp (a*d*t)) := by
    simpa only [coeff,Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ℝ (a*d*t)
  have hs : Summable tail := Summable.of_nonneg_of_le
    (fun k => by dsimp [tail]; split_ifs
                 · unfold coeff; positivity
                 · exact le_rfl)
    (fun k => by dsimp [tail]; split_ifs
                 · exact le_rfl
                 · unfold coeff; positivity)
    expSum.summable
  have b (k : ℕ) : coeff (a*t) k*counts adj seed k i ≤ K*tail k := by
    dsimp [tail]
    split_ifs with ho
    · rw [congrFun powers k]
      exact (mul_le_mul_of_nonneg_left (counts_bounds adj seed hd hK deg hseed k i).2
        (by unfold coeff; positivity)).trans_eq (by ring)
    · rw [counts_vanish adj hit seed support k i (distance k (Nat.lt_of_not_ge ho)),mul_zero,mul_zero]
  have bound (N : ℕ) : f i t ≤ K*(∑ k ∈ range N, tail k) + coeff (a*d*t) N*cap := by
    apply (volterra_iterate adj seed f ha hd hc deg cont normCap ineq N i t ht).trans
    rw [mul_sum]
    exact add_le_add_right (sum_le_sum (fun k _ => b k)) _
  have lim := ((hs.hasSum.tendsto_sum_nat).const_mul K).add
    (expSum.summable.tendsto_atTop_zero.mul_const cap)
  have le := le_of_tendsto_of_tendsto tendsto_const_nhds lim (Eventually.of_forall bound)
  simp only [zero_mul,add_zero] at le
  exact le.trans ((mul_le_mul_of_nonneg_left (PacketClock.path_tail (by positivity : 0 ≤ a*d*t) hμ r) hK).trans_eq
    (by ring))

section Circuit
open Matrix MemoryProofs.Thermal
open scoped Matrix.L2OpNorm
variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K] [DecidableEq K]

/-- Uniform control on the omitted commutators, along the restricted path
and in the order in which the gates are actually applied. -/
def omittedBound (R : Finset S) (bound : ℝ) :
    List (PacketSupport.Gate S K) → PacketSupport.Op S K → Prop
  | [],_ => True
  | g::gs,A => if g.patch ⊆ R then omittedBound R bound gs (PacketSupport.action g A)
      else ‖A*g.H-g.H*A‖ ≤ bound ∧ omittedBound R bound gs A

theorem integrated_boundary (R : Finset S) (gs : List (PacketSupport.Gate S K))
    (A : PacketSupport.Op S K) {c : ℝ} (hc : 0 ≤ c)
    (bound : omittedBound R c gs A) :
    PacketSupport.omittedCost R gs A ≤ (gs.map (fun g => g.time)).sum*c := by
  induction gs generalizing A with
  | nil => simp [PacketSupport.omittedCost]
  | cons g gs ih =>
    by_cases h : g.patch ⊆ R
    · simp only [omittedBound,if_pos h] at bound
      simp only [PacketSupport.omittedCost,if_pos h,List.map_cons,List.sum_cons,add_mul]
      exact (ih _ bound).trans (le_add_of_nonneg_left (mul_nonneg g.duration hc))
    · simp only [omittedBound,if_neg h] at bound
      simp only [PacketSupport.omittedCost,if_neg h,List.map_cons,List.sum_cons,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left bound.1 g.duration) (ih _ bound.2)

theorem norm_truncation (R : Finset S) (gs : List (PacketSupport.Gate S K))
    (A : PacketSupport.Op S K) {c : ℝ} (hc : 0 ≤ c) (bound : omittedBound R c gs A) :
    ‖PacketSupport.applyGates gs A-PacketSupport.applyGates (PacketSupport.restrictCircuit gs R) A‖ ≤
      (gs.map (fun g => g.time)).sum*c := by
  have h := PacketSupport.truncate_error gs A A R
  rw [sub_self,norm_zero,zero_add] at h
  exact h.trans (integrated_boundary R gs A hc bound)

end Circuit
end
end MemoryProofs.PacketBoundaryPaths

import MemoryProofs.PacketBoundaryPaths

namespace MemoryProofs.PacketLayerBoundary
open Finset Filter MemoryProofs.MomentEstimates MemoryProofs.PacketBoundaryPaths
open scoped BigOperators Topology
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Bound the total mass at the next path length by the maximum incoming
incidence. This counts all terminal sites without a factor of the volume. -/
theorem advance_total (adj : X → Finset X) (z : X → ℝ) {d : ℝ}
    (incoming : ∀ j, ((univ.filter fun i => j ∈ adj i).card : ℝ) ≤ d)
    (hz : ∀ j, 0 ≤ z j) :
    (∑ i, advance adj z i) ≤ d*∑ j, z j := by
  classical
  calc
    _ = ∑ i : X, ∑ j : X, if j ∈ adj i then z j else 0 := by
      apply sum_congr rfl
      intro i _
      have h : (univ.filter fun j => j ∈ adj i) = adj i := by ext j; simp
      rw [←sum_filter,h]
      rfl
    _ = ∑ j : X, ((univ.filter fun i => j ∈ adj i).card : ℝ)*z j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [←sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (incoming j) (hz j)

omit [Fintype X] [DecidableEq X] in
theorem counts_nonneg (adj : X → Finset X) (seed : X → ℝ)
    (hseed : ∀ i, 0 ≤ seed i) : ∀ n i, 0 ≤ counts adj seed n i
  | 0,i => hseed i
  | n+1,_i => sum_nonneg fun j _ => counts_nonneg adj seed hseed n j

theorem counts_total (adj : X → Finset X) (seed : X → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (incoming : ∀ j, ((univ.filter fun i => j ∈ adj i).card : ℝ) ≤ d)
    (hseed : ∀ i, 0 ≤ seed i) (n : ℕ) :
    (∑ i, counts adj seed n i) ≤ (∑ i, seed i)*d^n := by
  induction n with
  | zero => simp [counts]
  | succ n ih =>
    exact ((advance_total adj _ incoming (counts_nonneg adj seed hseed n)).trans
      (mul_le_mul_of_nonneg_left ih hd)).trans_eq (by rw [pow_succ]; ring)

/-- The sum on an arbitrary set of distant endpoints has the same path
tail with prefactor equal to the total seed mass. -/
theorem layer_factorial (adj : X → Finset X) (hit : X → Prop) (seed : X → ℝ)
    (f : X → ℝ → ℝ) (ends : Finset X) {T a d cap : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : 0 ≤ cap)
    (outgoing : ∀ i, (adj i).card ≤ d)
    (incoming : ∀ j, ((univ.filter fun i => j ∈ adj i).card : ℝ) ≤ d)
    (support : ∀ i, ¬hit i → seed i=0) (hseed : ∀ i, 0 ≤ seed i)
    (cont : ∀ i, Continuous (f i))
    (normCap : ∀ i t, t ∈ Set.Icc 0 T → f i t ≤ cap)
    (ineq : ∀ i t, t ∈ Set.Icc 0 T →
       f i t ≤ seed i + a*(∫ s in (0:ℝ)..t, advance adj (fun j => f j s) i))
    (r : ℕ) (distance : ∀ i ∈ ends, ∀ k < r, ¬reaches adj hit k i)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∑ i ∈ ends, f i t) ≤ (∑ i, seed i) * ∑' k : ℕ, if r ≤ k then coeff (a*d*t) k else 0 := by
  classical
  have ht0 := ht.1
  let mass := ∑ i, seed i
  let tail (n : ℕ) := if r ≤ n then coeff (a*d*t) n else 0
  have expSum : HasSum (fun k => coeff (a*d*t) k) (Real.exp (a*d*t)) := by
    simpa only [coeff,Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ℝ (a*d*t)
  have hs : Summable tail := Summable.of_nonneg_of_le
    (fun k => by
      dsimp [tail]; split_ifs
      · unfold coeff; positivity
      · exact le_rfl)
    (fun k => by
      dsimp [tail]; split_ifs
      · exact le_rfl
      · unfold coeff; positivity) expSum.summable
  have order (k : ℕ) :
      coeff (a*t) k*(∑ i ∈ ends, counts adj seed k i) ≤ mass*tail k := by
    dsimp [tail]
    split_ifs with hk
    · have bound := (sum_le_sum_of_subset_of_nonneg (subset_univ ends)
          fun i _ _ => counts_nonneg adj seed hseed k i).trans (counts_total adj seed hd incoming hseed k)
      refine (mul_le_mul_of_nonneg_left bound (by unfold coeff; positivity)).trans_eq ?_
      unfold coeff
      rw [show a*d*t=(a*t)*d by ring,mul_pow]
      ring
    · rw [sum_eq_zero (fun i hi => counts_vanish adj hit seed support k i
            (distance i hi k (Nat.lt_of_not_ge hk))),mul_zero,mul_zero]
  have bound (N : ℕ) : (∑ i ∈ ends, f i t) ≤
      mass*(∑ k ∈ range N, tail k) + (coeff (a*d*t) N)*(ends.card*cap) := by
    refine (sum_le_sum (fun i _ => volterra_iterate adj seed f ha hd hc outgoing cont normCap ineq N i t ht)).trans ?_
    rw [sum_add_distrib,sum_comm]
    simp only [← mul_sum,sum_const,nsmul_eq_mul]
    exact add_le_add ((sum_le_sum (fun k _ => order k)).trans_eq (mul_sum _ _ _).symm) (le_of_eq (by ring))
  have lim := ((hs.hasSum.tendsto_sum_nat).const_mul mass).add
    (expSum.summable.tendsto_atTop_zero.mul_const (ends.card*cap))
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds lim (Eventually.of_forall bound)
  simp only [zero_mul,add_zero] at h
  exact h

/-- Exponential tilt of the layer-wide factorial tail. -/
theorem layer_boundary (adj : X → Finset X) (hit : X → Prop) (seed : X → ℝ)
    (f : X → ℝ → ℝ) (ends : Finset X) {T a d cap μ : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : 0 ≤ cap) (hμ : 0 ≤ μ)
    (outgoing : ∀ i, (adj i).card ≤ d)
    (incoming : ∀ j, ((univ.filter fun i => j ∈ adj i).card : ℝ) ≤ d)
    (support : ∀ i, ¬hit i → seed i=0) (hseed : ∀ i, 0 ≤ seed i)
    (cont : ∀ i, Continuous (f i))
    (normCap : ∀ i t, t ∈ Set.Icc 0 T → f i t ≤ cap)
    (ineq : ∀ i t, t ∈ Set.Icc 0 T →
       f i t ≤ seed i + a*(∫ s in (0:ℝ)..t, advance adj (fun j => f j s) i))
    (r : ℕ) (distance : ∀ i ∈ ends, ∀ k < r, ¬reaches adj hit k i)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∑ i ∈ ends, f i t) ≤ (∑ i, seed i) * Real.exp (-μ*(r:ℝ)) *
      Real.exp (a*d*t*Real.exp μ) := by
  have h := layer_factorial adj hit seed f ends ha hd hc outgoing incoming support hseed cont normCap ineq r distance ht
  have ht0 := ht.1
  have hm : 0 ≤ ∑ i, seed i := sum_nonneg fun i _ => hseed i
  exact h.trans ((mul_le_mul_of_nonneg_left (MemoryProofs.PacketClock.path_tail
      (by positivity : 0 ≤ a*d*t) hμ r) hm).trans_eq (by ring))

/-- Integrated boundary cost at fixed layer time. Only the seed mass,
the incoming and outgoing degrees, and the elapsed time enter the bound. -/
theorem layer_integral (adj : X → Finset X) (hit : X → Prop) (seed : X → ℝ)
    (f : X → ℝ → ℝ) (ends : Finset X) {T a d cap μ : ℝ}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : 0 ≤ cap) (hμ : 0 ≤ μ)
    (outgoing : ∀ i, (adj i).card ≤ d)
    (incoming : ∀ j, ((univ.filter fun i => j ∈ adj i).card : ℝ) ≤ d)
    (support : ∀ i, ¬hit i → seed i=0) (hseed : ∀ i, 0 ≤ seed i)
    (cont : ∀ i, Continuous (f i))
    (normCap : ∀ i t, t ∈ Set.Icc 0 T → f i t ≤ cap)
    (ineq : ∀ i t, t ∈ Set.Icc 0 T →
       f i t ≤ seed i + a*(∫ s in (0:ℝ)..t, advance adj (fun j => f j s) i))
    (r : ℕ) (distance : ∀ i ∈ ends, ∀ k < r, ¬reaches adj hit k i) :
    (∫ t in (0:ℝ)..T, ∑ i ∈ ends, f i t) ≤
      T*((∑ i, seed i) * Real.exp (-μ*(r:ℝ)) * Real.exp (a*d*T*Real.exp μ)) := by
  let B := (∑ i, seed i) * Real.exp (-μ*(r:ℝ)) * Real.exp (a*d*T*Real.exp μ)
  have cf : Continuous (fun t => ∑ i ∈ ends, f i t) :=
    continuous_finset_sum _ (fun i _ => cont i)
  have compare (t : ℝ) (ht : t ∈ Set.Icc 0 T) : (∑ i ∈ ends, f i t) ≤ B := by
    refine (layer_boundary adj hit seed f ends ha hd hc hμ outgoing incoming support hseed cont
      normCap ineq r distance ht).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg (sum_nonneg fun i _ => hseed i) (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg ha hd)) (by positivity)
  have h := intervalIntegral.integral_mono_on hT (cf.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 T) compare
  simpa [B,mul_assoc,mul_comm,mul_left_comm] using h

end
end MemoryProofs.PacketLayerBoundary

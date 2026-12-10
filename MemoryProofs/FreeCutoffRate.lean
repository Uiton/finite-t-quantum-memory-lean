import MemoryProofs.FreeCutoffRatio

namespace MemoryProofs.FreeCutoffRate
open Finset Filter MemoryProofs.GridBath MemoryProofs.SpectralQuadrature
open scoped Topology BigOperators
noncomputable section

def retained (u : ℝ) (n : ℕ) := ∏ i ∈ range n, (1-u^(i+1))

private theorem factor {u : ℝ} (hu : 0≤u) (hl : u≤1) (i : ℕ) : 0≤1-u^(i+1) ∧ 1-u^(i+1)≤1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ hu hl),sub_le_self _ (pow_nonneg hu _)⟩

theorem retained_bounds {u : ℝ} (hu : 0≤u) (hl : u<1) (n : ℕ) :
    0≤retained u n ∧ retained u n≤1 ∧ 1-retained u n≤u/(1-u) := by
  have nonneg (t : ℕ) : 0≤retained u t := prod_nonneg (fun i _ => (factor hu hl.le i).1)
  have leone (t : ℕ) : retained u t≤1 := prod_le_one (fun i _ => (factor hu hl.le i).1) (fun i _ => (factor hu hl.le i).2)
  refine ⟨nonneg n,leone n,?_⟩
  have unionBound (t : ℕ) : 1-retained u t≤∑ i ∈ range t, u^(i+1) := by
    induction t with
    | zero => simp [retained]
    | succ t ih =>
      rw [retained,prod_range_succ,sum_range_succ]
      change 1-retained u t*(1-u^(t+1))≤_
      nlinarith [mul_le_mul_of_nonneg_right (leone t) (pow_nonneg hu (t+1))]
  apply (unionBound n).trans
  simp only [pow_succ,← sum_mul]
  have s := hasSum_geometric_of_lt_one hu hl
  exact (mul_le_mul_of_nonneg_right (sum_le_hasSum (range n) (fun i _ => pow_nonneg hu i) s) hu).trans_eq (by ring)

theorem first_mode {u : ℝ} (hu : 0≤u) (hl : u<1) {n : ℕ} (hn : 0<n) : retained u n≤1-u := by
  rw [retained,← mul_prod_erase (range n) _ (mem_range.mpr hn)]
  simp only [zero_add,pow_one]
  have rest : ∏ i ∈ (range n).erase 0, (1-u^(i+1))≤1 :=
    prod_le_one (fun i _ => (factor hu hl.le i).1) (fun i _ => (factor hu hl.le i).2)
  simpa using mul_le_mul_of_nonneg_left rest (sub_nonneg.mpr hl.le)

/-- The first mesh frequency equals the reciprocal denominator m+1. -/
theorem scaled_product (J : Type*) [Fintype J] [DecidableEq J] {β : ℝ} (hb : 0<β) (m k : ℕ) :
    CleanPetz.correction J β m k=(retained (Real.exp (-(β*((k:ℝ)/(m+1))))) (m*(m+1))^Fintype.card J)⁻¹ := by
  rw [FreeCutoffRatio.product_formula J hb]
  congr 2
  rw [retained,← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl; intro j _
  congr 1
  simp only [boltz,freq,point,← Real.exp_nat_mul]
  apply congrArg Real.exp
  push_cast
  ring

/-- For any fixed nonempty finite bank on the manuscript grid, the old
free partition correction tends to one exactly when occupations grow faster
than the reciprocal infrared frequency. The mesh and box are positive here. -/
theorem criterion (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J] {β : ℝ} (hb : 0<β) (m k : ℕ → ℕ) :
    Tendsto (fun i => CleanPetz.correction J β (m i+1) (k i+1)) atTop (𝓝 1) ↔
    Tendsto (fun i => ((k i:ℝ)+1)/((m i:ℝ)+2)) atTop atTop := by
  let g (i : ℕ) := ((k i:ℝ)+1)/((m i:ℝ)+2)
  let u (i : ℕ) := Real.exp (-(β*g i))
  let n (i : ℕ) := (m i+1)*((m i+1)+1)
  let f (i : ℕ) := retained (u i) (n i)
  have hu (i) : 0<u i := Real.exp_pos _
  have hl (i) : u i<1 := by unfold u g; apply Real.exp_lt_one_iff.mpr; apply neg_lt_zero.mpr; positivity
  have hbnd i := retained_bounds (hu i).le (hl i) (n i)
  have eq (i) : CleanPetz.correction J β (m i+1) (k i+1)=(f i^Fintype.card J)⁻¹ := by
    rw [scaled_product J hb]; simp only [f,u,n,g,Nat.cast_add,Nat.cast_one]; ring_nf
  simp_rw [eq]
  change _ ↔ Tendsto g atTop atTop
  constructor
  · intro h
    have p : Tendsto (fun i => f i^Fintype.card J) atTop (𝓝 1) := by simpa only [inv_inv,inv_one] using h.inv₀ (by norm_num : (1:ℝ)≠0)
    have major (i) : f i^Fintype.card J≤1-u i := by
      have a := pow_le_pow_of_le_one (hbnd i).1 (hbnd i).2.1 (Fintype.card_pos (α := J))
      rw [pow_one] at a
      exact a.trans (first_mode (hu i).le (hl i) (by dsimp [n]; positivity))
    have small : Tendsto u atTop (𝓝 0) := by
      have upper := (tendsto_const_nhds (x := (1:ℝ))).sub p
      rw [sub_self] at upper
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper (Eventually.of_forall fun i => (hu i).le)
        (Eventually.of_forall fun i => by linarith [major i])
    apply tendsto_atTop.mpr; intro b
    filter_upwards [small.eventually (gt_mem_nhds (Real.exp_pos (-(β*b))))] with i hi
    have lt := Real.exp_lt_exp.mp hi
    nlinarith
  · intro h
    have small : Tendsto u atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos hb).mpr h)
    have tail := small.div ((tendsto_const_nhds (x := (1:ℝ))).sub small) (by norm_num)
    simp only [sub_zero,zero_div] at tail
    have low := (tendsto_const_nhds (x := (1:ℝ))).sub tail
    simp only [sub_zero] at low
    have close : Tendsto f atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
      (Eventually.of_forall fun i => by
        change 1-u i/(1-u i)≤retained (u i) (n i)
        linarith [(hbnd i).2.2]) (Eventually.of_forall fun i => (hbnd i).2.1)
    simpa only [one_pow,inv_one] using (close.pow (Fintype.card J)).inv₀ (by simp)

end
end MemoryProofs.FreeCutoffRate

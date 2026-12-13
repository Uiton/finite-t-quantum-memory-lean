import MemoryProofs.BathFrames
import MemoryProofs.JointBank
import MemoryProofs.NormalizedSeries

namespace MemoryProofs.PulseBath
open Finset MeasureTheory Filter MemoryProofs.Modes MemoryProofs.JointBank
open MemoryProofs.TensorReservoir MemoryProofs.BranchExpansion MemoryProofs.PhysicalBank
open MemoryProofs.SpectralQuadrature MemoryProofs.ThermalSpectrum
open scoped Topology BigOperators
noncomputable section

/-- The imaginary-time coordinates are those obtained after moving the reverse
heat factor to the left. The real-time phase on each branch is unrestricted. -/
inductive Slot where
  | forward (y phase : ℝ)
  | firstReal (phase : ℝ)
  | reverse (y phase : ℝ)
  | lastReal (phase : ℝ)

def Slot.time (r : ℝ) : Slot → ℂ
  | .forward y t => ⟨y-r,t⟩
  | .firstReal t => ⟨-r,t⟩
  | .reverse y t => ⟨-y,t⟩
  | .lastReal t => ⟨0,t⟩

def Slot.valid (β r : ℝ) : Slot → Prop
  | .forward y _ => 0 ≤ y ∧ y ≤ β+r
  | .reverse y _ => 0 ≤ y ∧ y ≤ r
  | _ => True

private theorem in_strip {β r : ℝ} (hr : 0 ≤ r) (hβ : r ≤ β) (s : Slot)
    (ok : s.valid β r) : -r ≤ (s.time r).re ∧ (s.time r).re ≤ β := by
  cases s <;> simp only [Slot.time,Slot.valid] at * <;> constructor <;> linarith

variable {J : Type*} [Fintype J] [DecidableEq J]
variable (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]

structure Spectrum (β v : ℝ) : Prop where
  beta : 0 < β
  variance : 0 ≤ v
  positive : ∀ j, ∀ᵐ ω ∂μ j, 0 < ω
  integrable : ∀ j, Integrable (fun ω => Real.exp ((2*β)*ω)) (μ j)
  mass : ∀ j, (∫ ω, Real.exp ((2*β)*ω) ∂μ j) ≤ v

def slots {n : ℕ} (r : ℝ) (w : Fin n → J) (s : Fin n → Slot) :=
  List.ofFn fun i => (w i,(s i).time r)

def sample (β r : ℝ) (m k : ℕ) {n : ℕ} (w : Fin n → J) (s : Fin n → Slot) :=
  let B := heat (free J m k) (-(β:ℂ))
  (B * product μ β m k (slots r w s)).trace / B.trace

omit [Fintype J] in
private theorem pair_separation {β r : ℝ} (hr : 0 ≤ r) (hβ : r ≤ β) {n : ℕ}
    (w : Fin n → J) (s : Fin n → Slot) (ok : ∀ i, (s i).valid β r)
    (j : J) (i l : Fin (letters (slots r w s) j).length) :
    let t := times id (slots r w s) j;
    -(2*β) ≤ (t i-t l).re ∧ (t i-t l).re ≤ 2*β := by
  have bounds (a : Fin (letters (slots r w s) j).length) :
      -r ≤ ((letters (slots r w s) j).get a).2.re ∧ ((letters (slots r w s) j).get a).2.re ≤ β := by
    obtain ⟨h,he⟩ := List.mem_ofFn.mp (List.mem_of_mem_filter (List.get_mem _ a))
    change (w h,(s h).time r) = _ at he
    rw [← he]; exact in_strip hr hβ _ (ok h)
  change -(2*β) ≤ ((letters (slots r w s) j).get i).2.re - ((letters (slots r w s) j).get l).2.re ∧ _
  change _ ∧ ((letters (slots r w s) j).get i).2.re - ((letters (slots r w s) j).get l).2.re ≤ 2*β
  constructor <;> linarith [(bounds i).1,(bounds i).2,(bounds l).1,(bounds l).2]

/-- Each product uses the partition function of the same finite bath box. -/
theorem finite_word {β r v : ℝ} (spec : Spectrum μ β v) (hr : 0 ≤ r) (hβ : r ≤ β)
    (j₀ : J) (m : ℕ) {k : ℕ} (hk : 0 < k) {n : ℕ}
    (w : Fin n → J) (s : Fin n → Slot) (ok : ∀ i, (s i).valid β r) :
    ‖sample μ β r m k w s‖ ≤ Wick.word (Wick.equalLabel v) n w := by
  unfold sample; rw [normalized]
  apply normalized_bound μ spec.beta spec.variance m hk (j₀,0) 0 n (fun i => (w i,(s i).time r))
  intro j i l _
  obtain ⟨lo,hi⟩ := pair_separation hr hβ w s ok j i l
  exact (Complex.re_le_norm _).trans ((mesh_reverse_bound (μ j) β (2*β) _ (by linarith [spec.beta])
    (by simpa [slots,listWord] using lo) (by simpa [slots,listWord] using hi)
    (spec.positive j) (spec.integrable j) m).trans (spec.mass j))

theorem joint_cutoffs {β r v : ℝ} (spec : Spectrum μ β v) (hr : 0 ≤ r) (hβ : r ≤ β) {n : ℕ}
    (w : Fin n → J) (s : Fin n → Slot) (ok : ∀ i, (s i).valid β r)
    (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => sample μ β r (m i) (k i) w s) atTop
      (𝓝 (WickLists.eval (ContourLimit.independent (kernel μ β id)) (slots r w s))) := by
  simp only [sample,normalized]
  apply JointBank.physical μ spec.beta spec.positive _ _ m k hm hk
  intro j i l _
  obtain ⟨lo,hi⟩ := pair_separation hr hβ w s ok j i l
  exact Or.inr ⟨2*β,by linarith [spec.beta],lo,hi,spec.integrable j⟩

/-- Sum absolute physical bath words over field labels, ordered times and all
orders. The probability measure is the normalized ordered-volume measure;
x carries the total integrated activity. The spin test may depend on labels. -/
theorem all_orders {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
    {β r v K x : ℝ} (spec : Spectrum μ β v) (hr : 0 ≤ r) (hβ : r ≤ β)
    (hx : 0 ≤ x) (j₀ : J) (m : ℕ) {k : ℕ} (hk : 0 < k)
    (s : (n : ℕ) → Ω n → (Fin n → J) → Fin n → Slot)
    (ok : ∀ n t w i, (s n t w i).valid β r)
    (spin : (n : ℕ) → Ω n → (Fin n → J) → ℂ) (bound : ∀ n t w, ‖spin n t w‖ ≤ K) :
    let term := fun n => MomentEstimates.coeff x n *
      ∫ t, ∑ w : Fin n → J, ‖spin n t w * sample μ β r m k w (s n t w)‖ ∂ν n
    Summable term ∧ (∑' n, term n) ≤ K * Real.exp (Fintype.card J*v*x^2/2) := by
  let integral := fun n => ∫ t, ∑ w : Fin n → J, ‖spin n t w * sample μ β r m k w (s n t w)‖ ∂ν n
  have point (n : ℕ) (t : Ω n) : (∑ w : Fin n → J, ‖spin n t w * sample μ β r m k w (s n t w)‖) ≤
      K * Wick.moment (Fintype.card J*v) n := by
    rw [← Wick.label_sum J v,Finset.mul_sum]
    apply sum_le_sum; intro w _
    rw [norm_mul]
    exact mul_le_mul (bound n t w) (finite_word μ spec hr hβ j₀ m hk w _ (ok n t w))
      (norm_nonneg _) ((norm_nonneg _).trans (bound n t w))
  have cap (n : ℕ) : integral n ≤ K * Wick.moment (Fintype.card J*v) n := by
    have h := norm_integral_le_of_norm_le_const (μ := ν n)
      (f := fun t => ∑ w : Fin n → J, ‖spin n t w * sample μ β r m k w (s n t w)‖)
      (C := K * Wick.moment (Fintype.card J*v) n) (ae_of_all _ (fun t => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))] using point n t))
    exact (le_abs_self (integral n)).trans (by simpa only [integral,Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using h)
  have nonneg (n : ℕ) : 0 ≤ MomentEstimates.coeff x n := by unfold MomentEstimates.coeff; positivity
  have pos (n : ℕ) : 0 ≤ MomentEstimates.coeff x n * integral n := mul_nonneg (nonneg n)
    (integral_nonneg (fun _ => sum_nonneg (fun _ _ => norm_nonneg _)))
  have maj (n : ℕ) := mul_le_mul_of_nonneg_left (cap n) (nonneg n)
  have major (n : ℕ) : MomentEstimates.coeff x n * integral n ≤
      K * (x^n/(n.factorial : ℝ) * Wick.moment (Fintype.card J*v) n) := by
    simpa [MomentEstimates.coeff,mul_left_comm] using maj n
  have hs := (Wick.gaussian_sum (Fintype.card J*v) x).mul_left K
  have ht := Summable.of_nonneg_of_le pos major hs.summable
  exact ⟨ht,(ht.tsum_le_tsum major hs.summable).trans_eq hs.tsum_eq⟩

omit [∀ j, IsFiniteMeasure (μ j)] in
/-- Cycle one physical real-time field power from the end of the trace to the
start. Its imaginary coordinate is then β, ahead of every forward insertion. -/
theorem pinned_cycle (β : ℝ) (m k : ℕ) (j : J) (z : ℂ) (p : ℕ)
    (W : Thermal.Mat (Config J m (k+1))) :
    let H := free J m (k+1)
    let B := insertion μ β m (k+1) j
    (heat H (-(β:ℂ)) * W * (B z)^p).trace =
      (heat H (-(β:ℂ)) * (B ((β:ℂ)+z))^p * W).trace := by
  dsimp only
  let H := free J m (k+1)
  let B := insertion μ β m (k+1) j
  let D := heat H (-(β:ℂ))
  have step : D * B ((β:ℂ)+z) = B z * D := by
    change heat H (-(β:ℂ)) * _ = _
    have rotate : heat H (β:ℂ)*B z*D = B ((β:ℂ)+z) := BathFrames.translate_field μ β (m,k) j (β:ℂ) z
    rw [← rotate]
    change heat H (-(β:ℂ)) * (heat H (β:ℂ) * B z * D) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,BathFrames.heat_add,neg_add_cancel,
      BathFrames.heat_zero,Matrix.one_mul]
  have powers (n : ℕ) : D * (B ((β:ℂ)+z))^n = (B z)^n * D := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,step,← Matrix.mul_assoc]
  change (D * W * (B z)^p).trace = (D * (B ((β:ℂ)+z))^p * W).trace
  rw [Matrix.trace_mul_comm (D*W),powers,Matrix.mul_assoc]

/-- A finite forward strip with p physical field insertions, bounded using
only forward thermal variance. Real-time phases are unrestricted. -/
theorem pinned_forward {β v : ℝ} (hb : 0 < β) (hv : 0 ≤ v) (mass : ∀ j, (μ j).real Set.univ ≤ v)
    (m k : ℕ) (j₀ : J) (phase : ℝ) (p n : ℕ) (w : Fin n → J) (s : Fin n → ℂ)
    (range : ∀ i, (s i).re ∈ Set.Icc 0 β) (ordered : Antitone (fun i => (s i).re)) :
    let H := free J m (k+1)
    let D := heat H (-(β:ℂ))
    let W := product μ β m (k+1) (List.ofFn (fun i => (w i,s i)))
    ‖(D * W * (insertion μ β m (k+1) j₀ ⟨0,phase⟩)^p).trace / D.trace‖ ≤
      PinnedWick.pinned (Wick.equalLabel v) j₀ p n w := by
  dsimp only
  let pin : J × ℂ := (j₀,(β:ℂ)+(⟨0,phase⟩:ℂ))
  let u := fun i => (w i,s i)
  let z := listWord pin p n u
  have front : pin.2.re = β := by simp [pin]
  rw [pinned_cycle]
  have split : product μ β m (k+1) z =
      (insertion μ β m (k+1) j₀ ((β:ℂ)+⟨0,phase⟩))^p *
      product μ β m (k+1) (List.ofFn u) := by simp [z,listWord,product,pin]
  rw [Matrix.mul_assoc,← split,normalized]
  apply normalized_bound μ hb hv m (Nat.succ_pos k) pin p n u
  intro j i l il
  have tail (b : J × ℂ) (h : b ∈ List.ofFn u) : b.2.re ∈ Set.Icc 0 β := by
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp h; exact range t
  have ran (b : J × ℂ) (h : b ∈ z) : b.2.re ∈ Set.Icc 0 β := by
    rcases List.mem_append.mp h with h'|h'
    · have : b=pin := (List.mem_replicate.mp h').2
      rw [this,front]; exact ⟨hb.le,le_rfl⟩
    · exact tail b h'
  have sorted : z.Pairwise (fun (a b : J × ℂ) => b.2.re ≤ a.2.re) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),List.pairwise_ofFn.mpr (fun a b h => ordered h.le),?_⟩
    intro a ha b h
    rw [(List.mem_replicate.mp ha).2,front]; exact (tail b h).2
  have filtered : (letters z j).Pairwise (fun (a b : J × ℂ) => b.2.re ≤ a.2.re) := sorted.filter _
  have bounds (a : Fin (letters z j).length) := ran _ (List.mem_of_mem_filter (List.get_mem _ a))
  have ord := List.pairwise_iff_get.mp filtered i l il
  apply (Complex.re_le_norm _).trans
  apply (mesh_forward_bound (μ j) β _ _ _ m).trans (mass j)
  · exact sub_nonneg.mpr ord
  · change ((letters z j).get i).2.re - ((letters z j).get l).2.re ≤ β
    linarith [(bounds i).2,(bounds l).1]

end
end MemoryProofs.PulseBath

import MemoryProofs.PacketDensityChoice
import MemoryProofs.PacketUniformRounds

namespace MemoryProofs.PacketFixedSchedule

open Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The packet count uses the comparison time of the clock and the
squared collision angle. There is no volume or depth parameter. -/
def packetCount (t₀ α : ℝ) : ℕ := ⌈t₀/α^2⌉₊

/-- Rounding the comparison time incurs at most one quadratic
collision step, and consumes a positive finite number of packets. -/
theorem fixed_packet_count (t₀ α : ℝ) (tpos : 0<t₀) (apos : 0<α) :
    let L := packetCount t₀ α
    0<L ∧ t₀≤(L:ℝ)*α^2 ∧ (L:ℝ)*α^2<t₀+α^2 := by
  intro L
  have sq : 0<α^2 := pow_pos apos 2
  have p : 0<t₀/α^2 := div_pos tpos sq
  have count : 1≤L := Nat.one_le_ceil_iff.mpr p
  have lo : t₀≤(L:ℝ)*α^2 := (div_le_iff₀ sq).mp (Nat.le_ceil _)
  have hi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one p.le) sq
  rw [add_mul,div_mul_cancel₀ _ sq.ne',one_mul] at hi
  exact ⟨count,lo,hi⟩

/-- The exact summed cubic and quartic one-packet remainders and the
clock rounding contribute only a fixed O(α) density cost. -/
theorem fixed_remainder_budget (t₀ α : ℝ) (tpos : 0<t₀) (apos : 0<α)
    (angle : α≤1) :
    let L := packetCount t₀ α
    (L:ℝ)*(α^3+α^4)≤2*(t₀+1)*α ∧
      0≤(L:ℝ)*α^2-t₀ ∧ (L:ℝ)*α^2-t₀≤α := by
  intro L
  obtain ⟨_,lo,hi⟩ := fixed_packet_count t₀ α tpos apos
  change t₀≤(L:ℝ)*α^2 at lo
  change (L:ℝ)*α^2<t₀+α^2 at hi
  have sq : α^2≤α := by nlinarith [mul_nonneg apos.le (sub_nonneg.mpr angle)]
  have step : (L:ℝ)*α^2≤t₀+1 := by linarith
  have left : 0≤(L:ℝ)*α^2 := by positivity
  refine ⟨?_,sub_nonneg.mpr lo,by linarith⟩
  calc
    (L:ℝ)*(α^3+α^4) = ((L:ℝ)*α^2)*(α+α^2) := by ring
    _≤(t₀+1)*(2*α) :=
      mul_le_mul step (by linarith) (by positivity) (by positivity)
    _=2*(t₀+1)*α := by ring

private theorem decay (k : ℕ) (a : ℝ) (h : 0<a) :
    Tendsto (fun M : ℕ => (M:ℝ)^k*Real.exp (-a*M)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Real.rpow_natCast] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) a h).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Any polynomial depth budget fits the exact circuit estimate with a
strictly positive exponent on the protected energy density. -/
theorem polynomial_depth (c C A : ℝ) (k : ℕ) (hc : 0<c) (hC : 0≤C) :
    ∃ M₀ : ℕ, ∀ M≥M₀, ∀ D : ℕ, (D:ℝ)≤A*(M:ℝ)^k →
      C*D*(1+M)*Real.exp (-c*M)≤Real.exp (-(c/2)*M) := by
  let a := c/2
  have ha : 0<a := by dsimp [a]; positivity
  have asympt :
      Tendsto (fun M : ℕ => (C*A)*((M:ℝ)^k*Real.exp (-a*M)+
        (M:ℝ)^(k+1)*Real.exp (-a*M))) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using ((decay k a ha).add (decay (k+1) a ha)).const_mul (C*A)
  obtain ⟨M₀,event⟩ := eventually_atTop.mp (asympt.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨M₀,fun M hM D hD => ?_⟩
  have y := event M hM
  have temp : C*D*(1+M)*Real.exp (-a*M)≤1 := by
    calc
      _≤C*(A*(M:ℝ)^k)*(1+M)*Real.exp (-a*M) := by gcongr
      _=(C*A)*((M:ℝ)^k*Real.exp (-a*M)+(M:ℝ)^(k+1)*Real.exp (-a*M)) := by
        rw [pow_succ]
        ring
      _≤_ := y.le
  have out := mul_le_mul_of_nonneg_right temp (Real.exp_pos (-a*M)).le
  rwa [one_mul,mul_assoc (C*D*(1+M)),← Real.exp_add,
    show -a*M+-a*M = -c*M from by dsimp [a]; ring] at out

end
end MemoryProofs.PacketFixedSchedule

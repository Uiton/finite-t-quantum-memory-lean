import MemoryProofs.CSSHoldTransfer
import MemoryProofs.PacketMargins
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MemoryProofs.PacketDensityChoice
open Filter MemoryProofs.CSSHoldTransfer
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The exact mesh budget is linear in spin count and affine in the
chosen subdivision and disorder bounds. Its coefficient is independent
of the mesh diameter and the volume once the physical clock is fixed. -/
theorem budget_scale (p q d seed : ℕ) (T h μ m δ ε : ℝ) (M : ℕ) :
    localBudget p q d seed T h μ (m*M) δ ε=
      localBudget p q d seed T h μ m δ ε*M := by
  unfold localBudget
  ring

/-- A fixed positive density error budget permits a fixed subdivision
scale and a fixed threshold for all site fields. -/
theorem choose_mesh_disorder (p q d seed b₀ : ℕ) (T h μ sites time margin : ℝ)
    (hm : 0<margin) :
    ∃ δ ε : ℝ, 0<δ ∧ 0<ε ∧
      |2*b₀*localBudget p q d seed T h μ sites δ 0*time|+
        |3*b₀*localBudget p q d seed T h μ sites δ ε*time| < margin := by
  let A := 2*b₀*localBudget p q d seed T h μ sites 1 0*time
  let B := 3*b₀*localBudget p q d seed T h μ sites 1 1*time
  let x := margin/(2*(|A|+|B|+1))
  have pos : 0<x := div_pos hm (by positivity)
  refine ⟨x,x,pos,pos,?_⟩
  have one : 2*b₀*localBudget p q d seed T h μ sites x 0*time=A*x := by
    unfold A localBudget
    ring
  have two : 3*b₀*localBudget p q d seed T h μ sites x x*time=B*x := by
    unfold B localBudget
    ring
  rw [one,two,abs_mul A x,abs_mul B x,abs_of_pos pos,← add_mul]
  apply (mul_lt_mul_of_pos_right (show |A|+|B|<2*(|A|+|B|+1) by
    linarith [abs_nonneg A,abs_nonneg B]) pos).trans_eq
  unfold x
  field_simp

/-- The mesh scale can be met with a finite subdivision count at fixed
packet duration. The register never gets a second thermal packet in this
subdivision. -/
theorem mesh_exists (dt δ : ℝ) (hd : 0<δ) :
    ∃ r : ℕ, dt/(r+1:ℝ)≤δ := by
  obtain ⟨r,hr⟩ := exists_nat_gt (dt/δ)
  refine ⟨r,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have h := (div_lt_iff₀ hd).mp hr
  linarith

/-- For fixed cone size and fixed positive thermal and energy margins,
one tilt meets both the local-rotation hypotheses and the return margin. -/
theorem choose_tilt (a v cold extra gap buffer : ℝ)
    (hc : 0<cold) (hg : 0<gap) (hb : 0<buffer) :
    ∃ θ : ℝ, 0<θ ∧ θ*a≤1 ∧ θ*v<gap ∧ θ*extra<cold ∧ θ<buffer := by
  let w := |a|+|v|+|extra|+1
  let u := min 1 (min gap (min cold buffer))
  let θ := u/(2*w)
  have hw : 0<w := by dsimp [w]; positivity
  have hu : 0<u := lt_min (by norm_num) (lt_min hg (lt_min hc hb))
  have hθ : 0<θ := div_pos hu (by positivity)
  have bound (s : ℝ) (hs : s≤w) : θ*s<u := by
    apply (mul_le_mul_of_nonneg_left hs hθ.le).trans_lt
    have one : θ*w=u/2 := by
      dsimp [θ]
      field_simp
      ring
    rw [one]
    linarith
  have ua : u≤1 := min_le_left _ _
  have ug : u≤gap := (min_le_right _ _).trans (min_le_left _ _)
  have uc : u≤cold := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ub : u≤buffer := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hOne : (1:ℝ)≤w := by dsimp [w]; linarith [abs_nonneg a,abs_nonneg v,abs_nonneg extra]
  have last := (bound 1 hOne).trans_le ub
  rw [mul_one] at last
  refine ⟨θ,hθ,(bound a ?_).le.trans ua,(bound v ?_).trans_le ug,(bound extra ?_).trans_le uc,last⟩
  all_goals dsimp [w]; linarith [le_abs_self a,le_abs_self v,le_abs_self extra,
    abs_nonneg a,abs_nonneg v,abs_nonneg extra]

/-- The comparison-time parameter beats the Gibbs prefactor whenever
the dictionary supplies a positive extensive rate. -/
theorem comparison_time (γ p : ℝ) (hγ : 0<γ) :
    ∃ t : ℝ, 0<t ∧ 0<γ*t-p := by
  refine ⟨(max 0 p+1)/γ,div_pos (by positivity) hγ,?_⟩
  rw [mul_div_cancel₀ _ hγ.ne']
  linarith [le_max_right (0:ℝ) p]

private theorem exponential_term (a : ℝ) (ha : 0<a) :
    Tendsto (fun M : ℕ => Real.exp (-a*M)) atTop (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)).comp
      tendsto_natCast_atTop_atTop)

private theorem linear_exponential_term (a : ℝ) (ha : 0<a) :
    Tendsto (fun M : ℕ => (M:ℝ)*Real.exp (-a*M)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def,Real.rpow_one] using h

/-- Above a size independent of circuit depth, the three reference
endpoint remainders fit any fixed slack in the target density. -/
theorem reference_slack (a b c loss J margin : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hm : 0<margin) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      J*(Real.exp (-a*M)+loss*M*Real.exp (-b*M)+Real.exp (-c*M)) < margin := by
  have bnd := ((((exponential_term a ha).add
    ((linear_exponential_term b hb).const_mul loss)).add (exponential_term c hc)).const_mul J)
  simp only [mul_zero,add_zero] at bnd
  obtain ⟨M₀,h⟩ := eventually_atTop.mp (bnd.eventually (gt_mem_nhds hm))
  refine ⟨M₀,fun M hM => ?_⟩
  simpa only [mul_assoc] using h M hM

end
end MemoryProofs.PacketDensityChoice

import MemoryProofs.LogisticEndpoint
import MemoryProofs.LogisticDictionary
import MemoryProofs.LogisticPaths
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MemoryProofs.PacketReferenceSlack
open Finset Filter MemoryProofs.LogisticSemigroup MemoryProofs.LogisticReturn
open MemoryProofs.LogisticDirichlet MemoryProofs.LogisticEndpoint MemoryProofs.LogisticDictionary
open MemoryProofs.LogisticPaths
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {S D P : Type*} [Fintype S] [Fintype D] [Fintype P] [DecidableEq P]

/-- The extensive physical killed gap follows from fixed dictionary words,
directed prefix congestion and the actual logistic comparison rates. -/
theorem gap_from_dictionary
    (e : S → ℝ) (dest : P → S → S) (jump : D → S → S)
    (inv : ∀ p, Function.Involutive (dest p)) (jinv : ∀ d, Function.Involutive (jump d))
    (β δ Jdict Jsite Jprefix h lower upper : ℝ) (hb : 0 ≤ β) (hδ : 0 < δ) (hh : 0 < h)
    (M n B : ℕ) (hn : 0 < n) (hB : 0 < B)
    (live : S → Prop) (maxJump : ∀ d x, e (jump d x)-e x ≤ Jdict)
    (gap : ∀ d x, e x < e (jump d x) → δ ≤ e (jump d x)-e x)
    (many : ∀ x, live x → lower*M ≤ ((univ.filter fun d => e (jump d x)-e x ≤ -δ).card:ℝ))
    (total : (Fintype.card D:ℝ) ≤ upper*M)
    (word : D → ℕ → Option P)
    (endPath : ∀ d x, walk dest (word d) n x=jump d x)
    (congestion : ∀ p, (univ.filter fun dk : D × Fin n => word dk.1 dk.2=some p).card ≤ B)
    (prefixBound : ∀ d (k : Fin n) x, e (walk dest (word d) k x)-e x ≤ Jprefix)
    (site : ∀ p x, e (dest p x)-e x ≤ Jsite)
    (f : Obs S) (supported : ∀ x, ¬live x → f x=0) :
    let c := ((n:ℝ)*(Real.exp (β*Jprefix)*(1+Real.exp (β*Jsite)))*B)
    let v := (1-Real.exp (-h*δ))/2*lower-Real.exp (-β*δ)*Real.exp (h*Jdict)*upper
    (v/c)*M*squareMass (weight e β) f ≤ form e dest β f := by
  dsimp only
  let R := Real.exp (β*Jprefix)*(1+Real.exp (β*Jsite))
  let C := (n:ℝ)*R*B
  let v := (1-Real.exp (-h*δ))/2*lower-Real.exp (-β*δ)*Real.exp (h*Jdict)*upper
  have Rpos : 0 < R := by dsimp [R]; positivity
  have compare := path_comparison e dest jump inv β n word endPath R Rpos.le B congestion
    (fun d k x p _ => path_cost e dest jump β Jsite Jprefix hb x _ p d (prefixBound d k x) (site p _))
  have drift (x : S) (hx : live x) := dictionary_drift e jump β δ Jdict h hb hδ hh x
    (fun d => maxJump d x) (fun d => gap d x) M lower upper (many x hx) total
  have result := transfer_gap e dest jump inv jinv β live (fun x => Real.exp (h*e x))
    (fun _ => Real.exp_pos _) (v*M) C (by dsimp [C]; positivity) drift compare f supported
  change (v/C)*M*squareMass (weight e β) f ≤ _
  rw [div_mul_eq_mul_div]
  exact result

omit [Fintype D] [DecidableEq P] in
/-- A finite-size reference mean bound with three explicit densities.
Here entropy is any upper exponent for the number of realizable
syndromes. All bounds concern the actual logistic semigroup. -/
theorem scaled_endpoint (e : S → ℝ) (dest : P → S → S)
    (inv : ∀ p, Function.Involutive (dest p))
    (M : ℕ) (β t l m b u J Jmax s a γ : ℝ) (hb : 0 ≤ β) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hbu : b ≤ u) (hJmax : 0 ≤ Jmax)
    (nonneg : ∀ x, 0 ≤ e x) (energy : ∀ x, e x ≤ Jmax*M)
    (count : (Fintype.card S:ℝ) ≤ Real.exp (s*M))
    (moves : (Fintype.card P:ℝ) ≤ a*M)
    (jump : ∀ p x, e (dest p x)-e x ≤ J)
    (gap : ∀ f : Obs S, (∀ y, ¬(l*M < e y ∧ e y ≤ u*M) → f y=0) →
      (γ*M)*squareMass (weight e β) f ≤ form e dest β f)
    (x : S) (hx : e x ≤ b*M) :
    clock e dest β t e x ≤
      (m + Jmax*(Real.exp (-(β*(m-l)-s)*M) +
        t*a*Real.exp (β*J)*M*Real.exp (-(β*(u-b)-s)*M) +
        Real.exp (-(γ*t-(s+β*Jmax)/2)*M)))*M := by
  let q₁ := Real.exp (-(β*(m-l)-s)*M)
  let q₂ := t*a*Real.exp (β*J)*M*Real.exp (-(β*(u-b)-s)*M)
  let q₃ := Real.exp (-(γ*t-(s+β*Jmax)/2)*M)
  have tail := endpoint_tail e dest inv β t (l*M) (m*M) (b*M) (u*M) J (γ*M)
    hb ht (mul_le_mul_of_nonneg_right hbu (Nat.cast_nonneg _)) jump gap x hx
  dsimp only at tail
  have q₁b : (Fintype.card S:ℝ)*Real.exp (-β*(m*M-l*M)) ≤ q₁ := by
    refine (mul_le_mul_of_nonneg_right count (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have q₂b : t*((Fintype.card P:ℝ)*(Fintype.card S:ℝ)*Real.exp (-β*(u*M-J-b*M))) ≤ q₂ := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul moves count (Nat.cast_nonneg _) ((Nat.cast_nonneg (Fintype.card P)).trans moves))
      (Real.exp_pos _).le) ht).trans_eq ?_
    have h : s*M+(-β*(u*M-J-b*M))=β*J+(-(β*(u-b)-s)*M) := by ring
    rw [mul_assoc (a*M),← Real.exp_add,h,Real.exp_add]
    dsimp [q₂]
    ring
  have weightSum : (∑ y, weight e β y) ≤ Real.exp (s*M) := by
    refine le_trans (b := ∑ _y : S, (1:ℝ)) (sum_le_sum (fun y _ => ?_)) ?_
    · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (nonneg y))
    · simpa using count
  have denom : Real.exp (-(β*Jmax*M)) ≤ weight e β x := by
    apply Real.exp_le_exp.mpr
    dsimp [weight]
    simpa only [neg_mul, mul_assoc] using mul_le_mul_of_nonpos_left (energy x) (neg_nonpos.mpr hb)
  have divBound :
      (∑ y, weight e β y)/weight e β x ≤ Real.exp ((s+β*Jmax)*M) := by
    refine (div_le_div_of_nonneg_right weightSum (weight_pos _ _ _).le).trans
      ((div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) denom).trans_eq ?_)
    rw [← Real.exp_sub]
    congr 1
    ring
  have sqrtBound :
      Real.sqrt ((∑ y, weight e β y)/weight e β x) ≤ Real.exp ((s+β*Jmax)/2*M) := by
    refine (Real.sqrt_le_sqrt divBound).trans_eq ?_
    rw [show (s+β*Jmax)*M = 2*((s+β*Jmax)/2*M) by ring,two_mul,Real.exp_add,
      ← pow_two, Real.sqrt_sq (Real.exp_pos _).le]
  have q₃b : Real.exp (-(γ*M)*t)*Real.sqrt ((∑ y, weight e β y)/weight e β x) ≤ q₃ := by
    refine (mul_le_mul_of_nonneg_left sqrtBound (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have mean := endpoint_mean e dest β t (m*M) (Jmax*M) (q₁+q₂+q₃) ht
    (mul_nonneg hJmax (Nat.cast_nonneg _)) energy x
    (tail.trans (add_le_add (add_le_add q₁b q₂b) q₃b)) (mul_nonneg hm (Nat.cast_nonneg _))
  refine mean.trans_eq ?_
  ring

omit [Fintype S] [Fintype P] [Fintype D] [DecidableEq P] in
/-- The three explicit finite-size costs vanish for fixed strict
temperature and time buffers. -/
theorem vanishing_budget (r₁ r₂ r₃ A : ℝ)
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (h₃ : 0 < r₃) :
    Tendsto (fun M : ℕ => Real.exp (-r₁*M)+A*M*Real.exp (-r₂*M)+Real.exp (-r₃*M))
      atTop (𝓝 0) := by
  have mono : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have first (r : ℝ) (hr : 0 < r) :
      Tendsto (fun M : ℕ => Real.exp (-r*M)) atTop (𝓝 0) := by
    convert ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.const_mul_atTop hr).comp mono))) using 1
    funext n
    simp only [Function.comp_apply,id_eq,neg_mul]
  have mid :
      Tendsto (fun M : ℕ => A*((M:ℝ)*Real.exp (-r₂*M))) atTop (𝓝 (A*0)) := by
    apply Tendsto.const_mul
    simpa [Function.comp_def,Real.rpow_one,neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r₂ h₂).comp mono
  convert (((first r₁ h₁).add mid).add (first r₃ h₃)) using 1
  · funext n
    ring
  · simp

end
end MemoryProofs.PacketReferenceSlack

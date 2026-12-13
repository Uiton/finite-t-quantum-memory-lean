import MemoryProofs.LogisticDirichlet

namespace MemoryProofs.LogisticDictionary
open Finset MemoryProofs.LogisticSemigroup MemoryProofs.LogisticReturn MemoryProofs.LogisticDirichlet
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {S D P : Type*} [Fintype S] [Fintype D]

omit [Fintype S] [Fintype D] in
private theorem downhill_rate (e : S → ℝ) (jump : D → S → S) (β : ℝ) (hb : 0 ≤ β)
    (d : D) (x : S) (down : e (jump d x)-e x ≤ 0) :
    (1/2:ℝ) ≤ rate e jump β d x := by
  unfold rate PrivatePacket.logistic
  rw [← one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb down)
  linarith

omit [Fintype S] [Fintype D] in
private theorem uphill_rate (e : S → ℝ) (jump : D → S → S) (β δ : ℝ) (hb : 0 ≤ β)
    (d : D) (x : S) (up : δ ≤ e (jump d x)-e x) :
    rate e jump β d x ≤ Real.exp (-β*δ) := by
  unfold rate PrivatePacket.logistic
  rw [show -β*δ= -(β*δ) by ring,Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left up hb)
  linarith

/-- Uniform downhill move counts yield an extensive logarithmic drift.
The positive gap and the total proposal bound are code-family inputs. -/
theorem dictionary_drift (e : S → ℝ) (jump : D → S → S) (β δ J h : ℝ)
    (hb : 0 ≤ β) (hδ : 0 < δ) (hh : 0 < h)
    (x : S) (maxJump : ∀ d, e (jump d x)-e x ≤ J)
    (gap : ∀ d, e x < e (jump d x) → δ ≤ e (jump d x)-e x)
    (M lower upper : ℝ)
    (many : lower*M ≤ ((univ.filter fun d => e (jump d x)-e x ≤ -δ).card:ℝ))
    (total : (Fintype.card D:ℝ) ≤ upper*M) :
    ((1-Real.exp (-h*δ))/2*lower-Real.exp (-β*δ)*Real.exp (h*J)*upper)*M ≤
      -generator e jump β (fun y => Real.exp (h*e y)) x / Real.exp (h*e x) := by
  classical
  let good := univ.filter fun d => e (jump d x)-e x ≤ -δ
  let c := (1-Real.exp (-h*δ))/2
  let b := Real.exp (-β*δ)*Real.exp (h*J)
  let w (d : D) := e (jump d x)-e x
  let cost (d : D) := rate e jump β d x*(Real.exp (h*w d)-1)
  have cnon : 0 ≤ c := by
    have hex : Real.exp (-(h*δ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh.le hδ.le))
    dsimp [c]
    rw [neg_mul]
    linarith
  have bpos : 0 < b := by dsimp only [b]; positivity
  have credit (d : D) (hd : d ∈ good) : cost d ≤ -c := by
    have hd' : w d ≤ -δ := (mem_filter.mp hd).2
    have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd' hh.le)
    rw [mul_neg,← neg_mul] at hex
    have ha := downhill_rate e jump β hb d x (show w d ≤ 0 from hd'.trans (by linarith))
    have neg : Real.exp (-h*δ)-1 ≤ 0 := by dsimp [c] at cnon; linarith
    calc
      cost d ≤ rate e jump β d x*(Real.exp (-h*δ)-1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hex _) (rate_nonneg _ _ _ _ _)
      _ ≤ (1/2:ℝ)*(Real.exp (-h*δ)-1) := mul_le_mul_of_nonpos_right ha neg
      _ = -c := by dsimp only [c]; ring
  have debit (d : D) : cost d ≤ b := by
    by_cases h₀ : w d ≤ 0
    · have hex := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh.le h₀)
      exact (mul_nonpos_of_nonneg_of_nonpos (rate_nonneg _ _ _ _ _) (sub_nonpos.mpr hex)).trans bpos.le
    · have ha := uphill_rate e jump β δ hb d x (gap d (by dsimp [w] at h₀; linarith))
      have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (maxJump d) hh.le)
      calc
        cost d ≤ rate e jump β d x*Real.exp (h*J) :=
          mul_le_mul_of_nonneg_left (by linarith) (rate_nonneg _ _ _ _ _)
        _ ≤ b := mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
  have pointwise (d : D) :
      cost d ≤ (if d ∈ good then -c else 0)+b := by
    by_cases h : d ∈ good
    · simpa only [if_pos h] using (credit d h).trans (le_add_of_nonneg_right bpos.le)
    · simpa only [if_neg h,zero_add] using debit d
  have all : ∑ d, cost d ≤ -(c*(lower*M))+b*(upper*M) := by
    refine (sum_le_sum (fun d _ => pointwise d)).trans ?_
    simp only [sum_add_distrib,sum_ite,Finset.filter_mem_eq_inter,univ_inter,sum_const,
      sum_const_zero,add_zero,nsmul_eq_mul,card_univ,mul_zero]
    calc
      _ ≤ (lower*M)*(-c)+(upper*M)*b := add_le_add
        (mul_le_mul_of_nonpos_right many (neg_nonpos.mpr cnon))
        (mul_le_mul_of_nonneg_right total bpos.le)
      _ = _ := by ring
  have sum : generator e jump β (fun y => Real.exp (h*e y)) x / Real.exp (h*e x) = ∑ d, cost d := by
    simp only [generator_apply,sum_div]
    apply sum_congr rfl
    intro d _
    dsimp only [cost,w]
    rw [mul_div_assoc,sub_div,← Real.exp_sub,show h*e (jump d x)-h*e x=h*(e (jump d x)-e x) by ring,
      div_self (Real.exp_pos _).ne']
  rw [neg_div,sum]
  change (c*lower-b*upper)*M ≤ _
  linarith

/-- The large, finite inverse temperature can be chosen from the fixed
downhill and proposal densities and the fixed jump bounds. -/
theorem choose_drift (δ J h lower upper : ℝ) (hδ : 0 < δ) (hh : 0 < h)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) :
    ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β ≥ β₀,
      (1-Real.exp (-h*δ))/4*lower ≤
        (1-Real.exp (-h*δ))/2*lower-Real.exp (-β*δ)*Real.exp (h*J)*upper := by
  let m := (1-Real.exp (-h*δ))/4*lower
  let b := Real.exp (h*J)*upper
  have hm : 0 < m := by
    have ex : Real.exp (-h*δ) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hh) hδ)
    exact mul_pos (div_pos (sub_pos.mpr ex) (by norm_num)) hlower
  have hb : 0 ≤ b := mul_nonneg (Real.exp_pos _).le hupper
  let β₀ := max 0 (Real.log ((b+1)/m)/δ)
  refine ⟨β₀,le_max_left _ _,fun β hβ => ?_⟩
  have log_le : Real.log ((b+1)/m) ≤ β*δ :=
    (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hβ)
  have pos : 0 < (b+1)/m := by positivity
  have e_le := Real.exp_le_exp.mpr log_le
  rw [Real.exp_log pos] at e_le
  have result : Real.exp (-β*δ)*b ≤ m := by
    rw [show -β*δ= -(β*δ) by ring,Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
    have h := (div_le_iff₀ hm).mp e_le
    linarith
  change m ≤ (1-Real.exp (-h*δ))/2*lower-_
  rw [show (1-Real.exp (-h*δ))/2*lower=2*m by dsimp [m]; ring, mul_assoc]
  dsimp only [b] at result
  linarith

end
end MemoryProofs.LogisticDictionary

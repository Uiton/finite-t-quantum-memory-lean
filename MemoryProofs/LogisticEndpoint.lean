import MemoryProofs.LogisticKilled

namespace MemoryProofs.LogisticEndpoint
open Finset MemoryProofs.LogisticSemigroup MemoryProofs.LogisticReturn
open MemoryProofs.LogisticKilled MemoryProofs.LogisticDirichlet
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {S P : Type*} [Fintype S] [Fintype P]

/-- Interpolate the full and killed semigroups with a fixed intervening
linear map. This is the finite-state Duhamel identity in derivative form. -/
theorem interpolation (A B C : Operator S) (t s : ℝ) (f : Obs S) :
    HasDerivAt (fun u => semigroup A u (C (semigroup B (t-u) f)))
      (semigroup A s (A (C (semigroup B (t-s) f))-C (B (semigroup B (t-s) f)))) s := by
  have left : HasDerivAt (semigroup A) (semigroup A s * A) s :=
    hasDerivAt_exp_smul_const A s
  have ts : HasDerivAt (fun u : ℝ => t-u) (-1) s := by
    simpa only [id_eq,zero_sub] using (hasDerivAt_id s).const_sub t
  have inner := (semigroup_derivative B f (t-s)).scomp s ts
  have right := C.hasFDerivAt.comp_hasDerivAt s inner
  have comm := congrArg (fun L : Operator S => L f) (semigroup_comm B (t-s)).eq
  change B (semigroup B (t-s) f)=semigroup B (t-s) (B f) at comm
  have right' : HasDerivAt (fun u => C (semigroup B (t-u) f))
      (-C (B (semigroup B (t-s) f))) s := by
    simpa only [Function.comp_apply,id_eq,zero_sub,neg_smul,one_smul,map_neg,← comm] using right
  simpa only [ContinuousLinearMap.mul_apply,map_neg,map_sub,map_add,sub_eq_add_neg] using left.clm_apply right'

/-- The killed transition weights are dominated by the full
transition weights when the input is nonnegative and supported. -/
theorem killed_le_clock (e : S → ℝ) (dest : P → S → S) (β t : ℝ) (ht : 0 ≤ t)
    (live : S → Prop) [DecidablePred live]
    (f : Obs S) (hf : 0 ≤ f) (supported : ∀ x, ¬live x → f x=0) :
    semigroup (killed (generator e dest β) live) t f ≤ clock e dest β t f := by
  let A := generator e dest β
  let B := killed A live
  let g := fun s => semigroup B (t-s) f
  intro x
  let F := fun s => semigroup A s (g s) x
  have der (s : ℝ) : HasDerivAt F (semigroup A s (A (g s)-B (g s)) x) s := by
    have h := interpolation A B (1:Operator S) t s f
    have a := (ContinuousLinearMap.proj x : Obs S →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h
    simpa only [ContinuousLinearMap.one_apply] using a
  have obs (s : ℝ) (hs : s ≤ t) :
      0 ≤ A (g s)-B (g s) := by
    have gp : 0 ≤ g s := semigroup_positive B (Fintype.card P:ℝ)
      (killed_holding_positive e dest β live) (t-s) (sub_nonneg.mpr hs) f hf
    have off (y : S) (hy : ¬live y) : g s y=0 :=
      (killed_outside A live (t-s) f y hy).trans (supported y hy)
    have fixed : mask live (g s)=g s := by
      funext y
      by_cases hy : live y <;> simp [mask_apply,hy,off]
    intro y
    simp only [Pi.sub_apply,killed_apply,fixed,B]
    by_cases hy : live y
    · rw [if_pos hy,sub_self]
      exact le_rfl
    · rw [if_neg hy,sub_zero]
      unfold A
      rw [generator_apply,off y hy]
      exact sum_nonneg fun p _ => mul_nonneg (rate_nonneg _ _ _ _ _) (by simpa only [sub_zero] using gp (dest p y))
  have m : MonotoneOn F (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (der s).continuousAt.continuousWithinAt)
      (fun s _ => (der s).differentiableAt.differentiableWithinAt)
    intro s hs
    have hs' := interior_subset hs
    rw [(der s).deriv]
    exact semigroup_positive A (Fintype.card P:ℝ) (holding_positive e dest β) s hs'.1
      _ (obs s hs'.2) x
  have h := m (show (0:ℝ) ∈ Set.Icc 0 t from ⟨le_rfl,ht⟩)
    (show t ∈ Set.Icc 0 t from ⟨ht,le_rfl⟩) ht
  simpa only [F,g,sub_zero,sub_self,semigroup_zero] using h

def above (e : S → ℝ) (cut : ℝ) : Obs S := fun x => if cut < e x then 1 else 0

omit [Fintype S] in
theorem above_nonneg (e : S → ℝ) (cut : ℝ) : 0 ≤ above e cut :=
  fun x => by simp [above]; split_ifs <;> norm_num

omit [Fintype S] in
theorem above_le_one (e : S → ℝ) (cut : ℝ) : above e cut ≤ 1 :=
  fun x => by simp [above]; split_ifs <;> norm_num

theorem gibbs_upper_tail (e : S → ℝ) (dest : P → S → S)
    (inv : ∀ p, Function.Involutive (dest p))
    (β t cut maxStart : ℝ) (hb : 0 ≤ β) (ht : 0 ≤ t) (x : S) (hx : e x ≤ maxStart) :
    clock e dest β t (above e cut) x ≤ (Fintype.card S:ℝ)*Real.exp (-β*(cut-maxStart)) := by
  refine (gibbs_domination e dest inv β t ht _ (above_nonneg e cut) x).trans ?_
  have each (y : S) : weight e β y*above e cut y ≤ Real.exp (-β*cut) := by
    by_cases hy : cut < e y
    · simp only [weight,above,if_pos hy,mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.le (neg_nonpos.mpr hb))
    · simpa only [above,if_neg hy,mul_zero] using (Real.exp_pos (-β*cut)).le
  have num : (∑ y, weight e β y*above e cut y) ≤ (Fintype.card S:ℝ)*Real.exp (-β*cut) := by
    simpa only [sum_const,nsmul_eq_mul,card_univ] using sum_le_sum (fun y _ => each y)
  refine (div_le_div_of_nonneg_right num (weight_pos _ _ _).le).trans ?_
  rw [mul_div_assoc,weight,← Real.exp_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_left hx _) (neg_nonpos.mpr hb))) (Nat.cast_nonneg _)

/-- Three contributions bound the endpoint tail of the full logistic
reference generator. The time integral of upper-boundary flux uses
the bounded-width collar, while Gibbs domination handles the low
boundary uniformly at every remaining time. -/
theorem endpoint_tail (e : S → ℝ) (dest : P → S → S)
    (inv : ∀ p, Function.Involutive (dest p))
    (β t l m b u J γ : ℝ) (hb : 0 ≤ β) (ht : 0 ≤ t) (hbu : b ≤ u)
    (jump : ∀ p x, e (dest p x)-e x ≤ J)
    (gap : ∀ f : Obs S, (∀ y, ¬(l < e y ∧ e y ≤ u) → f y=0) →
      γ*squareMass (weight e β) f ≤ form e dest β f)
    (x : S) (hx : e x ≤ b) :
    let low := (Fintype.card S:ℝ)*Real.exp (-β*(m-l))
    let flux := (Fintype.card P:ℝ)*(Fintype.card S:ℝ)*Real.exp (-β*(u-J-b))
    clock e dest β t (above e m) x ≤
      low + t*flux + Real.exp (-γ*t)*Real.sqrt ((∑ y, weight e β y)/weight e β x) := by
  dsimp only
  let live (y : S) := l < e y ∧ e y ≤ u
  let lo := (Fintype.card S:ℝ)*Real.exp (-β*(m-l))
  let collar := above e (u-J)
  let fl := (Fintype.card P:ℝ)*(Fintype.card S:ℝ)*Real.exp (-β*(u-J-b))
  let A := generator e dest β
  let B := killed A live
  let f := above e m-lo • (1:Obs S)
  let g := fun s => semigroup A (t-s) f
  have lo₀ : 0 ≤ lo := by dsimp [lo]; positivity
  have fl₀ : 0 ≤ fl := by dsimp [fl]; positivity
  have evaluate (s : ℝ) (y : S) : g s y=clock e dest β (t-s) (above e m) y-lo := by
    change clock e dest β (t-s) (above e m-lo • (1:Obs S)) y=_
    simp only [map_sub,map_smul,clock_one,Pi.sub_apply,Pi.smul_apply,
      Pi.one_apply,smul_eq_mul,mul_one]
  by_cases hx₀ : e x ≤ l
  · exact (gibbs_upper_tail e dest inv β t m l hb ht x hx₀).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ t*fl+Real.exp (-γ*t)*Real.sqrt ((∑ y, weight e β y)/weight e β x)) |>.trans_eq (by
        change lo+(t*fl+Real.exp (-γ*t)*Real.sqrt ((∑ y, weight e β y)/weight e β x)) = _
        rw [← add_assoc]))
  have hlive : live x := ⟨lt_of_not_ge hx₀,hx.trans hbu⟩
  have upper (s : ℝ) (hs : s ≤ t) (y : S) : g s y ≤ 1 := by
    rw [evaluate]
    have h := clock_mono e dest β (t-s) (sub_nonneg.mpr hs) (above_le_one e m) y
    rw [clock_one,Pi.one_apply] at h
    linarith
  have below (s : ℝ) (hs : s ≤ t) (y : S) (hy : e y ≤ l) : g s y ≤ 0 := by
    rw [evaluate,sub_nonpos]
    exact gibbs_upper_tail e dest inv β (t-s) m l hb (sub_nonneg.mpr hs) y hy
  let G := fun s => semigroup B s (mask live (g s)) x
  let D := fun s => mask live (A (g s))-B (mask live (g s))
  have dg (s : ℝ) : HasDerivAt G (-(semigroup B s (D s) x)) s := by
    have h := interpolation B A (mask live) t s f
    have a := (ContinuousLinearMap.proj x : Obs S →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h
    change HasDerivAt G (semigroup B s (B (mask live (g s))-mask live (A (g s))) x) s at a
    rw [show D s = -(B (mask live (g s))-mask live (A (g s))) by dsimp only [D]; abel,
      map_neg,Pi.neg_apply,neg_neg]
    exact a
  let cap := (Fintype.card P:ℝ) • mask live collar
  have cap₀ : 0 ≤ cap := fun y => by
    change 0 ≤ (Fintype.card P:ℝ)*mask live collar y
    rw [mask_apply]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (above_nonneg e _ y)
    · simp
  have offcap (y : S) (hy : ¬live y) : cap y=0 := by simp [cap,mask_apply,hy]
  have positive := killed_holding_positive e dest β live
  have bound (s : ℝ) (hs : s ≤ t) : D s ≤ cap := by
    intro y
    simp only [D,B,killed_apply,mask_apply,Pi.sub_apply]
    by_cases hy : live y
    · have fixed : mask live (mask live (g s))=mask live (g s) := by
        funext z
        by_cases hz : live z <;> simp [mask_apply,hz]
      simp only [if_pos hy, fixed]
      unfold A
      simp only [generator_apply,← sum_sub_distrib,← mul_sub,mask_apply,if_pos hy]
      change (∑ p, rate e dest β p y*(g s (dest p y)-g s y -
        ((if live (dest p y) then g s (dest p y) else 0)-g s y))) ≤
        (Fintype.card P:ℝ)*mask live collar y
      rw [mask_apply,if_pos hy]
      refine le_trans (b := ∑ _p : P, collar y) (sum_le_sum (fun p _ => ?_)) ?_
      · by_cases hd : live (dest p y)
        · simp only [if_pos hd,sub_self,mul_zero]
          exact above_nonneg e _ y
        · rw [if_neg hd,zero_sub,sub_neg_eq_add,sub_add_cancel]
          by_cases l0 : e (dest p y) ≤ l
          · exact (mul_nonpos_of_nonneg_of_nonpos (rate_nonneg _ _ _ _ _) (below s hs _ l0)).trans
              (above_nonneg e _ y)
          · have hi : u < e (dest p y) := lt_of_not_ge (fun hu => hd ⟨lt_of_not_ge l0,hu⟩)
            have hcol : u-J < e y := by linarith [jump p y]
            change _ ≤ above e (u-J) y
            rw [above,if_pos hcol]
            exact (mul_le_mul_of_nonneg_left (upper s hs _) (rate_nonneg _ _ _ _ _)).trans
              (by rw [mul_one]; exact rate_le_one _ _ _ _ _)
      · simp
    · simp [hy,cap,mask_apply]
  have slope (s : ℝ) (hs : s ∈ Set.Icc 0 t) : semigroup B s (D s) x ≤ fl := by
    have h₁ := semigroup_mono B (Fintype.card P:ℝ) positive s hs.1 (bound s hs.2) x
    have h₂ := killed_le_clock e dest β s hs.1 live cap cap₀ offcap x
    have hcap : cap ≤ (Fintype.card P:ℝ) • collar := fun y => by
      change (Fintype.card P:ℝ)*mask live collar y ≤ (Fintype.card P:ℝ)*collar y
      rw [mask_apply]
      split_ifs
      · exact le_rfl
      · exact (mul_zero _).le.trans (mul_nonneg (Nat.cast_nonneg _) (above_nonneg e _ y))
    have h₃ := clock_mono e dest β s hs.1 hcap x
    have h₄ : clock e dest β s ((Fintype.card P:ℝ) • collar) x ≤ fl := by
      rw [map_smul]
      exact (mul_le_mul_of_nonneg_left (gibbs_upper_tail e dest inv β s (u-J) b hb hs.1 x hx)
        (Nat.cast_nonneg (Fintype.card P))).trans_eq (by dsimp only [fl]; ring)
    exact h₁.trans (h₂.trans (h₃.trans h₄))
  have diff (s : ℝ) : HasDerivAt (fun t => G t+t*fl) (-(semigroup B s (D s) x)+fl) s := by
    simpa only [id_eq,one_mul] using (dg s).add ((hasDerivAt_id s).mul_const fl)
  have mon : MonotoneOn (fun t => G t+t*fl) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (diff s).continuousAt.continuousWithinAt)
      (fun s _ => (diff s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(diff s).deriv]
    linarith [slope s (interior_subset hs)]
  have h := mon (show (0:ℝ) ∈ Set.Icc 0 t from ⟨le_rfl,ht⟩)
    (show t ∈ Set.Icc 0 t from ⟨ht,le_rfl⟩) ht
  have h0 : G 0 = clock e dest β t (above e m) x-lo := by
    simp only [G,semigroup_zero,mask_apply,if_pos hlive,evaluate,sub_zero]
  have ht₁ : G t ≤ semigroup B t (mask live 1) x := by
    simp only [G,g,sub_self,semigroup_zero]
    apply semigroup_mono B (Fintype.card P:ℝ) positive t ht _ x
    intro y
    by_cases hy : live y
    · simp only [mask_apply,if_pos hy,f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
      have h : above e m y ≤ (1:ℝ) := above_le_one e m y
      linarith
    · simp [mask_apply,hy]
  change G 0+0*fl ≤ G t+t*fl at h
  rw [h0,zero_mul,add_zero] at h
  have boundFinal := ht₁.trans (killed_survival e dest β live γ gap t ht x)
  change clock e dest β t (above e m) x ≤ lo + t*fl + _
  linarith

/-- The bounded chip energy mean follows from the endpoint probability
bound on the same backward clock used in the CSS comparison. -/
theorem endpoint_mean (e : S → ℝ) (dest : P → S → S) (β t m Emax failure : ℝ)
    (ht : 0 ≤ t) (hmax : 0 ≤ Emax) (bound : ∀ y, e y ≤ Emax)
    (x : S) (tail : clock e dest β t (above e m) x ≤ failure) (hm : 0 ≤ m) :
    clock e dest β t e x ≤ m+Emax*failure := by
  have obs : e ≤ m • (1:Obs S)+Emax • above e m := by
    intro y
    by_cases hy : m < e y
    · simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,above,if_pos hy]
      linarith [bound y]
    · simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,above,if_neg hy,mul_zero,add_zero]
      exact le_of_not_gt hy
  have h := clock_mono e dest β t ht obs x
  simp only [map_add,map_smul,clock_one,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left tail hmax) _)

end
end MemoryProofs.LogisticEndpoint

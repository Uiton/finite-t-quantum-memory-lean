import MemoryProofs.GJLayerCounts

namespace MemoryProofs.GJRateProfile
open GJLayerCounts CSSProjectiveStalk
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1250000

def endpointRatio (d tw : Fin 4 → ℕ) (i : Fin 4) : ℚ :=
  ((message d tw i false : ℚ)+(message d tw i true : ℚ))/(2^d i+1)

theorem messages_le_length (d tw : Fin 4 → ℕ) (i : Fin 4) :
    message d tw i false + message d tw i true ≤ 2^d i+1 := by
  let q : ℕ := 2^d i
  obtain ⟨_,_,eq⟩ := degrees q (tw i) (by dsimp [q]; positivity)
  have pos : 0 < (2:ℕ)^tw i := by positivity
  have w : low q (tw i) ≤ 2^tw i * low q (tw i) := by
    calc
      _ = 1 * low q (tw i) := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ pos
  change low q (tw i)+1+(high q (tw i)+1)≤q+1
  omega

/-- The current replay always uses the original endpoint encoders.
Neither choice of twist nor quotient level gives an endpoint ratio above one. -/
theorem endpointRatio_le_one (d tw : Fin 4 → ℕ) (i : Fin 4) :
    endpointRatio d tw i≤1 := by
  unfold endpointRatio
  apply (div_le_iff₀ (by positivity)).2
  rw [one_mul]
  exact_mod_cast messages_le_length d tw i

theorem high_box_excluded (d tw : Fin 4 → ℕ) (i : Fin 4) :
    ¬ ((2:ℚ)-1/512≤endpointRatio d tw i) := by
  intro h
  have e := h.trans (endpointRatio_le_one d tw i)
  norm_num at e

def e1 (a b c d : ℚ) := a+b+c+d
def e2 (a b c d : ℚ) := a*b+a*c+a*d+b*c+b*d+c*d
def e3 (a b c d : ℚ) := a*b*c+a*b*d+a*c*d+b*c*d
def e4 (a b c d : ℚ) := a*b*c*d

def fourDimensionalLower (a b c d : ℚ) : ℚ :=
  e2 a b c d-e3 a b c d-e1 a b c d+1-e4 (2-a) (2-b) (2-c) (2-d)

def paddedDegreeTwo (a b c d : ℚ) : ℚ :=
  e2 a b c d+e2 (2-a) (2-b) (2-c) (2-d)+e3 a b c d+e4 (2-a) (2-b) (2-c) (2-d)+e1 a b c d

/-- A conditional rate estimate for the asymmetric dimension profile.
Its numerator is the three-term rank bound with the opposite top homology
bounded by the degree-zero dual stalk space. -/
theorem asymmetric_arithmetic (a b c d : ℚ) (ha : 0≤a ∧ a≤1/512) (hb : 0≤b ∧ b≤1/512)
    (hc : 2-1/512≤c ∧ c≤2) (hd : 2-1/512≤d ∧ d≤2) :
    0 < paddedDegreeTwo a b c d ∧ 2/25 <
      fourDimensionalLower a b c d / paddedDegreeTwo a b c d := by
  have a0 : 0≤a := ha.1
  have b0 : 0≤b := hb.1
  have c0 : 0≤c := by linarith [hc.1]
  have d0 : 0≤d := by linarith [hd.1]
  have a' : 0≤2-a := by linarith [ha.2]
  have b' : 0≤2-b := by linarith [hb.2]
  have c' : 0≤2-c := by linarith [hc.2]
  have d' : 0≤2-d := by linarith [hd.2]
  have prod {x y x' y' : ℚ} (x0 : 0≤x) (y0 : 0≤y) (x1 : x≤x') (y1 : y≤y') :
      x*y≤x'*y' := mul_le_mul x1 y1 y0 (x0.trans x1)
  have ab : a*b≤(1/512:ℚ)^2 := by simpa [pow_two] using prod a0 b0 ha.2 hb.2
  have ac := prod a0 c0 ha.2 hc.2
  have ad := prod a0 d0 ha.2 hd.2
  have bc := prod b0 c0 hb.2 hc.2
  have bd := prod b0 d0 hb.2 hd.2
  have cd := prod c0 d0 hc.2 hd.2
  have cd0 : (2-(1/512:ℚ))*(2-(1/512:ℚ))≤c*d :=
    prod (by norm_num) (by norm_num) hc.1 hd.1
  have a'b' := prod a' b' (show 2-a≤2 by linarith) (show 2-b≤2 by linarith)
  have a'c' := prod a' c' (show 2-a≤2 by linarith) (show 2-c≤(1/512:ℚ) by linarith [hc.1])
  have a'd' := prod a' d' (show 2-a≤2 by linarith) (show 2-d≤(1/512:ℚ) by linarith [hd.1])
  have b'c' := prod b' c' (show 2-b≤2 by linarith) (show 2-c≤(1/512:ℚ) by linarith [hc.1])
  have b'd' := prod b' d' (show 2-b≤2 by linarith) (show 2-d≤(1/512:ℚ) by linarith [hd.1])
  have c'd' : (2-c)*(2-d)≤(1/512:ℚ)^2 := by
    simpa [pow_two] using prod c' d' (show 2-c≤(1/512:ℚ) by linarith [hc.1])
      (show 2-d≤(1/512:ℚ) by linarith [hd.1])
  have abc := prod (mul_nonneg a0 b0) c0 ab hc.2
  have abd := prod (mul_nonneg a0 b0) d0 ab hd.2
  have acd := prod (mul_nonneg a0 c0) d0 ac hd.2
  have bcd := prod (mul_nonneg b0 c0) d0 bc hd.2
  have fourth := prod (mul_nonneg a' b') (mul_nonneg c' d') a'b' c'd'
  have e2lo : c*d≤e2 a b c d := by
    unfold e2
    nlinarith [mul_nonneg a0 b0,mul_nonneg a0 c0,mul_nonneg a0 d0,mul_nonneg b0 c0,mul_nonneg b0 d0]
  have ppos : 0<paddedDegreeTwo a b c d := by
    have e2pos : 0<e2 a b c d := by linarith [e2lo,cd0,show 0<(2-(1/512:ℚ))*(2-(1/512:ℚ)) by norm_num]
    have e2p : 0≤e2 (2-a) (2-b) (2-c) (2-d) := by unfold e2; positivity
    have e3p : 0≤e3 a b c d := by unfold e3; positivity
    have e4p : 0≤e4 (2-a) (2-b) (2-c) (2-d) := by unfold e4; positivity
    have e1p : 0≤e1 a b c d := by unfold e1; positivity
    unfold paddedDegreeTwo
    linarith
  refine ⟨ppos,(lt_div_iff₀ ppos).2 ?_⟩
  have lower : 97/100 < fourDimensionalLower a b c d := by
    unfold fourDimensionalLower e3 e1 e4
    nlinarith [ha.2,hb.2,hc.2,hd.2,e2lo,cd0,abc,abd,acd,bcd,fourth]
  have upper : paddedDegreeTwo a b c d≤121/10 := by
    unfold paddedDegreeTwo e2 e3 e4 e1
    nlinarith [ab,ac,ad,bc,bd,cd,a'b',a'c',a'd',b'c',b'd',c'd',abc,abd,acd,bcd,fourth,ha.2,hb.2,hc.2,hd.2]
  nlinarith


def ladderTwist (r : ℕ) (i : Fin 4) := r+i.val

theorem ladder_message (r : ℕ) (i : Fin 4) (b : Bool) :
    message (GJBase.sizes r) (ladderTwist r) i b = 2^(ladderTwist r i) := by
  let h := ladderTwist r i
  let t : ℕ := 2^h
  have ht : 0<t := by dsimp [t]; positivity
  have q : (2:ℕ)^(GJBase.sizes r i)=t*t := by
    change (2:ℕ)^(2*h)=t*t
    rw [Nat.mul_comm 2 h,pow_mul,pow_two]
  have lowEq : low (t*t) h=t-1 := by
    unfold low
    change (t*t-1)/(t+1)=t-1
    have f : t*t-1=(t-1)*(t+1) := by
      rw [Nat.sub_mul,Nat.mul_add,one_mul]
      omega
    rw [f,Nat.mul_div_cancel _ (Nat.succ_pos _)]
  have highEq : high (t*t) h=t-1 := by
    have hdeg := (degrees (t*t) h (Nat.mul_pos ht ht)).2.2
    rw [lowEq] at hdeg
    change t*(t-1)+high (t*t) h=t*t-1 at hdeg
    rw [Nat.mul_sub,Nat.mul_one] at hdeg
    have hle : t≤t*t := by
      have z : 1*t≤t*t := Nat.mul_le_mul_right t (by omega)
      simpa only [one_mul] using z
    omega
  unfold message
  rw [q]
  change GJStalk.degree (t*t) h b+1=t
  cases b <;> simp only [GJStalk.degree,Bool.false_eq_true,if_false,if_true,lowEq,highEq] <;> omega

/-- The established degree ladder already supplies arbitrarily small
endpoint ratios. Large numerical ratios arise by complementing the
endpoints. This statement concerns dimensions before choosing a
compatible descended encoder for each complemented direction. -/
theorem ladder_small (r : ℕ) (hr : 10≤r) (i : Fin 4) :
    0≤endpointRatio (GJBase.sizes r) (ladderTwist r) i ∧
      endpointRatio (GJBase.sizes r) (ladderTwist r) i≤1/512 := by
  let h := ladderTwist r i
  let t : ℕ := 2^h
  have q : (2:ℚ)^(GJBase.sizes r i)=(t:ℚ)*(t:ℚ) := by
    change (2:ℚ)^(2*h)=(t:ℚ)*(t:ℚ)
    rw [Nat.mul_comm 2 h,pow_mul,pow_two]
    norm_cast
  unfold endpointRatio
  rw [ladder_message,ladder_message,q]
  have low : 1024≤t := by
    have le : 10≤h := hr.trans (Nat.le_add_right _ _)
    exact Nat.pow_le_pow_right (show 0<(2:ℕ) from by decide) le
  have b : (1024:ℚ)≤t := by exact_mod_cast low
  have t0 : 0≤(t:ℚ) := by positivity
  change 0≤((t:ℚ)+(t:ℚ))/((t:ℚ)*(t:ℚ)+1) ∧
    ((t:ℚ)+(t:ℚ))/((t:ℚ)*(t:ℚ)+1)≤1/512
  have den : 0 < (t:ℚ)*(t:ℚ)+1 := by positivity
  refine ⟨by positivity,(div_le_iff₀ den).2 ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right b t0]

theorem original_box_lower_nonpositive (a b c d : ℚ)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hc : 0≤c ∧ c≤1) (hd : 0≤d ∧ d≤1) :
    fourDimensionalLower a b c d≤0 := by
  have p : (1-a)*(1-b)*(1-c)*(1-d) ≤ 1 := by
    have h (x y : ℚ) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1) : 0≤x*y ∧ x*y≤1 :=
      ⟨mul_nonneg hx.1 hy.1,mul_le_one₀ hx.2 hy.1 hy.2⟩
    have A₁ : 0≤1-a ∧ 1-a≤1 := ⟨by linarith [ha.2],by linarith [ha.1]⟩
    have B₁ : 0≤1-b ∧ 1-b≤1 := ⟨by linarith [hb.2],by linarith [hb.1]⟩
    have C₁ : 0≤1-c ∧ 1-c≤1 := ⟨by linarith [hc.2],by linarith [hc.1]⟩
    have D₁ : 0≤1-d ∧ 1-d≤1 := ⟨by linarith [hd.2],by linarith [hd.1]⟩
    exact (h _ _ (h _ _ (h _ _ A₁ B₁) C₁) D₁).2
  have q : 1 ≤ e4 (2-a) (2-b) (2-c) (2-d) := by
    have h (x y : ℚ) (hx : 1≤x) (hy : 1≤y) : 1≤x*y := one_le_mul_of_one_le_of_one_le hx hy
    exact h _ _ (h _ _ (h _ _ (by linarith [ha.2]) (by linarith [hb.2]))
      (by linarith [hc.2])) (by linarith [hd.2])
  have z : 0≤e4 a b c d := mul_nonneg (mul_nonneg (mul_nonneg ha.1 hb.1) hc.1) hd.1
  have e : fourDimensionalLower a b c d =
      (1-a)*(1-b)*(1-c)*(1-d)-e4 a b c d-e4 (2-a) (2-b) (2-c) (2-d) := by
    unfold fourDimensionalLower e1 e2 e3 e4
    ring
  rw [e]
  linarith


/-- For the available degree ladder, complementing the endpoint
dimensions in axes two and three would put all four ratios in the
asymmetric box. The geometric realization of those complemented
encoders is a separate premise. -/
theorem ladder_mixed_arithmetic (r : ℕ) (hr : 10≤r) :
    let S := endpointRatio (GJBase.sizes r) (ladderTwist r)
    let a := S 0
    let b := S 1
    let c := 2-S 2
    let d := 2-S 3
    0 < paddedDegreeTwo a b c d ∧ 2/25 <
      fourDimensionalLower a b c d / paddedDegreeTwo a b c d := by
  intro S a b c d
  have h₂ := ladder_small r hr 2
  have h₃ := ladder_small r hr 3
  exact asymmetric_arithmetic a b c d (ladder_small r hr 0) (ladder_small r hr 1)
    ⟨by unfold c S; linarith [h₂.2],by unfold c S; linarith [h₂.1]⟩
    ⟨by unfold d S; linarith [h₃.2],by unfold d S; linarith [h₃.1]⟩

end MemoryProofs.GJRateProfile

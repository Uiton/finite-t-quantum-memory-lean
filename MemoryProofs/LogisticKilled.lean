import MemoryProofs.LogisticDirichlet

namespace MemoryProofs.LogisticKilled
open Finset MemoryProofs.LogisticSemigroup MemoryProofs.LogisticReturn MemoryProofs.LogisticDirichlet
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {S P : Type*} [Fintype S] [Fintype P]

def mask (live : S → Prop) [DecidablePred live] : Operator S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f x => if live x then f x else 0
      map_add' := fun f g => by funext x; by_cases h : live x <;> simp [h]
      map_smul' := fun a f => by funext x; by_cases h : live x <;> simp [h] }

theorem mask_apply (live : S → Prop) [DecidablePred live] (f : Obs S) (x : S) :
    mask live f x = if live x then f x else 0 := rfl

def killed (A : Operator S) (live : S → Prop) [DecidablePred live] : Operator S :=
  (mask live).comp (A.comp (mask live))

theorem killed_apply (A : Operator S) (live : S → Prop) [DecidablePred live] (f : Obs S) (x : S) :
    killed A live f x = if live x then A (mask live f) x else 0 := rfl

theorem killed_holding_positive (e : S → ℝ) (dest : P → S → S) (β : ℝ)
    (live : S → Prop) [DecidablePred live] (f : Obs S) (hf : 0 ≤ f) :
    0 ≤ (killed (generator e dest β) live+(Fintype.card P:ℝ) • 1) f := by
  have maskpos : 0 ≤ mask live f := fun x => by
    rw [mask_apply]
    split_ifs with hx
    · exact hf x
    · exact le_rfl
  intro x
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.one_apply,killed_apply]
  by_cases hx : live x
  · have h := holding_positive e dest β _ maskpos x
    simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.one_apply,mask_apply,if_pos hx]
      using h
  · simp only [if_neg hx,zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (hf x)

theorem semigroup_zero (A : Operator S) (f : Obs S) : semigroup A 0 f=f := by
  simp [semigroup]

/-- The killed semigroup leaves the off-band coordinates of its input
unchanged. In particular zero extension remains zero throughout. -/
theorem killed_outside (A : Operator S) (live : S → Prop) [DecidablePred live]
    (t : ℝ) (f : Obs S) (x : S) (hx : ¬live x) :
    semigroup (killed A live) t f x=f x := by
  let K := killed A live
  have hz (s : ℝ) : HasDerivAt (fun u => semigroup K u f x) 0 s := by
    have h := (ContinuousLinearMap.proj x : Obs S →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (semigroup_derivative K f s)
    change HasDerivAt _ (semigroup K s (K f) x) _ at h
    have comm := congrArg (fun Q : Operator S => Q f) (semigroup_comm K s).eq
    change K (semigroup K s f)=semigroup K s (K f) at comm
    rw [← comm,killed_apply,if_neg hx] at h
    exact h
  have eq := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  rwa [semigroup_zero] at eq

private theorem mask_fixed (live : S → Prop) [DecidablePred live] (f : Obs S)
    (supported : ∀ x, ¬live x → f x=0) : mask live f=f := by
  funext x
  by_cases h : live x <;> simp [mask_apply,h,supported]

/-- A killed Dirichlet lower bound gives exponential decay of the
weighted square mass of the zero-extended evolved observable. -/
theorem killed_mass_decay (e : S → ℝ) (dest : P → S → S) (β : ℝ)
    (live : S → Prop) [DecidablePred live] (γ : ℝ)
    (gap : ∀ f : Obs S, (∀ x, ¬live x → f x=0) →
      γ*squareMass (weight e β) f ≤ form e dest β f)
    (t : ℝ) (ht : 0 ≤ t) (f : Obs S) (supported : ∀ x, ¬live x → f x=0) :
    squareMass (weight e β) (semigroup (killed (generator e dest β) live) t f) ≤
      Real.exp (-2*γ*t)*squareMass (weight e β) f := by
  let A := generator e dest β
  let K := killed A live
  let F := fun t => semigroup K t f
  let q := fun t => squareMass (weight e β) (F t)
  have out (s : ℝ) (x : S) (hx : ¬live x) : F s x=0 :=
    (killed_outside A live s f x hx).trans (supported x hx)
  have dF (s : ℝ) (x : S) : HasDerivAt (fun t => F t x) (K (F s) x) s := by
    have h := (ContinuousLinearMap.proj x : Obs S →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (semigroup_derivative K f s)
    have comm := congrArg (fun Q : Operator S => Q f) (semigroup_comm K s).eq
    change K (F s)=semigroup K s (K f) at comm
    simpa only [← comm] using h
  have dq (s : ℝ) : HasDerivAt q (-2*form e dest β (F s)) s := by
    have d := HasDerivAt.sum (u := (univ : Finset S)) (fun x _ =>
      (((dF s x).pow 2).const_mul (weight e β x)))
    change HasDerivAt q _ s at d
    convert d using 1
    unfold form
    rw [show (-2:ℝ)*(-∑ x, weight e β x*F s x*generator e dest β (F s) x) =
      2*(∑ x, weight e β x*F s x*generator e dest β (F s) x) by ring, mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases hx : live x
    · rw [killed_apply,if_pos hx,mask_fixed live _ (out s)]
      norm_num
      ring
    · rw [out s x hx]
      norm_num
  have de (s : ℝ) : HasDerivAt (fun t => Real.exp (2*γ*t)) (Real.exp (2*γ*s)*(2*γ)) s := by
    simpa only [mul_one] using (((hasDerivAt_id s).const_mul (2*γ)).exp)
  have deriv (s : ℝ) := (de s).mul (dq s)
  have anti : Antitone (fun s => Real.exp (2*γ*s)*q s) := by
    apply antitone_of_deriv_nonpos (fun s => (deriv s).differentiableAt)
    intro s
    rw [(deriv s).deriv]
    have h := gap (F s) (out s)
    have le : 2*γ*q s+(-2*form e dest β (F s)) ≤ 0 := by dsimp only [q]; linarith
    calc
      _ = Real.exp (2*γ*s)*(2*γ*q s+(-2*form e dest β (F s))) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le le
  have bound := anti ht
  change Real.exp (2*γ*t)*q t ≤ Real.exp (2*γ*0)*q 0 at bound
  simp only [mul_zero,Real.exp_zero,one_mul] at bound
  have h : q t ≤ q 0 / Real.exp (2*γ*t) := (le_div_iff₀ (Real.exp_pos (2*γ*t))).mpr
    ((mul_comm (q t) (Real.exp (2*γ*t))).le.trans bound)
  change q t ≤ _
  rw [show -2*γ*t= -(2*γ*t) by ring,Real.exp_neg,← div_eq_inv_mul]
  simpa only [q,F,semigroup_zero] using h

/-- The pointwise survival bound used by the endpoint argument. An
individual Boltzmann weight is retained, before replacing it by a
uniform or cardinality bound. -/
theorem killed_survival (e : S → ℝ) (dest : P → S → S) (β : ℝ)
    (live : S → Prop) [DecidablePred live] (γ : ℝ)
    (gap : ∀ f : Obs S, (∀ x, ¬live x → f x=0) →
      γ*squareMass (weight e β) f ≤ form e dest β f)
    (t : ℝ) (ht : 0 ≤ t) (x : S) :
    semigroup (killed (generator e dest β) live) t (mask live 1) x ≤
      Real.exp (-γ*t)*Real.sqrt ((∑ y, weight e β y)/weight e β x) := by
  let w := weight e β
  let A := killed (generator e dest β) live
  let f := mask live (1:Obs S)
  let u := semigroup A t f
  have hf (y : S) (hy : ¬live y) : f y=0 := if_neg hy
  have bound := killed_mass_decay e dest β live γ gap t ht f hf
  have input : squareMass w f ≤ ∑ y, w y := by
    apply sum_le_sum
    intro y _
    by_cases hy : live y
    · simp [f,mask_apply,hy]
    · simpa only [hf y hy,zero_pow (by norm_num : 2 ≠ 0),mul_zero] using (weight_pos _ _ y).le
  have term : w x*(u x)^2 ≤ squareMass w u := single_le_sum
    (f := fun y => w y*(u y)^2)
    (fun y _ => mul_nonneg (weight_pos _ _ y).le (sq_nonneg _)) (mem_univ x)
  have combine : w x*(u x)^2 ≤ Real.exp (-2*γ*t)*(∑ y, w y) :=
    term.trans (bound.trans (mul_le_mul_of_nonneg_left input (Real.exp_pos _).le))
  change u x ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (div_nonneg (sum_nonneg fun y _ => (weight_pos _ _ y).le)
    (weight_pos _ _ x).le), ← Real.exp_nat_mul, ← mul_div_assoc, le_div_iff₀ (weight_pos _ _ x)]
  rw [show ((2:ℕ):ℝ)*(-γ*t)=-2*γ*t by push_cast; ring,mul_comm ((u x)^2)]
  exact combine

end
end MemoryProofs.LogisticKilled

import MemoryProofs.GJRateProfile

namespace MemoryProofs.GJShapePolynomial
open NumberField Polynomial Finset GJFaces GJFaceGeometry GJLayerCounts GJRateProfile GJChamberCounts
open scoped BigOperators Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000

def axisWeight (w : Fin 4 → Bool → ℚ) (i : Fin 4) : Option Bool → ℚ
  | none => 1
  | some b => w i b

def enumerator (w : Fin 4 → Bool → ℚ) : ℚ[X] :=
  ∑ m : Mask (Fin 4), monomial (directions m).card (∏ i, axisWeight w i (m i))

/-- The chamber-normalized parity masks factor independently. -/
theorem product_formula (w : Fin 4 → Bool → ℚ) :
    enumerator w = ∏ i : Fin 4, (X+C (w i false+w i true)) := by
  let f (i : Fin 4) (m : Option Bool) : ℚ[X] :=
    (if m=none then X else 1)*C (axisWeight w i m)
  have e (i : Fin 4) : (∑ b : Option Bool, f i b)=X+C (w i false+w i true) := by
    rw [Fintype.sum_option,Fintype.sum_bool]
    simp [f,axisWeight,add_comm]
  rw [← prod_congr rfl (fun i _ => e i),Finset.prod_univ_sum,Fintype.piFinset_univ]
  unfold enumerator
  apply Finset.sum_congr rfl
  intro m _
  simp only [f,Finset.prod_mul_distrib,← map_prod]
  have powers :
      (∏ i : Fin 4, (if m i=none then (X:ℚ[X]) else 1))=X^(directions m).card := by
    rw [← Finset.prod_filter]
    simp only [directions,Finset.prod_const]
  rw [powers,← C_mul_X_pow_eq_monomial,mul_comm]

theorem coeff_masks (w : Fin 4 → Bool → ℚ) (j : ℕ) :
    (enumerator w).coeff j = ∑ m : RankMasks j, ∏ i, axisWeight w i (m.val i) := by
  let p : Mask (Fin 4) → Prop := fun x => maskGrade x=(j:ℤ)
  have count : (∑ m ∈ Finset.univ.filter p, ∏ i, axisWeight w i (m i)) =
      ∑ m : RankMasks j, ∏ i, axisWeight w i (m.val i) :=
    Finset.sum_subtype _ (fun x => by simp [p]) _
  rw [← count,Finset.sum_filter]
  unfold enumerator
  rw [Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_monomial]
  have e : p m ↔ (directions m).card=j := by simp [p,maskGrade]
  by_cases h : (directions m).card=j
  · rw [if_pos h,if_pos (e.mpr h)]
  · rw [if_neg h,if_neg (fun hp => h (e.mp hp))]

def normalizedEdge (d tw : Fin 4 → ℕ) (dual : Bool) (i : Fin 4) (b : Bool) : ℚ :=
  (((if dual then (2^d i+1)-message d tw i b else message d tw i b : ℕ)) : ℚ)/(2^d i+1)

theorem mask_ratio_factor (d tw : Fin 4 → ℕ) (dual : Bool) (m : Mask (Fin 4)) :
    (weight d tw dual m : ℚ)/starSize d m =
      ∏ i, axisWeight (normalizedEdge d tw dual) i (m i) := by
  unfold weight starSize
  simp only [Nat.cast_prod,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases m i <;> simp [axisWeight,normalizedEdge]

theorem endpoint_edge_sum (d tw : Fin 4 → ℕ) (dual : Bool) (i : Fin 4) :
    normalizedEdge d tw dual i false + normalizedEdge d tw dual i true =
      if dual then 2-endpointRatio d tw i else endpointRatio d tw i := by
  have n (b : Bool) : message d tw i b≤2^d i+1 := by
    have h := messages_le_length d tw i
    cases b <;> omega
  have z : (2^d i+1 : ℚ)≠0 := by positivity
  cases dual
  · simp [normalizedEdge,endpointRatio,add_div]
  · simp only [normalizedEdge,if_true,endpointRatio]
    rw [Nat.cast_sub (n false),Nat.cast_sub (n true)]
    push_cast
    field_simp
    ring

theorem expand_four (a b c d : ℚ) :
    (X+C a)*(X+C b)*(X+C c)*(X+C d) =
      X^4+C (e1 a b c d)*X^3+C (e2 a b c d)*X^2+C (e3 a b c d)*X+C (e4 a b c d) := by
  simp only [e1,e2,e3,e4,map_add,map_mul]
  ring


section Actual
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

def ratio (d tw : Fin 4 → ℕ) (dual : Bool) (i : Fin 4) : ℚ :=
  if dual then 2-endpointRatio d tw i else endpointRatio d tw i

include hn in
/-- Exact normalized layer counts as coefficients of the same four
factors for every positive level. -/
theorem actual_coeff (dual : Bool) (j : ℕ) :
    (shapeSum A ev (n:=n) tw dual j : ℚ) =
      (Nat.card (GJChamberCounts.Chamber A ev (n:=n)) : ℚ) *
        (∏ i : Fin 4, (X + C (ratio d tw dual i))).coeff j := by
  rw [normalized_counts A ev (n:=n) tw hn]
  have h : (∑ m : RankMasks j, (weight d tw dual m.val : ℚ)/GJChamberCounts.starSize d m.val) =
      ∑ m : RankMasks j, ∏ i, axisWeight (normalizedEdge d tw dual) i (m.val i) := by
    apply Finset.sum_congr rfl
    intro m _
    exact mask_ratio_factor d tw dual m.val
  rw [h,← coeff_masks (normalizedEdge d tw dual) j,product_formula]
  simp only [endpoint_edge_sum,ratio]

include hn in
theorem actual_expanded (dual : Bool) (j : ℕ) :
    let S := ratio d tw dual
    (shapeSum A ev (n:=n) tw dual j : ℚ) =
      (Nat.card (GJChamberCounts.Chamber A ev (n:=n)) : ℚ) *
        (X^4+C (e1 (S 0) (S 1) (S 2) (S 3))*X^3+
          C (e2 (S 0) (S 1) (S 2) (S 3))*X^2+
          C (e3 (S 0) (S 1) (S 2) (S 3))*X+C (e4 (S 0) (S 1) (S 2) (S 3))).coeff j := by
  dsimp only
  rw [actual_coeff A ev hn tw,Fin.prod_univ_four,expand_four]

end Actual

end
end MemoryProofs.GJShapePolynomial

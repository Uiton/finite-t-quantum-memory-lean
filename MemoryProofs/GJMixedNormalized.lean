import MemoryProofs.GJMixedMiddle

namespace MemoryProofs.GJMixedNormalized
open NumberField Polynomial GJFaces GJChamberCounts GJMixedCounts
open GJLayerCounts (RankMasks)
open GJRateProfile
open GJShapePolynomial (axisWeight normalizedEdge coeff_masks product_formula expand_four endpoint_edge_sum)
open GJMixedMiddle
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq

local notation "N" => (Nat.card (Chamber A ev (n:=n)) : ℚ)
local notation "P" => chainDim A ev (n:=n) mode tw
local notation "B" => betti A ev hn mode tw

def ratio (d tw : Fin 4 → ℕ) (mode : Fin 4 → Bool) (dual : Bool) (i : Fin 4) : ℚ :=
  GJShapePolynomial.ratio d tw (Bool.xor dual (mode i)) i

theorem ratio_dual (i : Fin 4) : ratio d tw mode true i=2-ratio d tw mode false i := by
  cases h : mode i <;> simp [ratio,h,GJShapePolynomial.ratio]

private theorem mask_ratio_factor (d tw : Fin 4 → ℕ) (mode : Fin 4 → Bool)
    (dual : Bool) (m : Mask (Fin 4)) :
    (weight d tw mode dual m : ℚ)/starSize d m =
      ∏ i, axisWeight (fun i => normalizedEdge d tw (Bool.xor dual (mode i)) i) i (m i) := by
  unfold weight starSize
  simp only [Nat.cast_prod,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases m i <;> simp [axisWeight,normalizedEdge,endpointDim]

include hn in
theorem actual_coeff (dual : Bool) (j : ℕ) :
    (shapeSum A ev (n:=n) mode tw dual j : ℚ) =
      N * (∏ i : Fin 4, (X + C (ratio d tw mode dual i))).coeff j := by
  rw [normalized_counts A ev (n:=n) mode tw hn]
  have h : (∑ m : RankMasks j, (weight d tw mode dual m.val : ℚ)/starSize d m.val) =
      ∑ m : RankMasks j, ∏ i, axisWeight
        (fun i => normalizedEdge d tw (Bool.xor dual (mode i)) i) i (m.val i) := by
    apply Finset.sum_congr rfl
    intro m _
    exact mask_ratio_factor d tw mode dual m.val
  rw [h,← coeff_masks _ j,product_formula]
  simp only [endpoint_edge_sum,ratio,GJShapePolynomial.ratio]

include hn in
theorem actual_expanded (dual : Bool) (j : ℕ) :
    let S := ratio d tw mode dual
    (shapeSum A ev (n:=n) mode tw dual j : ℚ) =
      N * (X^4+C (e1 (S 0) (S 1) (S 2) (S 3))*X^3+
        C (e2 (S 0) (S 1) (S 2) (S 3))*X^2+
        C (e3 (S 0) (S 1) (S 2) (S 3))*X+C (e4 (S 0) (S 1) (S 2) (S 3))).coeff j := by
  dsimp only
  rw [actual_coeff A ev hn mode tw,Fin.prod_univ_four,expand_four]


private theorem chain_formula (j : ℤ) :
    P j=shapeSum A ev (n:=n) mode tw false j := by
  unfold chainDim
  rw [← Nat.card_eq_fintype_card,primal_count A ev mode tw j]

include hn in
/-- Exact dimensions in degrees zero through four of the physical
complex and the two retained dual layers used in the padding formula. -/
theorem dimensions :
    let S := ratio d tw mode false
    let T := fun i => 2-S i
    (P 0 : ℚ)=N*e4 (S 0) (S 1) (S 2) (S 3) ∧
    (P 1 : ℚ)=N*e3 (S 0) (S 1) (S 2) (S 3) ∧
    (P 2 : ℚ)=N*e2 (S 0) (S 1) (S 2) (S 3) ∧
    (P 3 : ℚ)=N*e1 (S 0) (S 1) (S 2) (S 3) ∧
    (P 4 : ℚ)=N ∧
    (shapeSum A ev (n:=n) mode tw true 0 : ℚ)=N*e4 (T 0) (T 1) (T 2) (T 3) ∧
    (shapeSum A ev (n:=n) mode tw true 2 : ℚ)=N*e2 (T 0) (T 1) (T 2) (T 3) := by
  dsimp only
  simp only [chain_formula A ev mode tw]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [ratio_dual,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn mode tw false 0
  · simpa [ratio_dual,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn mode tw false 1
  · simpa [ratio_dual,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn mode tw false 2
  · simpa [ratio_dual,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn mode tw false 3
  · simpa [ratio_dual,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn mode tw false 4
  · simpa [ratio_dual,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn mode tw true 0
  · simpa [ratio_dual,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn mode tw true 2

theorem normalized_middle_lower :
    N*fourDimensionalLower (ratio d tw mode false 0) (ratio d tw mode false 1)
      (ratio d tw mode false 2) (ratio d tw mode false 3) ≤ (B 2 : ℚ) := by
  have l := middle_lower A ev hn mode tw
  have add : P 2+P 4≤B 2+(P 1+P 3+shapeSum A ev (n:=n) mode tw true 0) := by omega
  have add' : (P 2 : ℚ)+P 4 ≤ (B 2 : ℚ)+((P 1 : ℚ)+P 3+shapeSum A ev (n:=n) mode tw true 0) := by
    exact_mod_cast add
  obtain ⟨_,a,b,c,t,k,_⟩ := dimensions A ev hn mode tw
  rw [a,b,c,t,k] at add'
  unfold fourDimensionalLower
  nlinarith only [add']

end
end MemoryProofs.GJMixedNormalized

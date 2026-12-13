import MemoryProofs.GJShapePolynomial
import MemoryProofs.GJMiddleHomology

namespace MemoryProofs.GJNormalizedHomology
open NumberField Polynomial GJFaces GJChamberCounts GJLayerCounts
open GJRateProfile GJShapePolynomial GJMiddleHomology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq

local notation "N" => (Nat.card (Chamber A ev (n:=n)) : ℚ)
local notation "P" => chainDim A ev (n:=n) tw
local notation "B" => betti A ev hn tw

private theorem chain_formula (j : ℤ) :
    P j=shapeSum A ev (n:=n) tw false j := by
  unfold chainDim
  rw [← Nat.card_eq_fintype_card,primal_count A ev tw j]

include hn in
/-- Exact dimensions in degrees zero through four of the physical
complex and the two retained dual layers used in the padding formula. -/
theorem dimensions :
    let S := endpointRatio d tw
    let T := fun i => 2-S i
    (P 0 : ℚ)=N*e4 (S 0) (S 1) (S 2) (S 3) ∧
    (P 1 : ℚ)=N*e3 (S 0) (S 1) (S 2) (S 3) ∧
    (P 2 : ℚ)=N*e2 (S 0) (S 1) (S 2) (S 3) ∧
    (P 3 : ℚ)=N*e1 (S 0) (S 1) (S 2) (S 3) ∧
    (P 4 : ℚ)=N ∧
    (shapeSum A ev (n:=n) tw true 0 : ℚ)=N*e4 (T 0) (T 1) (T 2) (T 3) ∧
    (shapeSum A ev (n:=n) tw true 2 : ℚ)=N*e2 (T 0) (T 1) (T 2) (T 3) := by
  dsimp only
  simp only [chain_formula A ev tw]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [ratio,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn tw false 0
  · simpa [ratio,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn tw false 1
  · simpa [ratio,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn tw false 2
  · simpa [ratio,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn tw false 3
  · simpa [ratio,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn tw false 4
  · simpa [ratio,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn tw true 0
  · simpa [ratio,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
      using actual_expanded A ev hn tw true 2

theorem normalized_middle_lower :
    N*fourDimensionalLower (endpointRatio d tw 0) (endpointRatio d tw 1)
      (endpointRatio d tw 2) (endpointRatio d tw 3) ≤ (B 2 : ℚ) := by
  have l := middle_lower A ev hn tw
  have add : P 2+P 4≤B 2+(P 1+P 3+shapeSum A ev (n:=n) tw true 0) := by omega
  have add' : (P 2 : ℚ)+P 4 ≤ (B 2 : ℚ)+((P 1 : ℚ)+P 3+shapeSum A ev (n:=n) tw true 0) := by
    exact_mod_cast add
  obtain ⟨_,a,b,c,t,k,_⟩ := dimensions A ev hn tw
  rw [a,b,c,t,k] at add'
  unfold fourDimensionalLower
  nlinarith only [add']

/-- The actual alternating sum is specified by the chamber count
and the endpoint ratios, before computing the individual Betti numbers. -/
theorem euler_factor :
    (B 0 : ℚ)-B 1+B 2-B 3+B 4 =
      N*(1-endpointRatio d tw 0)*(1-endpointRatio d tw 1)*
        (1-endpointRatio d tw 2)*(1-endpointRatio d tw 3) := by
  have h := euler_actual A ev hn tw
  have eq : (P 0 : ℚ)-P 1+P 2-P 3+P 4 = (B 0 : ℚ)-B 1+B 2-B 3+B 4 := by
    exact_mod_cast h
  rw [← eq]
  obtain ⟨a,b,c,d₀,t,_,_⟩ := dimensions A ev hn tw
  rw [a,b,c,d₀,t]
  unfold e1 e2 e3 e4
  ring

end
end MemoryProofs.GJNormalizedHomology

import MemoryProofs.GJMixedRate
import MemoryProofs.GJBinaryHomology

namespace MemoryProofs.GJMixedBinary
open NumberField GJFaces GJCoefficients CSSDegreeHomology
open GJBinaryHomology (binaryWindow binary_homology_dim)
open GJMixedHomology GJMixedMiddle GJMixedRate GJRateProfile
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem actual_binary_dimension (j : ℤ) :
    Module.finrank (ZMod 2) (Homology (binaryWindow (physicalWindow A ev hn mode tw j))) =
      commonDegree d * betti A ev hn mode tw j := by
  simpa only [GaloisField.finrank 2 (common_pos A).ne',betti] using
    binary_homology_dim (physicalWindow A ev hn mode tw j)

def binarySize : ℕ := commonDegree d * paddedSize A ev (n:=n) mode tw

variable {r : ℕ} (D : GJBase.Data (Fin 4) (GJBase.sizes r) K)
  (evenD : ∀ i, Even (GJBase.sizes r i)) [Fintype (Table D evenD n)]

/-- Restriction of scalars multiplies the middle homology and the
coordinate budget by the same positive factor. -/
theorem actual_binary_rate (hn : 1≤n) (hr : 10≤r) :
    0 < binarySize D evenD (n:=n) ladderMode (ladderTwist r) ∧
    (2/25 : ℚ) <
      (Module.finrank (ZMod 2) (Homology
        (binaryWindow (physicalWindow D evenD hn ladderMode (ladderTwist r) 2))) : ℚ) /
      binarySize D evenD (n:=n) ladderMode (ladderTwist r) := by
  obtain ⟨pos,h⟩ := actual_middle_rate D evenD hn hr
  have deg := common_pos D
  have nz : (commonDegree (GJBase.sizes r) : ℚ)≠0 := by exact_mod_cast deg.ne'
  refine ⟨Nat.mul_pos deg pos,?_⟩
  rw [actual_binary_dimension,binarySize,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ nz]
  exact h

/-- One arithmetic four-place witness works at every positive congruence
level. Finiteness of its face tables follows from the quotient construction. -/
theorem four_place_binary_rate (r : ℕ) (hr : 10≤r) :
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T,
    ∃ D : GJBase.Data (Fin 4) (GJBase.sizes r) T,
    ∃ ev : ∀ i, Even (GJBase.sizes r i),
    ∀ n (hn : 1≤n), ∃ _ : Fintype (Table D ev n),
    0 < binarySize D ev (n:=n) ladderMode (ladderTwist r) ∧
    (2/25 : ℚ) <
      (Module.finrank (ZMod 2) (Homology
        (binaryWindow (physicalWindow D ev hn ladderMode (ladderTwist r) 2))) : ℚ) /
      binarySize D ev (n:=n) ladderMode (ladderTwist r) := by
  obtain ⟨T,ft,nt,D,_⟩ := GJRamification.four_places r (by omega)
  let ev : ∀ i, Even (GJBase.sizes r i) := fun i => even_two.mul_right _
  refine ⟨T,ft,nt,D,ev,fun n hn => ?_⟩
  letI : Finite (Table D ev n) := (GJFaces.reps D ev n hn).1
  letI : Fintype (Table D ev n) := Fintype.ofFinite _
  exact ⟨inferInstance,actual_binary_rate D ev hn hr⟩

end
end MemoryProofs.GJMixedBinary

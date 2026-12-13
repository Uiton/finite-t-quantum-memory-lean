import MemoryProofs.GJGradedHomology
import Mathlib.LinearAlgebra.Dimension.Free

namespace MemoryProofs.GJBinaryHomology
open NumberField GJCoefficients GJBase GJFaces CSSDegreeHomology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

section Restriction
variable {F X V W : Type*} [Field F] [Algebra (ZMod 2) F]
  [AddCommGroup X] [Module F X] [Module (ZMod 2) X] [IsScalarTower (ZMod 2) F X]
  [AddCommGroup V] [Module F V] [Module (ZMod 2) V] [IsScalarTower (ZMod 2) F V]
  [AddCommGroup W] [Module F W] [Module (ZMod 2) W] [IsScalarTower (ZMod 2) F W]

def binaryWindow (C : Window F X V W) : Window (ZMod 2) X V W where
  up := C.up.restrictScalars (ZMod 2)
  down := C.down.restrictScalars (ZMod 2)
  square := by
    apply LinearMap.ext
    intro x
    have eq := congrFun (congrArg DFunLike.coe C.square) x
    exact eq

/-- Restricting scalars commutes with the cycle and boundary quotient. -/
def binaryQuotient (C : Window F X V W) :
    Homology (binaryWindow C) ≃ₗ[ZMod 2] Homology C :=
  Submodule.Quotient.restrictScalarsEquiv (ZMod 2) (LinearMap.range (intoCycles C))

theorem binary_homology_dim (C : Window F X V W) :
    Module.finrank (ZMod 2) (Homology (binaryWindow C)) =
      Module.finrank (ZMod 2) F * Module.finrank F (Homology C) :=
  (binaryQuotient C).finrank_eq.trans (Module.finrank_mul_finrank (ZMod 2) F (Homology C)).symm

end Restriction

section Actual

open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem actual_binary_dimension (j : ℤ) :
    Module.finrank (ZMod 2) (Homology (binaryWindow (GJGradedHomology.physicalWindow A ev hn tw j))) =
      commonDegree d * Module.finrank (Coeff d) (Homology (GJGradedHomology.physicalWindow A ev hn tw j)) := by
  simpa only [GaloisField.finrank 2 (common_pos A).ne'] using
    binary_homology_dim (GJGradedHomology.physicalWindow A ev hn tw j)

theorem actual_chain_binary (j : ℤ) :
    Module.finrank (ZMod 2)
      (Layer (GJFlagDegree.aGrade A ev (n:=n) tw) j → Coeff d) =
      commonDegree d * Fintype.card (Layer (GJFlagDegree.aGrade A ev (n:=n) tw) j) := by
  rw [← Module.finrank_mul_finrank (ZMod 2) (Coeff d),
    GaloisField.finrank 2 (common_pos A).ne',Module.finrank_fintype_fun_eq_card]

end Actual
end
end MemoryProofs.GJBinaryHomology

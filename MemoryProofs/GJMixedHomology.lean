import MemoryProofs.GJMixedDegree
import MemoryProofs.CSSDegreeHomology

namespace MemoryProofs.GJMixedHomology
open NumberField GJFaces GJMixedDegree CSSDegreeHomology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide

def physicalWindow (j : ℤ) :=
  matrixWindow (aGrade A ev (n:=n) mode tw) j (GJMixedTransfer.physical A ev mode tw)
    (physical_degree A ev mode tw) (GJMixedTransfer.physical_square A ev hn mode tw)

def dualWindow (j : ℤ) :=
  matrixWindow (bGrade A ev (n:=n) mode tw) j (GJMixedTransfer.dualMatrix A ev hn mode tw)
    (dual_degree A ev hn mode tw) (GJMixedTransfer.dual_square A ev hn mode tw)

/-- At physical degree j the two actual transfers induce inverse
maps on cycles modulo boundaries. The dual window is in cochain
degree 4-j and uses the retained bases of the intrinsic dual stalks. -/
def actualDegreeHomology (j : ℤ) :
    Homology (physicalWindow A ev hn mode tw j) ≃ₗ[GJCoefficients.Coeff d]
      Homology (dualWindow A ev hn mode tw j) := by
  obtain ⟨fc,gc,ha,hb⟩ := transfer_equations A ev hn mode tw
  exact matrixEquivalence (aGrade A ev (n:=n) mode tw) (bGrade A ev (n:=n) mode tw) j
    (GJMixedTransfer.physical A ev mode tw) (GJMixedTransfer.dualMatrix A ev hn mode tw)
    (forward A ev hn mode tw) (backward A ev hn mode tw) (homA A ev hn mode tw) (homB A ev hn mode tw)
    (physical_degree A ev mode tw) (dual_degree A ev hn mode tw)
    (forward_degree A ev hn mode tw) (backward_degree A ev hn mode tw)
    (homA_degree A ev hn mode tw) (homB_degree A ev hn mode tw)
    (GJMixedTransfer.physical_square A ev hn mode tw) (GJMixedTransfer.dual_square A ev hn mode tw) fc gc ha hb


/-- The cardinality of a layer gives its ambient dimension. Computing
the homology dimension additionally requires the ranks of both adjacent maps. -/
theorem physical_dimension (j : ℤ) :
    Module.finrank (GJCoefficients.Coeff d) (Homology (physicalWindow A ev hn mode tw j)) +
      Module.finrank (GJCoefficients.Coeff d) (LinearMap.range (physicalWindow A ev hn mode tw j).up) +
      Module.finrank (GJCoefficients.Coeff d) (LinearMap.range (physicalWindow A ev hn mode tw j).down) =
      Fintype.card (Layer (aGrade A ev (n:=n) mode tw) j) := by
  have h := finrank_formula (physicalWindow A ev hn mode tw j)
  rw [Module.finrank_fintype_fun_eq_card] at h
  exact h

end
end MemoryProofs.GJMixedHomology

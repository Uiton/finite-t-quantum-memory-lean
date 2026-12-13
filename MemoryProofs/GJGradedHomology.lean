import MemoryProofs.GJFlagDegree
import MemoryProofs.CSSDegreeHomology

namespace MemoryProofs.GJGradedHomology
open NumberField GJFaces GJFlagDegree CSSDegreeHomology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJAnchorRetraction.localRetainedFinite GJAnchorRetraction.localRetainedDecide

def physicalWindow (j : ℤ) :=
  matrixWindow (aGrade A ev (n:=n) tw) j (GJFlagHomology.physical A ev tw)
    (physical_degree A ev tw) (GJFlagHomology.physical_square A ev hn tw)

def dualWindow (j : ℤ) :=
  matrixWindow (bGrade A ev (n:=n) tw) j (GJDualStalk.bMatrix A ev hn tw)
    (dual_degree A ev hn tw) (GJFlagHomology.b_square A ev hn tw)

/-- At physical degree j the two actual transfers induce inverse
maps on cycles modulo boundaries. The dual window is in cochain
degree 4-j and uses the retained bases of the intrinsic dual stalks. -/
def actualDegreeHomology (j : ℤ) :
    Homology (physicalWindow A ev hn tw j) ≃ₗ[GJCoefficients.Coeff d]
      Homology (dualWindow A ev hn tw j) := by
  obtain ⟨fc,gc,ha,hb⟩ := transfer_equations A ev hn tw
  exact matrixEquivalence (aGrade A ev (n:=n) tw) (bGrade A ev (n:=n) tw) j
    (GJFlagHomology.physical A ev tw) (GJDualStalk.bMatrix A ev hn tw)
    (forward A ev hn tw) (backward A ev hn tw) (homA A ev hn tw) (homB A ev hn tw)
    (physical_degree A ev tw) (dual_degree A ev hn tw)
    (forward_degree A ev hn tw) (backward_degree A ev hn tw)
    (homA_degree A ev hn tw) (homB_degree A ev hn tw)
    (GJFlagHomology.physical_square A ev hn tw) (GJFlagHomology.b_square A ev hn tw) fc gc ha hb


/-- The cardinality of a layer gives its ambient dimension. Computing
the homology dimension additionally requires the ranks of both adjacent maps. -/
theorem physical_dimension (j : ℤ) :
    Module.finrank (GJCoefficients.Coeff d) (Homology (physicalWindow A ev hn tw j)) +
      Module.finrank (GJCoefficients.Coeff d) (LinearMap.range (physicalWindow A ev hn tw j).up) +
      Module.finrank (GJCoefficients.Coeff d) (LinearMap.range (physicalWindow A ev hn tw j).down) =
      Fintype.card (Layer (aGrade A ev (n:=n) tw) j) := by
  have h := finrank_formula (physicalWindow A ev hn tw j)
  rw [Module.finrank_fintype_fun_eq_card] at h
  exact h

end
end MemoryProofs.GJGradedHomology

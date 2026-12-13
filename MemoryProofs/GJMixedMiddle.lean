import MemoryProofs.GJMixedCounts
import MemoryProofs.GJMixedHomology

namespace MemoryProofs.GJMixedMiddle
open NumberField Matrix GJFaces GJFaceGeometry GJCoefficients GJMixedDegree
open GJMixedHomology CSSDegreeHomology GJMixedCounts
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 165000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide

local notation "𝔽" => Coeff d

def chainDim (j : ℤ) : ℕ := Fintype.card (Layer (aGrade A ev (n:=n) mode tw) j)

def betti (j : ℤ) : ℕ :=
  Module.finrank 𝔽 (Homology (physicalWindow A ev hn mode tw j))

def boundaryMatrix (j : ℤ) :=
  slice (GJMixedTransfer.physical A ev (n:=n) mode tw) (aGrade A ev (n:=n) mode tw) (aGrade A ev (n:=n) mode tw) (j-1) j

def boundaryRank (j : ℤ) : ℕ := (boundaryMatrix A ev (n:=n) mode tw j).rank

theorem degree_balance (j : ℤ) :
    betti A ev hn mode tw j+boundaryRank A ev (n:=n) mode tw (j+1)+boundaryRank A ev (n:=n) mode tw j=chainDim A ev (n:=n) mode tw j := by
  have h := physical_dimension A ev hn mode tw j
  have eq : j+1-1=j := by omega
  let M := GJMixedTransfer.physical A ev (n:=n) mode tw
  let g := aGrade A ev (n:=n) mode tw
  change betti A ev hn mode tw j+(slice M g g j (j+1)).rank+
    boundaryRank A ev (n:=n) mode tw j=chainDim A ev (n:=n) mode tw j at h
  have E : boundaryRank A ev (n:=n) mode tw (j+1)=(slice M g g j (j+1)).rank := by
    change (slice M g g (j+1-1) (j+1)).rank=(slice M g g j (j+1)).rank
    rw [eq]
  rw [E]
  exact h

omit [Fintype (Table A ev n)] in
theorem grade_bounds (x : GJFlagRetraction.Retained A ev (GJMixedActual.StalkIndex A ev (n:=n) mode tw)) :
    0≤aGrade A ev (n:=n) mode tw x ∧ aGrade A ev (n:=n) mode tw x≤4 := by
  have e : rank A ev x.1≤4 := rank_bound A ev x.1
  unfold aGrade
  omega

theorem bottom_rank : boundaryRank A ev (n:=n) mode tw 0=0 := by
  have h : boundaryMatrix A ev (n:=n) mode tw 0=0 := by
    ext x y
    have e := (grade_bounds A ev mode tw x.val).1
    rw [x.property] at e
    omega
  rw [boundaryRank,h,Matrix.rank_zero]

theorem above_top_rank : boundaryRank A ev (n:=n) mode tw 5=0 := by
  have h : boundaryMatrix A ev (n:=n) mode tw 5=0 := by
    ext x y
    have e := (grade_bounds A ev mode tw y.val).2
    rw [y.property] at e
    omega
  rw [boundaryRank,h,Matrix.rank_zero]

theorem top_rank :
    boundaryRank A ev (n:=n) mode tw 4+betti A ev hn mode tw 4=chainDim A ev (n:=n) mode tw 4 := by
  have h := degree_balance A ev hn mode tw 4
  change betti A ev hn mode tw 4+boundaryRank A ev (n:=n) mode tw 5+boundaryRank A ev (n:=n) mode tw 4=_ at h
  rw [above_top_rank A ev mode tw,add_zero,add_comm] at h
  exact h

theorem dual_top_bound :
    betti A ev hn mode tw 4 ≤ shapeSum A ev (n:=n) mode tw true 0 := by
  have eq := (actualDegreeHomology A ev hn mode tw 4).finrank_eq
  have dim := finrank_formula (dualWindow A ev hn mode tw 4)
  rw [Module.finrank_fintype_fun_eq_card,← Nat.card_eq_fintype_card,dual_count A ev mode tw 4] at dim
  change Module.finrank 𝔽 (Homology (dualWindow A ev hn mode tw 4)) +
    Module.finrank 𝔽 (LinearMap.range (dualWindow A ev hn mode tw 4).up) +
    Module.finrank 𝔽 (LinearMap.range (dualWindow A ev hn mode tw 4).down) =
      shapeSum A ev (n:=n) mode tw true 0 at dim
  change betti A ev hn mode tw 4=Module.finrank 𝔽 (Homology (dualWindow A ev hn mode tw 4)) at eq
  omega

/-- A middle-layer lower bound obtained by using the rank budget
in degree three and the dual cap on top physical homology. -/
theorem middle_lower :
    chainDim A ev (n:=n) mode tw 2+chainDim A ev (n:=n) mode tw 4 -
      (chainDim A ev (n:=n) mode tw 1+chainDim A ev (n:=n) mode tw 3+shapeSum A ev (n:=n) mode tw true 0) ≤ betti A ev hn mode tw 2 := by
  have upper2 : boundaryRank A ev (n:=n) mode tw 2≤chainDim A ev (n:=n) mode tw 1 :=
    (boundaryMatrix A ev (n:=n) mode tw 2).rank_le_card_height
  have three := degree_balance A ev hn mode tw 3
  have two := degree_balance A ev hn mode tw 2
  change betti A ev hn mode tw 3+boundaryRank A ev (n:=n) mode tw 4+boundaryRank A ev (n:=n) mode tw 3=_ at three
  change betti A ev hn mode tw 2+boundaryRank A ev (n:=n) mode tw 3+boundaryRank A ev (n:=n) mode tw 2=_ at two
  have h4 := top_rank A ev hn mode tw
  have cap := dual_top_bound A ev hn mode tw
  omega

end
end MemoryProofs.GJMixedMiddle

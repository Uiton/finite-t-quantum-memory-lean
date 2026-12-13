import MemoryProofs.GJLayerCounts
import MemoryProofs.MatrixRankReplay

namespace MemoryProofs.GJMiddleHomology
open NumberField Matrix GJFaces GJFaceGeometry GJCoefficients GJFlagDegree
open GJGradedHomology CSSDegreeHomology GJLayerCounts
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 165000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJAnchorRetraction.localRetainedFinite GJAnchorRetraction.localRetainedDecide

local notation "𝔽" => Coeff d

def chainDim (j : ℤ) : ℕ := Fintype.card (Layer (aGrade A ev (n:=n) tw) j)

def betti (j : ℤ) : ℕ :=
  Module.finrank 𝔽 (Homology (physicalWindow A ev hn tw j))

def boundaryMatrix (j : ℤ) :=
  slice (GJFlagHomology.physical A ev (n:=n) tw) (aGrade A ev (n:=n) tw) (aGrade A ev (n:=n) tw) (j-1) j

def boundaryRank (j : ℤ) : ℕ := (boundaryMatrix A ev (n:=n) tw j).rank

theorem degree_balance (j : ℤ) :
    betti A ev hn tw j+boundaryRank A ev (n:=n) tw (j+1)+boundaryRank A ev (n:=n) tw j=chainDim A ev (n:=n) tw j := by
  have h := physical_dimension A ev hn tw j
  have eq : j+1-1=j := by omega
  let M := GJFlagHomology.physical A ev (n:=n) tw
  let g := aGrade A ev (n:=n) tw
  change betti A ev hn tw j+(slice M g g j (j+1)).rank+
    boundaryRank A ev (n:=n) tw j=chainDim A ev (n:=n) tw j at h
  have E : boundaryRank A ev (n:=n) tw (j+1)=(slice M g g j (j+1)).rank := by
    change (slice M g g (j+1-1) (j+1)).rank=(slice M g g j (j+1)).rank
    rw [eq]
  rw [E]
  exact h

omit [Fintype (Table A ev n)] in
theorem grade_bounds (x : GJFlagRetraction.Retained A ev (GJVerticalMatrix.StalkIndex A ev (n:=n) tw)) :
    0≤aGrade A ev (n:=n) tw x ∧ aGrade A ev (n:=n) tw x≤4 := by
  have e : rank A ev x.1≤4 := rank_bound A ev x.1
  unfold aGrade
  omega

theorem bottom_rank : boundaryRank A ev (n:=n) tw 0=0 := by
  have h : boundaryMatrix A ev (n:=n) tw 0=0 := by
    ext x y
    have e := (grade_bounds A ev tw x.val).1
    rw [x.property] at e
    omega
  rw [boundaryRank,h,Matrix.rank_zero]

theorem above_top_rank : boundaryRank A ev (n:=n) tw 5=0 := by
  have h : boundaryMatrix A ev (n:=n) tw 5=0 := by
    ext x y
    have e := (grade_bounds A ev tw y.val).2
    rw [y.property] at e
    omega
  rw [boundaryRank,h,Matrix.rank_zero]

theorem top_rank :
    boundaryRank A ev (n:=n) tw 4+betti A ev hn tw 4=chainDim A ev (n:=n) tw 4 := by
  have h := degree_balance A ev hn tw 4
  change betti A ev hn tw 4+boundaryRank A ev (n:=n) tw 5+boundaryRank A ev (n:=n) tw 4=_ at h
  rw [above_top_rank A ev tw,add_zero,add_comm] at h
  exact h

theorem dual_top_bound :
    betti A ev hn tw 4 ≤ shapeSum A ev (n:=n) tw true 0 := by
  have eq := (actualDegreeHomology A ev hn tw 4).finrank_eq
  have dim := finrank_formula (dualWindow A ev hn tw 4)
  rw [Module.finrank_fintype_fun_eq_card,← Nat.card_eq_fintype_card,dual_count A ev tw 4] at dim
  change Module.finrank 𝔽 (Homology (dualWindow A ev hn tw 4)) +
    Module.finrank 𝔽 (LinearMap.range (dualWindow A ev hn tw 4).up) +
    Module.finrank 𝔽 (LinearMap.range (dualWindow A ev hn tw 4).down) =
      shapeSum A ev (n:=n) tw true 0 at dim
  change betti A ev hn tw 4=Module.finrank 𝔽 (Homology (dualWindow A ev hn tw 4)) at eq
  omega

/-- A middle-layer lower bound obtained by using the rank budget
in degree three and the dual cap on top physical homology. -/
theorem middle_lower :
    chainDim A ev (n:=n) tw 2+chainDim A ev (n:=n) tw 4 -
      (chainDim A ev (n:=n) tw 1+chainDim A ev (n:=n) tw 3+shapeSum A ev (n:=n) tw true 0) ≤ betti A ev hn tw 2 := by
  have upper2 : boundaryRank A ev (n:=n) tw 2≤chainDim A ev (n:=n) tw 1 :=
    (boundaryMatrix A ev (n:=n) tw 2).rank_le_card_height
  have three := degree_balance A ev hn tw 3
  have two := degree_balance A ev hn tw 2
  change betti A ev hn tw 3+boundaryRank A ev (n:=n) tw 4+boundaryRank A ev (n:=n) tw 3=_ at three
  change betti A ev hn tw 2+boundaryRank A ev (n:=n) tw 3+boundaryRank A ev (n:=n) tw 2=_ at two
  have h4 := top_rank A ev hn tw
  have cap := dual_top_bound A ev hn tw
  omega

/-- The exact residual quantities for the actual two boundary slices. -/
theorem middle_exact :
    betti A ev hn tw 2 = shapeSum A ev (n:=n) tw false 2 -
      (boundaryRank A ev (n:=n) tw 2+boundaryRank A ev (n:=n) tw 3) := by
  have h := degree_balance A ev hn tw 2
  change betti A ev hn tw 2+boundaryRank A ev (n:=n) tw 3+boundaryRank A ev (n:=n) tw 2=_ at h
  have e : chainDim A ev (n:=n) tw 2=shapeSum A ev (n:=n) tw false 2 := by simpa only [Nat.card_eq_fintype_card] using primal_count A ev (n:=n) tw 2
  omega

/-- The alternating dimension equality for the actual graded complex. -/
theorem euler_actual :
    (chainDim A ev (n:=n) tw 0 : ℤ)-chainDim A ev (n:=n) tw 1+chainDim A ev (n:=n) tw 2-
      chainDim A ev (n:=n) tw 3+chainDim A ev (n:=n) tw 4 =
    (betti A ev hn tw 0 : ℤ)-betti A ev hn tw 1+betti A ev hn tw 2-
      betti A ev hn tw 3+betti A ev hn tw 4 := by
  have h0 := degree_balance A ev hn tw 0
  have h1 := degree_balance A ev hn tw 1
  have h2 := degree_balance A ev hn tw 2
  have h3 := degree_balance A ev hn tw 3
  have h4 := top_rank A ev hn tw
  change betti A ev hn tw 0+boundaryRank A ev (n:=n) tw 1+boundaryRank A ev (n:=n) tw 0=_ at h0
  rw [bottom_rank A ev tw,add_zero] at h0
  change betti A ev hn tw 1+boundaryRank A ev (n:=n) tw 2+boundaryRank A ev (n:=n) tw 1=_ at h1
  change betti A ev hn tw 2+boundaryRank A ev (n:=n) tw 3+boundaryRank A ev (n:=n) tw 2=_ at h2
  change betti A ev hn tw 3+boundaryRank A ev (n:=n) tw 4+boundaryRank A ev (n:=n) tw 3=_ at h3
  omega

/-- Certified ranks of the two actual boundary arrays give the exact
middle Betti number. Finite matrix certificates can be checked after
any bijective reindexing of the two graded bases. -/
theorem middle_of_certificates {r₂ r₃ : ℕ}
    {X₂ Y₂ X₃ Y₃ : Type*} [Fintype X₂] [Fintype Y₂] [Fintype X₃] [Fintype Y₃]
    (x₂ : X₂ ≃ Layer (aGrade A ev (n:=n) tw) 1) (y₂ : Y₂ ≃ Layer (aGrade A ev (n:=n) tw) 2)
    (x₃ : X₃ ≃ Layer (aGrade A ev (n:=n) tw) 2) (y₃ : Y₃ ≃ Layer (aGrade A ev (n:=n) tw) 3)
    (c₂ : MatrixRankReplay.Certificate 𝔽 X₂ Y₂ r₂)
    (c₃ : MatrixRankReplay.Certificate 𝔽 X₃ Y₃ r₃)
    (ok₂ : MatrixRankReplay.Certificate.Valid ((boundaryMatrix A ev (n:=n) tw 2).submatrix x₂ y₂) c₂)
    (ok₃ : MatrixRankReplay.Certificate.Valid ((boundaryMatrix A ev (n:=n) tw 3).submatrix x₃ y₃) c₃) :
    betti A ev hn tw 2=shapeSum A ev (n:=n) tw false 2-(r₂+r₃) := by
  rw [middle_exact A ev hn tw]
  have q₂ := MatrixRankReplay.Certificate.rank_of_valid _ _ ok₂
  have q₃ := MatrixRankReplay.Certificate.rank_of_valid _ _ ok₃
  have e₂ : boundaryRank A ev (n:=n) tw 2=r₂ :=
    (Matrix.rank_submatrix (boundaryMatrix A ev (n:=n) tw 2) x₂ y₂).symm.trans q₂
  have e₃ : boundaryRank A ev (n:=n) tw 3=r₃ :=
    (Matrix.rank_submatrix (boundaryMatrix A ev (n:=n) tw 3) x₃ y₃).symm.trans q₃
  rw [e₂,e₃]

end
end MemoryProofs.GJMiddleHomology

import MemoryProofs.GJVertexStalk

namespace MemoryProofs.GJVerticalFlags
open Matrix NumberField CSSFlagContraction CSSFlagGeometry
open GJBase GJRows GJVertexStalk GJCoefficients
open scoped BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {T : Type*} [Field T] [NumberField T] {d : Fin 4 → ℕ}
  (A : Data (Fin 4) d T) (h : Fin 4 → ℕ) (c : Fin 4 → Bool)

local instance (i : Fin 4) : DecidableEq (fieldAt A i) := Classical.decEq _

abbrev Flags (i : Fin 4) := Message A h c i ⊕ Lines A i
local instance (i : Fin 4) : DecidableEq (Flags A h c i) := by unfold Flags; infer_instance

abbrev Retained (i : Fin 4) := CSSAnchorSplit.KernelIndex (factor A h c i)ᵀ ⊕ Empty

def factorComplex (i : Fin 4) :
    CSSFlagContraction.Data (Coeff d) (Flags A h c i) (Retained A h c i) :=
  CSSAnchorSplit.vertical _ (factor_injective A h c i)

def factorDifferential (i : Fin 4) :
    Matrix (Flags A h c i) (Flags A h c i) (Coeff d) :=
  fromBlocks 0 (factor A h c i)ᵀ 0 0

theorem factor_d (i : Fin 4) :
    (factorComplex A h c i).d=factorDifferential A h c i :=
  CSSAnchorSplit.vertical_matrix _ (factor_injective A h c i)

def flagGrade {X Y : Type*} : X ⊕ Y → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem factor_grade (i : Fin 4) : Graded (factorComplex A h c i) flagGrade :=
  vertical_grading _ (factor_injective A h c i)

abbrev FourFlags :=
  Flags A h c 0 × (Flags A h c 1 × (Flags A h c 2 × Flags A h c 3))

abbrev FourRetained :=
  Retained A h c 0 × (Retained A h c 1 × (Retained A h c 2 × Retained A h c 3))

def complex :=
  tensor (factorComplex A h c 0) (tensor (factorComplex A h c 1)
    (tensor (factorComplex A h c 2) (factorComplex A h c 3)))

/-- The vertical differential drops the grade in one direction. This
formula uses the actual finite-field projective factors in all four axes. -/
theorem differential :
    (complex A h c).d =
      factorDifferential A h c 0 ⊗ₖ (1 : Matrix (Flags A h c 1 × (Flags A h c 2 × Flags A h c 3)) _ _) +
        (1 : Matrix (Flags A h c 0) _ _) ⊗ₖ (
          factorDifferential A h c 1 ⊗ₖ (1 : Matrix (Flags A h c 2 × Flags A h c 3) _ _) +
            (1 : Matrix (Flags A h c 1) _ _) ⊗ₖ (
              factorDifferential A h c 2 ⊗ₖ (1 : Matrix (Flags A h c 3) _ _) +
              (1 : Matrix (Flags A h c 2) _ _) ⊗ₖ factorDifferential A h c 3)) := by
  simp only [complex,CSSFlagContraction.tensor,factor_d]

def grade (s : FourFlags A h c) : ℕ :=
  flagGrade s.1 + (flagGrade s.2.1 + (flagGrade s.2.2.1 + flagGrade s.2.2.2))

theorem flag_grade_bound {X Y : Type*} (a : X ⊕ Y) : flagGrade a ≤ 1 := by
  cases a <;> simp [flagGrade]

theorem grade_bound (s : FourFlags A h c) : grade A h c s < 5 := by
  unfold grade
  have p := flag_grade_bound s.1
  have q := flag_grade_bound s.2.1
  have r := flag_grade_bound s.2.2.1
  have t := flag_grade_bound s.2.2.2
  omega

theorem graded : Graded (complex A h c) (grade A h c) :=
  tensor_grading _ _ _ _ (factor_grade A h c 0)
    (tensor_grading _ _ _ _ (factor_grade A h c 1)
      (tensor_grading _ _ _ _ (factor_grade A h c 2) (factor_grade A h c 3)))

theorem retained_card :
    Fintype.card (FourRetained A h c)=∏ i, (2^d i-Degree A h c i) := by
  simp only [FourRetained,Fintype.card_prod,Retained,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_empty,add_zero,factor_nullity,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rfl

/-- On the dependent product basis, a single-axis map acts as the
identity on the other three factors. -/
def axis (reverse : Bool) (j : Fin 4) :
    Matrix (∀ i, Flags A h c i) (∀ i, Flags A h c i) (Coeff d) :=
  GJTensor.oneAxis (fun i => if reverse then factorDifferential A h c i else (factorDifferential A h c i)ᵀ) j

theorem factor_square (reverse : Bool) (i : Fin 4) :
    let M := if reverse then factorDifferential A h c i else (factorDifferential A h c i)ᵀ
    M*M=0 := by
  have H := (factorComplex A h c i).square
  rw [factor_d] at H
  cases reverse
  · simpa only [Bool.false_eq_true,if_false,Matrix.transpose_mul,Matrix.transpose_zero] using congrArg Matrix.transpose H
  · exact H

theorem axis_square (reverse : Bool) (j : Fin 4) :
    axis A h c reverse j * axis A h c reverse j=0 :=
  GJTensor.oneAxis_square
    (fun i => if reverse then factorDifferential A h c i else (factorDifferential A h c i)ᵀ)
    j (factor_square A h c reverse j)

/-- The two orders of adding different axes give the same block, for
the projective restriction maps and their transposes. -/
theorem axis_commutes (reverse : Bool) {j l : Fin 4} (ne : j≠l) :
    axis A h c reverse j * axis A h c reverse l =
      axis A h c reverse l * axis A h c reverse j :=
  GJTensor.oneAxis_commutes
    (fun i => if reverse then factorDifferential A h c i else (factorDifferential A h c i)ᵀ) ne

/-- The vertex restriction and local dual retraction use the same
four-place quotient as the arithmetic incidence theorem. -/
theorem four_places_local (r : ℕ) (hr : 2 ≤ r) :
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T,
    ∃ A : Data (Fin 4) (GJBase.sizes r) T,
      CompactSpace (Quotient (GJWitness.rational T)) ∧
      ∃ ev : ∀ i, Even (GJBase.sizes r i),
        GJWitness.Compatible A ev ∧ GJWitness.Incidence A ev ∧
        ∀ n : ℕ, (hn : 1 ≤ n) → ∀ (h : Fin 4 → ℕ)
          (v : GJTree.Vertices (GJActual.places A ev)),
          let c := GJChambers.color A ev v
          Function.Injective (starMatrix A ev hn h v).mulVec ∧
          Graded (complex A h c) (grade A h c) ∧
          Fintype.card (FourRetained A h c)=∏ i, (2^GJBase.sizes r i-Degree A h c i) := by
  obtain ⟨T,ft,nt,A,Q,ev,comp,inc,_⟩ := GJChambers.four_places_stars r hr
  exact ⟨T,ft,nt,A,Q,ev,comp,inc,fun _ hn h v =>
    ⟨GJVertexStalk.star_injective A ev hn h v,graded A h _,retained_card A h _⟩⟩

end
end MemoryProofs.GJVerticalFlags

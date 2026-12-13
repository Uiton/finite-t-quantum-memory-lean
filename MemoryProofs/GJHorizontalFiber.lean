import MemoryProofs.GJCubical
import MemoryProofs.GJHorizontal

namespace MemoryProofs.GJHorizontalFiber
open GJBase GJFaces GJFaceGeometry GJFaceFlags GJHorizontal GJCubical GJCoefficients
open Matrix NumberField CSSFlagContraction CSSFlagGeometry
open scoped BigOperators Classical Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 100000

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (q : Table A ev n)

variable (F : Type*) [Field F] [CharP F 2]
variable (S : Type*) [Fintype S]

abbrev Coordinates := (Free A ev q → Option Bool) × S

def atFace :=
  tensor (arbitrary F (Free A ev q)) (coefficients F S)

/-- The contraction in the cube chart uses the actual restrictions
between subfaces of the selected quotient face. -/
theorem entries (x y : Coordinates A ev q S) :
    (atFace A ev q F S).d x y =
      if Step A ev (subface A ev q y.1).val (subface A ev q x.1).val ∧ x.2=y.2 then 1 else 0 := by
  have he : Arrow x.1 y.1 ↔ Step A ev (subface A ev q y.1).val (subface A ev q x.1).val :=
    (subface_step A ev q y.1 x.1).symm
  change (arbitrary F (Free A ev q)).d x.1 y.1 * (1 : Matrix S S F) x.2 y.2 +
      (1 : Matrix (Free A ev q → Option Bool) (Free A ev q → Option Bool) F) x.1 y.1 *
        (0 : Matrix S S F) x.2 y.2 = _
  rw [arbitrary_d,if_congr he rfl rfl]
  by_cases h : Step A ev (subface A ev q y.1).val (subface A ev q x.1).val <;>
    by_cases h' : x.2=y.2 <;> simp [h,h',Matrix.one_apply]

theorem graded : Graded (atFace A ev q F S) (fun t => ∑ i, edgeGrade (t.1 i)) := by
  have g := tensor_grading (arbitrary F (Free A ev q)) (coefficients F S)
    _ _ arbitrary_grade coefficient_graded
  simpa only [add_zero] using g

section Coefficients

/-- Edge directions have a single coordinate. A pinned direction uses
the established projective message degree at the pinned parity. -/
def faceDegree (h : I → ℕ) (i : I) : ℕ :=
  match shape A ev q i with
  | none => 0
  | some c => GJVertexStalk.Degree A h (fun _ => c) i

abbrev FaceIndex (h : I → ℕ) := ∀ i, Fin (faceDegree A ev q h i+1)

theorem faceIndex_card (h : I → ℕ) :
    Fintype.card (FaceIndex A ev q h)=∏ i, (faceDegree A ev q h i+1) := by
  simp only [FaceIndex,Fintype.card_pi,Fintype.card_fin]

theorem retained_at_face (h : I → ℕ) :
    Fintype.card (Fin 1 × FaceIndex A ev q h)=∏ i, (faceDegree A ev q h i+1) := by
  rw [Fintype.card_prod,Fintype.card_fin,one_mul,faceIndex_card]

end Coefficients

end
end MemoryProofs.GJHorizontalFiber

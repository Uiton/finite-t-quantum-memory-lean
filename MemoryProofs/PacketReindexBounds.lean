import MemoryProofs.CSSResonantCoordinates
import MemoryProofs.DecodedMovingPath
import MemoryProofs.PacketOrbitReturn

namespace MemoryProofs.PacketReindexBounds
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketOrbitReturn
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
set_option autoImplicit false

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem norm_reindex (e : A ≃ B) (O : Mat A) :
    ‖Matrix.reindex e e O‖=‖O‖ := by
  apply le_antisymm (DecodedMovingPath.reindex_norm_le e O)
  have h := DecodedMovingPath.reindex_norm_le e.symm (Matrix.reindex e e O)
  have eq : Matrix.reindex e.symm e.symm (Matrix.reindex e e O)=O := by
    ext i j
    simp [Matrix.reindex_apply,Matrix.submatrix_apply]
  rwa [eq] at h

def reindexVec (e : A ≃ B) (ψ : EuclideanSpace ℂ A) : EuclideanSpace ℂ B :=
  (WithLp.equiv 2 _).symm (fun j => ψ (e.symm j))

omit [DecidableEq A] [DecidableEq B] in
theorem norm_reindexVec (e : A ≃ B) (ψ : EuclideanSpace ℂ A) :
    ‖reindexVec e ψ‖=‖ψ‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Fintype.sum_equiv e.symm _ _ (fun _ => rfl))

theorem born_reindex (e : A ≃ B) (W : Mat A) (ψ : EuclideanSpace ℂ A) (j : B) :
    born (Matrix.reindex e e W) (reindexVec e ψ) j=born W ψ (e.symm j) := by
  have h : (Matrix.reindex e e W) *ᵥ (fun i => (reindexVec e ψ) i) =
      fun i => (W *ᵥ (fun l => ψ l)) (e.symm i) := by
    funext i
    simp only [Matrix.mulVec,dotProduct,Matrix.reindex_apply,Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  unfold born
  congr 2
  exact congrFun h j

theorem moment_reindex (e : A ≃ B) (W : Mat A) (ψ : EuclideanSpace ℂ A)
    (f : A → ℝ) (θ : ℝ) :
    (∑ i, Real.exp (θ*f (e.symm i))*born (Matrix.reindex e e W) (reindexVec e ψ) i) =
      ∑ i, born W ψ i * Real.exp (θ*f i) := by
  exact Fintype.sum_equiv e.symm _ _ (fun i => by rw [born_reindex,mul_comm])

end
end MemoryProofs.PacketReindexBounds

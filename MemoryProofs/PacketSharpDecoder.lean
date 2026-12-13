import MemoryProofs.DecodedSafety
import MemoryProofs.PacketProductCones

namespace MemoryProofs.PacketSharpDecoder
open Matrix Finset MemoryProofs.Thermal MemoryProofs.SafeSwap
open MemoryProofs.DecodedSafety
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {I L S T K : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T] [AddCommGroup S] [AddCommGroup T]

def projector (s : S × T) : Mat (Chip L S T) :=
  Matrix.diagonal fun i => if i.2=s then 1 else 0

omit [AddCommGroup S] [AddCommGroup T] in
theorem projector_idempotent (s : S × T) :
    projector (L := L) s*projector s=projector s := by
  simp only [projector,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : i.2=s <;> simp [h]

/-- A bounded physical Pauli word, projected back onto the starting
correctable syndrome, is scalar on the logical register. -/
theorem word_scalar (A : I × Axis → Mat (Chip L S T)) (hx : I → S) (hz : I → T)
    (s : S × T) (w : Word I) {r R : ℝ} (hs : Safe hx hz r s)
    (smallX : r+wx w<R) (smallZ : r+wz w<R) (corr : Corrects A hx hz R) :
    ∃ z : ℂ, projector s*wordMatrix A w*projector s=z • projector s := by
  obtain ⟨t,u,column⟩ := safe_word A hx hz w smallX smallZ corr hs
  refine ⟨if t=s then u else 0,?_⟩
  ext i ⟨l,x⟩
  simp only [projector,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  by_cases h : x=s
  · subst x
    simp only [if_true,mul_one,column]
    by_cases e : i=(l,s)
    · subst i
      by_cases ts : t=s
      · simp [ts]
      · simp [ts,Ne.symm ts]
    · by_cases o : i.2=s
      · have zout : i≠(l,t) := fun eq => e (eq.trans (congrArg (Prod.mk l) ((congrArg Prod.snd eq).symm.trans o)))
        simp [e,zout,o,Matrix.diagonal_apply]
      · simp [e,o,Matrix.diagonal_apply]
  · by_cases eq : i=(l,x)
    · subst i
      simp [h]
    · simp [h,eq,Matrix.diagonal_apply]

/-- The short-word criterion is linear. A compressed cone effect that
also preserves the syndrome is scalar on that whole syndrome column. -/
theorem effect_scalar [Fintype K]
    (A : I × Axis → Mat (Chip L S T)) (hx : I → S) (hz : I → T)
    (s : S × T) {r R : ℝ} (hs : Safe hx hz r s) (corr : Corrects A hx hz R)
    (D : Mat (Chip L S T)) (w : K → Word I) (a : K → ℂ)
    (expansion : D=∑ k, a k • wordMatrix A (w k))
    (small : ∀ k, r+wx (w k)<R ∧ r+wz (w k)<R) (comm : Commute (projector s) D) :
    ∃ z : ℂ, D*projector s=z • projector s := by
  have diag (k : K) := word_scalar A hx hz s (w k) hs (small k).1 (small k).2 corr
  choose z hz' using diag
  refine ⟨∑ k, a k*z k,?_⟩
  calc
    D*projector s = projector s*D*projector s := by
      rw [comm.eq,Matrix.mul_assoc,projector_idempotent]
    _ = (∑ k, a k*z k) • projector s := by
      rw [expansion,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_smul]
      apply sum_congr rfl
      intro k _
      rw [Matrix.mul_smul,Matrix.smul_mul,hz',smul_smul]

end
end MemoryProofs.PacketSharpDecoder

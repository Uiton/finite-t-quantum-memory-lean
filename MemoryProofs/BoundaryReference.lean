import MemoryProofs.BoundarySchedule
import MemoryProofs.CompressionReference

namespace MemoryProofs.BoundaryReference
open Matrix Finset MeasureTheory Thermal PacketBoundary BoundarySchedule CompressionReference
open CSSComponentCompression
open scoped Classical Matrix.L2OpNorm Kronecker Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {J L : Type*} [DecidableEq L]

theorem incoming_lift (p : J → Prop) (A : Mat J) (j : J) (a : L) :
    incoming (fun z : J×L => p z.1) (lift A) (j,a) ↔ incoming p A j := by
  constructor
  · rintro ⟨outside,⟨i,b⟩,hit,ne⟩
    refine ⟨outside,i,hit,?_⟩
    intro zero
    exact ne (by simp [lift,Matrix.kronecker_apply,zero])
  · rintro ⟨outside,i,hit,ne⟩
    exact ⟨outside,(i,a),hit,by simpa [lift,Matrix.kronecker_apply] using ne⟩

theorem selector_lift (p : J → Prop) :
    selector (fun z : J×L => p z.1)=lift (selector p) := by
  classical
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hh : i=j
  · subst j
    by_cases hab : a=b
    · subst b
      simp [selector,lift,Matrix.kronecker_apply]
    · have hn : (i,a) ≠ (i,b) := fun h => hab (congrArg Prod.snd h)
      simp [selector,lift,Matrix.kronecker_apply,Matrix.diagonal_apply,Matrix.one_apply,hn,hab]
  · have hn : (i,a) ≠ (j,b) := fun h => hh (congrArg Prod.fst h)
    simp [selector,lift,Matrix.kronecker_apply,Matrix.diagonal_apply,hn,hh]

variable [Fintype J] [Fintype L]

omit [Fintype J] [Fintype L] in
theorem boundary_lift (p : J → Prop) (A : ℕ → Mat J) (j : ℕ) :
    boundary (fun z : J×L => p z.1) (fun i => lift (A i)) j=lift (boundary p A j) := by
  unfold boundary
  rw [← selector_lift]
  apply congrArg selector
  funext z
  rcases z with ⟨i,a⟩
  exact propext (incoming_lift p (A j) i a)

theorem coupling_lift_le (p : J → Prop) (A : ℕ → Mat J) (j : ℕ) :
    coupling (fun z : J×L => p z.1) (fun i => lift (A i)) j≤coupling p A j := by
  unfold coupling
  rw [boundary_lift (L:=L) p A j,selector_lift (L:=L) p,
    ← lift_mul (selector p) (A j),← lift_mul (selector p*A j) (boundary p A j)]
  exact lift_norm_le (L:=L) (selector p*A j*boundary p A j)

variable {R : Type*} [Fintype R]
variable (p : J → Prop) (A : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix (J×L) R ℂ)

local notation "pR" => (p ∘ (Prod.fst : J×L → J))
local notation "AR" => (fun i => lift (L:=L) (A i))

/-- The actual enlarged trajectory and its boundary occupations
are used even for entangled input. The weights come from the system
coupling on its own. -/
theorem spectator_schedule (n : ℕ) (herm : ∀ j<n,(A j)ᴴ=A j) (hd : ∀ j<n,0≤d j) :
    ‖selector pR*entrance AR d Y n‖≤‖selector pR*Y‖+
        (∑ j ∈ range n,coupling p A j*(∫ s in (0:ℝ)..d j,amplitude pR AR d Y j s)) ∧
    (selector pR*Y=0 →
      ‖selector pR*entrance AR d Y n‖^2≤
        (∑ j ∈ range n,d j*(coupling p A j)^2)*
          (∑ j ∈ range n,∫ s in (0:ℝ)..d j,(amplitude pR AR d Y j s)^2)) := by
  have hR (j : ℕ) (hj : j<n) : (AR j)ᴴ=AR j := by
    change (lift (L:=L) (A j))ᴴ=lift (A j)
    rw [lift_adjoint,herm j hj]
  have b := schedule_bound pR AR d Y n hR hd
  constructor
  · refine b.endpoint.trans (add_le_add_left (Finset.sum_le_sum ?_) _)
    intro j hj
    apply mul_le_mul_of_nonneg_right (coupling_lift_le p A j)
    exact intervalIntegral.integral_nonneg (hd j (mem_range.mp hj)) (fun _ _ => norm_nonneg _)
  · intro entry
    refine (b.squared entry).trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum ?_) ?_)
    · intro j hj
      have h := coupling_lift_le (L:=L) p A j
      have hn : 0≤coupling pR AR j := by unfold coupling; positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn h 2) (hd j (mem_range.mp hj))
    · apply Finset.sum_nonneg
      intro j hj
      exact intervalIntegral.integral_nonneg (hd j (mem_range.mp hj)) (fun _ _ => sq_nonneg _)

end
end MemoryProofs.BoundaryReference

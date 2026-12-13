import MemoryProofs.SmoothBoundary
import MemoryProofs.BoundaryCuts
import MemoryProofs.PacketHamiltonianVolterra

namespace MemoryProofs.SmoothSchedule
open Matrix Set Finset MeasureTheory Thermal Gibbs SmoothBoundary BoundaryCuts
open scoped Classical Interval Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {J R : Type*} [Fintype J] [Fintype R]
local instance : NormedAlgebra ℝ (Mat J) := NormedAlgebra.restrictScalars ℝ ℂ (Mat J)
local instance : NormedSpace ℝ (Matrix J R ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix J R ℂ)
local notation "g" => DrivenContour.Chip.negI

/-- A supplied joint propagator can act on an arbitrary rectangular
entrance, including a carrier already correlated with its environment. -/
theorem flow_column (A : ℝ → Mat J) (F : PacketHamiltonianVolterra.Flow A)
    (Y : Matrix J R ℂ) (a b : ℝ) :
    RightTrajectory A (fun t => F.U t*Y) a b := by
  intro t _
  have d := (SwapTransport.rightColumn Y).hasFDerivAt.comp_hasDerivWithinAt t (F.equation t)
  change HasDerivWithinAt (fun t => F.U t*Y) (((g • A t)*F.U t)*Y) (Ici t) t at d
  rwa [Matrix.mul_assoc] at d

theorem constant_column (A : Mat J) (herm : Aᴴ=A) (Y : Matrix J R ℂ) (a b : ℝ) :
    RightTrajectory (fun _ => A) (fun t => evolution A t*Y) a b := by
  intro t _
  have d := (SwapTransport.rightColumn Y).hasFDerivAt.comp_hasDerivAt t
    ((SwapTransport.hold A herm).forward t)
  change HasDerivAt (fun t => evolution A t*Y) (((g • A)*evolution A t)*Y) t at d
  rw [Matrix.mul_assoc] at d
  exact d.hasDerivWithinAt

/-- One smooth hold with its actual local-time orbit and a boundary
selector fixed over the hold. All holds share the same target P. -/
structure Pulse (P : Mat J) where
  generator : ℝ → Mat J
  orbit : ℝ → Matrix J R ℂ
  boundary : Mat J
  a : ℝ
  b : ℝ
  ordered : a≤b
  boundary_idem : boundary*boundary=boundary
  generator_cont : ContinuousOn generator (Icc a b)
  orbit_cont : ContinuousOn orbit (Icc a b)
  hermitian : ∀ t∈Ico a b,(generator t)ᴴ=generator t
  factor : ∀ t∈Ico a b,P*generator t*(1-P)=P*generator t*boundary
  equation : RightTrajectory generator orbit a b

variable {P : Mat J}

def continuousCost (S : Pulse (R:=R) P) : ℝ :=
  ∫ t in S.a..S.b, ‖P*S.generator t*S.boundary‖*‖S.boundary*S.orbit t‖

def jumpCost (S : Pulse (R:=R) P) (W : Mat J) : ℝ :=
  ‖P*W*(1-P)‖*‖(1-P)*S.orbit S.b‖

/-- The linked full orbit pays the same cut term as the constant-hold
schedule. The finite states are related by exact endpoint identities. -/
theorem schedule_with_cuts (hP : Pᴴ=P) (pp : P*P=P)
    (S : ℕ → Pulse (R:=R) P) (W : ℕ → Mat J) (Y : ℕ → Matrix J R ℂ)
    (n : ℕ) (contract : ∀ j<n,‖W j‖≤1)
    (entrance : ∀ j<n,(S j).orbit (S j).a=Y j)
    (exit : ∀ j<n,Y (j+1)=W j*(S j).orbit (S j).b) :
    ‖P*Y n‖≤‖P*Y 0‖+∑ j ∈ range n,(continuousCost (S j)+jumpCost (S j) (W j)) := by
  have step (j : ℕ) (hj : j<n) :
      ‖P*Y (j+1)‖≤‖P*Y j‖+continuousCost (S j)+jumpCost (S j) (W j) := by
    let V := S j
    have h := smooth_bound V.ordered V.generator P V.boundary V.orbit hP pp V.boundary_idem
      V.generator_cont V.orbit_cont V.hermitian V.factor V.equation
    have endpoint : ‖P*V.orbit V.b‖≤‖P*Y j‖+continuousCost V := by
      have bound := h.growth
      change ‖P*((S j).orbit (S j).b)‖≤‖P*((S j).orbit (S j).a)‖+continuousCost (S j) at bound
      rwa [entrance j hj] at bound
    rw [exit j hj]
    exact (cut_growth P P (W j) pp (CompressionDuhamel.projection_norm P hP pp)
      (contract j hj) (V.orbit V.b)).trans (add_le_add_right endpoint (jumpCost V (W j)))
  induction n with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun j hj => contract j (Nat.lt.step hj))
      (fun j hj => entrance j (Nat.lt.step hj)) (fun j hj => exit j (Nat.lt.step hj))
      (fun j hj => step j (Nat.lt.step hj))
    rw [sum_range_succ]
    have final := (step k (Nat.lt_succ_self _)).trans
      (add_le_add_right (add_le_add_right prev _) _)
    simpa only [add_assoc] using final

theorem intertwining_jump_zero (S : Pulse (R:=R) P) (W : Mat J) (pp : P*P=P)
    (comm : P*W=W*P) : jumpCost S W=0 := by
  unfold jumpCost
  rw [intertwining_block P P W pp comm,norm_zero,zero_mul]

end
end MemoryProofs.SmoothSchedule

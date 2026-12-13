import MemoryProofs.BoundaryExposure
import MemoryProofs.MovingBoundary

namespace MemoryProofs.MovingExposure
open Matrix Set MeasureTheory Thermal SmoothBoundary BoundaryExposure FrozenNorm
open scoped Classical Matrix.L2OpNorm Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000

variable {J R : Type*} [Fintype J] [Fintype R]

/-- The same two integral budgets control every read time in the
window. The orbit, moving target, boundary, and weight are selected
before the read time. Their local differential hypotheses are
restricted from the full window. -/
theorem moving_window {a b : ℝ} (A P D : ℝ → Mat J) (B : Mat J)
    (Y : ℝ → Matrix J R ℂ) (w : ℝ → ℝ) (C O : ℝ) (S : Set ℝ)
    (bb : B*B=B) (contains : Ioc a b ⊆ S)
    (cA : ContinuousOn A (Icc a b)) (cP : ContinuousOn P (Icc a b))
    (cD : ContinuousOn D (Icc a b)) (cY : ContinuousOn Y (Icc a b))
    (cw : ContinuousOn w (Icc a b)) (hw : ∀ t∈Icc a b,w t≠0)
    (hA : ∀ t∈Ico a b,(A t)ᴴ=A t)
    (hP : ∀ t∈Icc a b,(P t)ᴴ=P t) (pp : ∀ t∈Icc a b,P t*P t=P t)
    (dP : ∀ t∈Ico a b,HasDerivWithinAt P (D t) (Ici t) t)
    (factor : ∀ t∈Ico a b,
      MovingBoundary.incoming (A t) (P t) (D t)=MovingBoundary.incoming (A t) (P t) (D t)*B)
    (flow : RightTrajectory A Y a b)
    (ic : IntegrableOn (fun t => (‖MovingBoundary.incoming (A t) (P t) (D t)*B‖*w t)^2) S)
    (io : IntegrableOn (fun t => (‖B*Y t‖/w t)^2) S)
    (hC : (∫ t in S,(‖MovingBoundary.incoming (A t) (P t) (D t)*B‖*w t)^2)≤C)
    (hO : (∫ t in S,(‖B*Y t‖/w t)^2)≤O) :
    ∀ t∈Icc a b,‖P t*Y t‖≤‖P a*Y a‖+Real.sqrt (C*O) ∧
      (P a*Y a=0 → ‖P t*Y t‖^2≤C*O) := by
  let L s := MovingBoundary.incoming (A s) (P s) (D s)
  let c s := ‖L s*B‖
  let o s := ‖B*Y s‖
  have cc : ContinuousOn c (Icc a b) := by
    unfold c L MovingBoundary.incoming
    exact (((cD.add (continuousOn_const.smul (cP.mul cA))).mul
      (continuousOn_const.sub cP)).mul continuousOn_const).norm
  have co : ContinuousOn o (Icc a b) := (mul_continuousOn continuousOn_const cY).norm
  intro t ht
  have hc : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hi : Ico a t ⊆ Ico a b := Ico_subset_Ico le_rfl ht.2
  have growth := (MovingBoundary.moving_bound ht.1 A P D B Y bb
    (cA.mono hc) (cP.mono hc) (cD.mono hc) (cY.mono hc) (fun s hs => hA s (hi hs))
    (fun s hs => hP s (hc hs)) (fun s hs => pp s (hc hs)) (fun s hs => dP s (hi hs))
    (fun s hs => factor s (hi hs)) (fun s hs => flow s (hi hs))).1
  have square := weighted_set_budget ht.1 c o w C O S
    ((Ioc_subset_Ioc le_rfl ht.2).trans contains) (cc.mono hc) (co.mono hc)
    (cw.mono hc) (fun s hs => hw s (hc hs)) ic io hC hO
  have out := protected_endpoint (norm_nonneg (P t*Y t)) growth square
  refine ⟨out.1,fun initial => out.2 ?_⟩
  rw [initial,norm_zero]

theorem fixed_window [DecidableEq J] {a b : ℝ} (A : ℝ → Mat J) (P B : Mat J)
    (Y : ℝ → Matrix J R ℂ) (w : ℝ → ℝ) (C O : ℝ) (S : Set ℝ)
    (hP : Pᴴ=P) (pp : P*P=P) (bb : B*B=B) (contains : Ioc a b ⊆ S)
    (cA : ContinuousOn A (Icc a b)) (cY : ContinuousOn Y (Icc a b))
    (cw : ContinuousOn w (Icc a b)) (hw : ∀ t∈Icc a b,w t≠0)
    (herm : ∀ t∈Ico a b,(A t)ᴴ=A t)
    (factor : ∀ t∈Ico a b,P*A t*(1-P)=P*A t*B) (flow : RightTrajectory A Y a b)
    (ic : IntegrableOn (fun t => (‖P*A t*B‖*w t)^2) S)
    (io : IntegrableOn (fun t => (‖B*Y t‖/w t)^2) S)
    (hC : (∫ t in S,(‖P*A t*B‖*w t)^2)≤C)
    (hO : (∫ t in S,(‖B*Y t‖/w t)^2)≤O) :
    ∀ t∈Icc a b,‖P*Y t‖≤‖P*Y a‖+Real.sqrt (C*O) ∧ (P*Y a=0 → ‖P*Y t‖^2≤C*O) := by
  let c s := ‖P*A s*B‖
  let o s := ‖B*Y s‖
  have cc : ContinuousOn c (Icc a b) := ((continuousOn_const.mul cA).mul continuousOn_const).norm
  have co : ContinuousOn o (Icc a b) := (mul_continuousOn continuousOn_const cY).norm
  intro t ht
  have hc : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hi : Ico a t ⊆ Ico a b := Ico_subset_Ico le_rfl ht.2
  have growth := (smooth_bound ht.1 A P B Y hP pp bb (cA.mono hc) (cY.mono hc)
    (fun s hs => herm s (hi hs)) (fun s hs => factor s (hi hs)) (fun s hs => flow s (hi hs))).growth
  have square := weighted_set_budget ht.1 c o w C O S
    ((Ioc_subset_Ioc le_rfl ht.2).trans contains) (cc.mono hc) (co.mono hc)
    (cw.mono hc) (fun s hs => hw s (hc hs)) ic io hC hO
  have out := protected_endpoint (norm_nonneg (P*Y t)) growth square
  refine ⟨out.1,fun initial => out.2 ?_⟩
  rw [initial,norm_zero]

/-- A single pair of integrable weighted budgets on the forward
ray controls every read time of the supplied full path. -/
theorem moving_ray (a : ℝ) (A P D : ℝ → Mat J) (B : Mat J)
    (Y : ℝ → Matrix J R ℂ) (w : ℝ → ℝ) (C O : ℝ) (bb : B*B=B)
    (cA : ContinuousOn A (Ici a)) (cP : ContinuousOn P (Ici a))
    (cD : ContinuousOn D (Ici a)) (cY : ContinuousOn Y (Ici a))
    (cw : ContinuousOn w (Ici a)) (hw : ∀ t≥a,w t≠0)
    (hA : ∀ t≥a,(A t)ᴴ=A t)
    (hP : ∀ t≥a,(P t)ᴴ=P t) (pp : ∀ t≥a,P t*P t=P t)
    (dP : ∀ t≥a,HasDerivWithinAt P (D t) (Ici t) t)
    (factor : ∀ t≥a,
      MovingBoundary.incoming (A t) (P t) (D t)=MovingBoundary.incoming (A t) (P t) (D t)*B)
    (flow : ∀ b≥a,RightTrajectory A Y a b)
    (ic : IntegrableOn (fun t => (‖MovingBoundary.incoming (A t) (P t) (D t)*B‖*w t)^2) (Ici a))
    (io : IntegrableOn (fun t => (‖B*Y t‖/w t)^2) (Ici a))
    (hC : (∫ t in Ici a,(‖MovingBoundary.incoming (A t) (P t) (D t)*B‖*w t)^2)≤C)
    (hO : (∫ t in Ici a,(‖B*Y t‖/w t)^2)≤O) :
    ∀ t≥a,‖P t*Y t‖≤‖P a*Y a‖+Real.sqrt (C*O) ∧
      (P a*Y a=0 → ‖P t*Y t‖^2≤C*O) := by
  intro t ht
  have incl : Icc a t ⊆ Ici a := fun _ hs => hs.1
  have oc : Ioc a t ⊆ Ici a := fun _ hs => hs.1.le
  exact moving_window A P D B Y w C O (Ici a) bb oc (cA.mono incl) (cP.mono incl)
    (cD.mono incl) (cY.mono incl) (cw.mono incl) (fun s hs => hw s hs.1)
    (fun s hs => hA s hs.1) (fun s hs => hP s hs.1) (fun s hs => pp s hs.1)
    (fun s hs => dP s hs.1) (fun s hs => factor s hs.1) (flow t ht) ic io hC hO t ⟨ht,le_rfl⟩

end
end MemoryProofs.MovingExposure

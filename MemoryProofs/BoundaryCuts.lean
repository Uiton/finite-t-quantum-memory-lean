import MemoryProofs.BoundarySchedule

namespace MemoryProofs.BoundaryCuts
open Matrix Finset MeasureTheory Gibbs Thermal CompressionDuhamel BoundaryDuhamel
open CSSComponentCompression PacketBoundary BoundarySchedule
open scoped Classical Matrix.L2OpNorm Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {J R : Type*} [Fintype J] [Fintype R]

/-- A contractive pulse or change of frame at a cut costs its
off-diagonal block times the actual complementary entrance. -/
theorem cut_growth (P P' W : Mat J) (pp : P*P=P) (normP' : ‖P'‖≤1)
    (normW : ‖W‖≤1) (Z : Matrix J R ℂ) :
    ‖P'*(W*Z)‖≤‖P*Z‖+‖P'*W*(1-P)‖*‖(1-P)*Z‖ := by
  let Q : Mat J := 1-P
  have sum : P*Z+Q*Z=Z := by
    rw [← Matrix.add_mul]
    have h : P+Q=1 := by unfold Q; abel
    rw [h,Matrix.one_mul]
  have hi : P'*(W*(Q*Z))=(P'*W*Q)*(Q*Z) := by
    have idem : Q*Q=Q := complement_idempotent P pp
    calc
      _ = (P'*W*Q)*Z := by simp only [Matrix.mul_assoc]
      _ = _ := by
        conv_rhs => rw [← Matrix.mul_assoc (P'*W*Q) Q Z,Matrix.mul_assoc (P'*W) Q Q,idem]
  have lo : ‖P'*(W*(P*Z))‖≤‖P*Z‖ :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) normP').trans
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) normW)))
  have split : P'*(W*Z)=P'*(W*(P*Z))+P'*(W*(Q*Z)) := by
    conv_lhs => rw [← sum]
    rw [Matrix.mul_add,Matrix.mul_add]
  rw [split,hi]
  exact (norm_add_le _ _).trans (add_le_add lo (Matrix.l2_opNorm_mul _ _))

omit [Fintype R] in
theorem intertwining_block (P P' W : Mat J) (pp : P*P=P) (intertwine : P'*W=W*P) :
    P'*W*(1-P)=0 := by
  rw [intertwine,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,pp,sub_self,Matrix.mul_zero]

theorem cut_intertwines (P P' W : Mat J) (pp : P*P=P) (normP' : ‖P'‖≤1)
    (normW : ‖W‖≤1) (intertwine : P'*W=W*P) (Z : Matrix J R ℂ) :
    ‖P'*(W*Z)‖≤‖P*Z‖ := by
  have h := cut_growth P P' W pp normP' normW Z
  rwa [intertwining_block P P' W pp intertwine,norm_zero,zero_mul,add_zero] at h

def entranceWithCuts (A W : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) (j : ℕ) : Matrix J R ℂ :=
  CSSComponentLeakage.trajectory (fun i => W i*evolution (A i) (d i)) Y j

def cutOrbit (A W : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) (j : ℕ) (s : ℝ) : Matrix J R ℂ :=
  evolution (A j) s*entranceWithCuts A W d Y j

omit [Fintype R] in
theorem entranceWithCuts_succ (A W : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) (j : ℕ) :
    entranceWithCuts A W d Y (j+1)=W j*cutOrbit A W d Y j (d j) :=
  Matrix.mul_assoc _ _ _

def continuousCost (p : J → Prop) (A W : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) (j : ℕ) : ℝ :=
  coupling p A j*(∫ s in (0:ℝ)..d j, ‖boundary p A j*cutOrbit A W d Y j s‖)

def jumpCost (p : J → Prop) (A W : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) (j : ℕ) : ℝ :=
  ‖selector p*W j*(1-selector p)‖*‖(1-selector p)*cutOrbit A W d Y j (d j)‖

/-- The last cut, if one is supplied, is included. Taking that cut
to be the identity leaves the endpoint at the end of the last hold. -/
theorem schedule_with_cuts (p : J → Prop) (A W : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ)
    (n : ℕ) (hA : ∀ j<n,(A j)ᴴ=A j) (hd : ∀ j<n,0≤d j) (contract : ∀ j<n,‖W j‖≤1) :
    ‖selector p*entranceWithCuts A W d Y n‖≤‖selector p*Y‖+
      ∑ j ∈ range n,(continuousCost p A W d Y j+jumpCost p A W d Y j) := by
  induction n with
  | zero =>
    change ‖selector p*Y‖≤_
    simp
  | succ n prev =>
    have ih := prev (fun i hi => hA i (Nat.lt.step hi)) (fun i hi => hd i (Nat.lt.step hi))
      (fun i hi => contract i (Nat.lt.step hi))
    have hold := boundary_growth (A n) (selector p) (boundary p A n)
      (hA n (Nat.lt_succ_self _)) (CompressionReturn.selector_hermitian p) (selector_square p)
      (selector_square (incoming p (A n))) (incoming_block p (A n)) (entranceWithCuts A W d Y n)
      (hd n (Nat.lt_succ_self _))
    have cut := cut_growth (selector p) (selector p) (W n) (selector_square p)
      (CSSComponentLeakage.selector_norm p) (contract n (Nat.lt_succ_self _)) (cutOrbit A W d Y n (d n))
    rw [entranceWithCuts_succ,sum_range_succ]
    have final := cut.trans ((add_le_add_right hold (jumpCost p A W d Y n)).trans
      (add_le_add_right (add_le_add_right ih (continuousCost p A W d Y n)) (jumpCost p A W d Y n)))
    simpa only [add_assoc] using final

theorem preserving_cut_zero (p : J → Prop) (A W : ℕ → Mat J) (d : ℕ → ℝ)
    (Y : Matrix J R ℂ) (j : ℕ) (commute : selector p*W j=W j*selector p) :
    jumpCost p A W d Y j=0 := by
  unfold jumpCost
  rw [intertwining_block (selector p) (selector p) (W j) (selector_square p) commute,norm_zero,zero_mul]

/-- An instantaneous phase diagonal in the readout basis has no
jump term for any target defined by those basis labels. -/
theorem diagonal_commutes (p : J → Prop) (w : J → ℂ) :
    Commute (selector p) (Matrix.diagonal w) := by
  change selector p*Matrix.diagonal w=Matrix.diagonal w*selector p
  simp only [selector,Matrix.diagonal_mul_diagonal,mul_comm]

end
end MemoryProofs.BoundaryCuts

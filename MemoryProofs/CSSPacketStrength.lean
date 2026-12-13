import MemoryProofs.CSSPacketSchedule
import MemoryProofs.DecodedMovingPath

namespace MemoryProofs.CSSPacketStrength
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSPacketSchedule MemoryProofs.CSSJointBasis
open MemoryProofs.CSSPacketFrequencies MemoryProofs.CSSNativeLogicalClock MemoryProofs.CSSContactBounds
open MemoryProofs.CSSDecodedPauli (raw raw_herm raw_square)
open MemoryProofs.LogisticLocal MemoryProofs.PacketContactNorm
open MemoryProofs.PacketQubitStream MemoryProofs.PacketStreamSchedule MemoryProofs.FreshPacketStream
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "One" => (I ⊕ Freq)

/-- The physical polynomial contact is bounded uniformly by its two
Hermitian components, at every realized gap. -/
theorem resonant_norm (orth : ∀ x z, ∑ i, rx x i*rz z i=0) (j : Freq) :
    ‖nativeContact rx rz (frequency rx rz) (owner rx rz) j‖≤2 := by
  let p := owner rx rz j
  let χ := shift rx rz p
  let Q (c : X ⊕ Z) := check (chip I Freq) (CSSPauliChecks.row rx rz c) (axis c)
  let A := raw ((.inl p.1 : One),p.2)
  let w := frequency rx rz j
  have ant (c : X ⊕ Z) (hc : c ∈ changedChecks (rowMap rx) (rowMap rz) χ) :
      A*Q c=-(Q c*A) :=
    PacketContactNorm.tensor_anticommute_at _ _ _
      (flipped_factor_anticommute (chip I Freq) rx rz p c hc)
  exact (css_contact_norm (rowMap rx) (rowMap rz) Q χ A (unitPacket (.inr j : One) w) w
    (fun c => check_herm _ _ _) (fun c => check_square _ _ _)
    (checks_comm (chip I Freq) rx rz orth) (raw_herm _) (raw_square _) ant
    (PacketContactNorm.packet_component_norm (fun _ : One => w) (.inr j))).trans (twice_coupling_scale_le w)

theorem frequency_bound (d : ℕ)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i≠0)).card≤d)
    (j : Freq) : frequency rx rz j≤(d:ℝ) := by
  let a := shift rx rz j.1
  obtain ⟨x,_,hx⟩ := mem_image.mp j.2.property
  obtain ⟨k,_,hk⟩ := mem_image.mp (gap_parity_list (rowMap rx) (rowMap rz) a x)
  have size : (changedChecks (rowMap rx) (rowMap rz) a).card≤d := by
    have h := CSSPauliComparison.changed_degree rx rz (Function.Embedding.refl I) j.1
    have r (c : X ⊕ Z) : (Function.Embedding.refl I) j.1.1 ∈
        CSSPauliChecks.patch (Function.Embedding.refl I) (CSSPauliChecks.row rx rz c) ↔
        CSSPauliChecks.row rx rz c j.1.1≠0 := chip_mem_patch (Function.Embedding.refl I) _ _
    exact h.trans (by simpa only [r] using degree j.1.1)
  change (j.2.val:ℝ)≤(d:ℝ)
  rw [← hx,← hk]
  have h : ((changedChecks (rowMap rx) (rowMap rz) a).card:ℝ)≤d := by exact_mod_cast size
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem local_number_diagonal (j : One) (ω : ℝ) :
    ModeTensor.localOp j (Diagonal.realDiag (PrivatePacket.spinEnergy ω)) =
      Diagonal.realDiag (fun i : One → Bool => PrivatePacket.spinEnergy ω (i j)) := by
  ext x y
  by_cases h : x=y
  · subst y
    simp only [ModeTensor.diag_local,Diagonal.realDiag,Matrix.diagonal_apply_eq]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    unfold ModeTensor.localOp ModeTensor.tensor Diagonal.realDiag
    rw [Matrix.diagonal_apply_ne _ h]
    apply prod_eq_zero (mem_univ k)
    by_cases same : j=k <;> simp [same,Matrix.diagonal_apply,Matrix.one_apply,hk]

/-- The local generator strength includes chip penalties, the private
free energies and all resonant exchange labels. -/
theorem term_norm (orth : ∀ x z, ∑ i, rx x i*rz z i=0) (g : ℝ) (d : ℕ)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i≠0)).card≤d)
    (j : Term rx rz) : ‖term rx rz g j‖≤max 1 (max (d:ℝ) (2*|g|)) := by
  rcases j with c|j|j
  · let S := check (chip I Freq) (CSSPauliChecks.row rx rz c) (axis c)
    have unit : Sᴴ*S=1 := by
      rw [show Sᴴ=S from check_herm _ _ _,show S*S=1 from check_square _ _ _]
    have norm : ‖S‖≤1 := CarrierSwap.opnorm_of_gram _ unit
    have n₁ : ‖(1:Mat (One → Bool))‖≤1 := CarrierSwap.opnorm_of_gram _ (by simp)
    apply le_trans _ (le_max_left _ _)
    change ‖(2:ℂ)⁻¹ • ((1:Mat (One → Bool))-S)‖≤1
    rw [norm_smul,show ‖(2:ℂ)⁻¹‖=(1/2:ℝ) by norm_num]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add n₁ norm)) (by norm_num)).trans_eq (by norm_num)
  · change ‖ModeTensor.localOp (.inr j : One)
      (Diagonal.realDiag (PrivatePacket.spinEnergy (frequency rx rz j)))‖≤_
    apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    rw [local_number_diagonal]
    apply Diagonal.diag_norm_le _ (Nat.cast_nonneg _)
    intro a
    cases h : a (.inr j) <;> simp [PrivatePacket.spinEnergy,h,
      abs_of_nonneg (label_nonneg rx rz j),frequency_bound rx rz d degree j]
  · change ‖(g:ℂ) • nativeContact rx rz (frequency rx rz) (owner rx rz) j‖≤_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left (resonant_norm rx rz orth j) (abs_nonneg _)).trans_eq
      (mul_comm _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))

section Phase
open MemoryProofs.PacketContactConstruction (chipLift)
open MemoryProofs.DecodedMovingPath (reindex_norm_le)
variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Inserting the operator in the selected packet leaves the other
factors idle and cannot increase its induced Euclidean operator norm. -/
theorem phase_norm (D : Mat (P × Q)) (n : ℕ) (k : Fin n) : ‖liftPhase n k D‖≤‖D‖ := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      rw [liftPhase_zero]
      change ‖Matrix.reindex firstChart.symm firstChart.symm
        (chipLift (B := Registers Q n) D)‖≤‖D‖
      exact (reindex_norm_le firstChart.symm _).trans (PacketOperatorClock.lift_norm D)
    | succ k =>
      rw [liftPhase_succ]
      change ‖Matrix.reindex laterChart.symm laterChart.symm
        (chipLift (B := Q) (liftPhase n k D))‖≤‖D‖
      exact (reindex_norm_le laterChart.symm _).trans ((PacketOperatorClock.lift_norm _).trans (ih k))

end Phase

/-- The term-strength bound is uniform on the actual physical packet
stream, including the common chip and every active phase tag. -/
theorem native_term_norm (orth : ∀ x z, ∑ i, rx x i*rz z i=0) (g : ℝ) (d n : ℕ)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i≠0)).card≤d)
    (j : Fin n × Term rx rz) :
    ‖nativeTerms (term rx rz g) n j‖≤max 1 (max (d:ℝ) (2*|g|)) := by
  let A := term rx rz g j.2
  let B := splitOperator A
  let D := liftPhase n j.1 B
  change ‖Matrix.reindex (qubitChart I Freq n).symm (qubitChart I Freq n).symm D‖≤_
  refine (MemoryProofs.DecodedMovingPath.reindex_norm_le _ _).trans ((phase_norm B n j.1).trans ?_)
  have b : ‖B‖≤‖A‖ := MemoryProofs.DecodedMovingPath.reindex_norm_le (CSSJointBasis.split I Freq) A
  exact b.trans (term_norm rx rz orth g d degree j.2)
end
end MemoryProofs.CSSPacketStrength

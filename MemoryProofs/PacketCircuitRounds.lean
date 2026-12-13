import MemoryProofs.PacketRestartClose

namespace MemoryProofs.PacketCircuitRounds
open Matrix Finset MemoryProofs.Thermal MemoryProofs.CarrierSwap MemoryProofs.ReducedChannel
open MemoryProofs.PacketRestart MemoryProofs.PacketRestartClose MemoryProofs.OperationalLimit
open scoped BigOperators Matrix.L2OpNorm ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
private theorem capped_reduced (X Y : Dilation L L B) (nx : ‖X‖≤1) (ny : ‖Y‖≤1) :
    diamond (reduced X-reduced Y)≤2 := by
  apply csSup_le ⟨_,Set.mem_insert _ _⟩
  rintro y (rfl | ⟨P,rfl⟩)
  · norm_num
  · have hX := cross_bound X X P
    have hY := cross_bound Y Y P
    have eq : evaluate (reduced X-reduced Y) P =
      evaluate (cross X X) P-evaluate (cross Y Y) P := by
      simp only [reduced,evaluate,Pi.sub_apply,← sum_sub_distrib,sub_mul,mul_sub]
    change ‖evaluate (reduced X-reduced Y) P‖≤2
    rw [eq]
    refine (norm_sub_le ..).trans ((add_le_add hX hY).trans ?_)
    have u := mul_le_mul nx nx (norm_nonneg X) zero_le_one
    have v := mul_le_mul ny ny (norm_nonneg Y) zero_le_one
    linarith

/-- Apply the one-round restart theorem inductively in the same physical
dilation. The good comparison carrier may depend on all earlier rounds.
The physical recursion has only the chronological gate and hold. -/
theorem circuit_from_swaps (base : L) (P H : ℕ → Mat (L × B)) (G : ℕ → Mat L)
    (D : ℕ) (χ : B → ℂ) (safe : B → Bool) (mχ : mass χ=1)
    (bχ : ∀ b, safe b=false → χ b=0)
    (uP : ∀ j<D, (P j)ᴴ*P j=1) (uH : ∀ j<D, (H j)ᴴ*H j=1)
    (uG : ∀ j<D, (G j)ᴴ*G j=1)
    (εgate εhold η : ℝ) (margin : εgate+εhold+η<1)
    (estimate : ∀ j<D, ∀ v : B → ℂ, mass v=1 → (∀ b, safe b=false → v b=0) →
      let C := prep L (MemoryProofs.PacketSwapExtraction.fixedColumn base v)
      let T := twist (B := B) (G j)
      ‖(lift L (P j)*swap-T*lift L (P j))*C‖≤εgate ∧
      ‖(lift L (H j)*T-T*lift L (H j))*(lift L (P j)*C)‖≤εhold ∧
      ‖(1-Diagonal.realDiag (fun i : L × B => if safe i.2 then 1 else 0))*
        (H j*P j*prep L v)‖≤η) :
    let run : ℕ → Dilation L L B := Nat.rec (prep L χ) (fun j v => H j*P j*v)
    let gate : ℕ → Mat L := Nat.rec 1 (fun j v => G j*v)
    diamond (reduced (run D)-(fun i j a b => gate D a i*conj (gate D b j))) ≤
      min 2 (4*D*(εgate+εhold+η)) := by
  classical
  intro run gate
  let State := {v : B → ℂ // mass v=1 ∧ ∀ b, safe b=false → v b=0}
  let init : State := ⟨χ,mχ,bχ⟩
  let U (j : ℕ) := H j*P j
  let cost := 2*(εgate+εhold+η)
  have step (j : ℕ) (hj : j<D) (v : State) :
      ∃ w : State, ‖U j*prep L v.val-prep L w.val*G j‖≤cost := by
    obtain ⟨p,h,q⟩ := estimate j hj v.val v.property.1 v.property.2
    obtain ⟨w,m,b,o⟩ := round_from_swap base (P j) (H j) (G j) v.val v.property.1
      (uP j hj) (uH j hj) (uG j hj) safe εgate εhold η margin p h q
    exact ⟨⟨w,m,b⟩,o⟩
  let next (j : ℕ) (v : State) := if hj : j<D then Classical.choose (step j hj v) else v
  let orbit : ℕ → State := Nat.rec init next
  have round (j : ℕ) (hj : j<D) :
      ‖U j*prep L (orbit j).val-prep L (orbit (j+1)).val*G j‖≤cost := by
    change ‖U j*prep L (orbit j).val-prep L (next j (orbit j)).val*G j‖≤cost
    unfold next
    rw [dif_pos hj]
    exact Classical.choose_spec (step j hj (orbit j))
  have gu (j : ℕ) (hj : j≤D) : (gate j)ᴴ*gate j=1 := by
    induction j with
    | zero => simp [gate]
    | succ j ih =>
      change (G j*gate j)ᴴ*(G j*gate j)=1
      exact gram_mul (uG j (Nat.lt_of_succ_le hj)) (ih (Nat.le_of_succ_le hj))
  have uu (j : ℕ) (hj : j<D) : (U j)ᴴ*U j=1 := gram_mul (uH j hj) (uP j hj)
  have comp (j : ℕ) (hj : j<D) :
      ‖U j*(prep L (orbit j).val*gate j)-prep L (orbit (j+1)).val*gate (j+1)‖≤cost := by
    change ‖U j*(prep L (orbit j).val*gate j)-prep L (orbit (j+1)).val*(G j*gate j)‖≤cost
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.sub_mul]
    refine (Matrix.l2_opNorm_mul ..).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (opnorm_of_gram _ (gu j hj.le))).trans (round j hj)
  have run0 : prep L (orbit 0).val*gate 0=prep L χ := by
    change prep L χ*1=prep L χ
    exact Matrix.mul_one _
  have h := circuit_bound U (fun j => (orbit j).val) gate D (fun _ => cost) uu
    mχ (orbit D).property.1 (gu 0 (Nat.zero_le D)) (gu D le_rfl) comp
  dsimp only at h
  rw [run0,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  apply le_min
  · let ideal : Dilation L L B := prep L (orbit D).val*gate D
    have hs (j : ℕ) (hj : j≤D) : (run j)ᴴ*run j=1 := by
      induction j with
      | zero =>
        change (prep L χ)ᴴ*prep L χ=1
        rw [gram_prep,mχ,Complex.ofReal_one,one_smul]
      | succ j ih =>
        change (U j*run j)ᴴ*(U j*run j)=1
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (U j)ᴴ,
          uu j (Nat.lt_of_succ_le hj),Matrix.one_mul,ih (Nat.le_of_succ_le hj)]
    have ni : idealᴴ*ideal=1 := by
      change (prep L (orbit D).val*gate D)ᴴ*(prep L (orbit D).val*gate D)=1
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (prep L (orbit D).val)ᴴ,
        gram_prep,(orbit D).property.1,Complex.ofReal_one,one_smul,Matrix.one_mul,gu D le_rfl]
    rw [← reduced_comparison (gate D) (orbit D).val (orbit D).property.1]
    exact capped_reduced (run D) ideal (opnorm_of_gram _ (hs D le_rfl)) (opnorm_of_gram _ ni)
  · change diamond (reduced (Nat.rec (prep L χ) (fun j v => U j*v) D)-
        (fun i j a b => gate D a i*conj (gate D b j)))≤_
    exact h.trans_eq (by unfold cost; ring)

end
end MemoryProofs.PacketCircuitRounds

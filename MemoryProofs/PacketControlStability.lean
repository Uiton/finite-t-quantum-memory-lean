import MemoryProofs.SwapTransport
import MemoryProofs.PhysicalCNOT
import MemoryProofs.PacketRestart
import MemoryProofs.PacketIntegerReplay

namespace MemoryProofs.PacketControlStability

open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.DrivenContour
open MemoryProofs.SwapTransport
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {A : Type*} [Fintype A] [DecidableEq A]
local instance : NormedAlgebra ℝ (Mat A) := NormedAlgebra.restrictScalars ℝ ℂ (Mat A)

/-- Duhamel's linear norm budget for the two exact microscopic unitaries
has no exponential in the norm of either driven Hamiltonian. -/
theorem unitary_change (H F : Mat A) (hH : Hᴴ=H) (hF : Fᴴ=F) (t : ℝ) (ht : 0≤t) :
    ‖evolution H t-evolution F t‖≤‖H-F‖*t := by
  let U := hold H hH
  let V := hold F hF
  let P := moving H F hH hF
  have d (s : ℝ) : ‖P.gen s*P.u s‖≤‖H-F‖ := by
    have gbound : ‖P.gen s‖≤‖H-F‖ := by
      change ‖V.back s*((Chip.negI • H)-(Chip.negI • F))*V.u s‖≤_
      rw [← smul_sub]
      apply (norm_mul_le _ _).trans
      calc
        _≤‖V.back s*(Chip.negI • (H-F))‖ := mul_le_of_le_one_right (norm_nonneg _) (V.norm_u s)
        _≤‖V.back s‖*‖Chip.negI • (H-F)‖ := norm_mul_le _ _
        _≤‖Chip.negI • (H-F)‖ := mul_le_of_le_one_left (norm_nonneg _) (V.norm_back s)
        _=_ := by simp [norm_smul,Chip.negI]
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (P.norm_u s)).trans gbound)
  have integration := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (P.forward s).hasDerivWithinAt) (fun s _ => d s) t ⟨ht,le_rfl⟩
  rw [P.start,sub_zero] at integration
  have compare : U.u t-V.u t=V.u t*(P.u t-1) := by
    change U.u t-V.u t=V.u t*(V.back t*U.u t-1)
    rw [Matrix.mul_sub,← Matrix.mul_assoc,V.inverse,Matrix.one_mul,Matrix.mul_one]
  change ‖U.u t-V.u t‖≤_
  rw [compare]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (V.norm_u t)).trans integration)

/-- The half-penalties of any unitary checks are within n/2 of the
midpoint of their energy interval. This removes the unobservable
constant shift in the six-check control. -/
theorem centered_checks {J : Type*} [Fintype J] (S : J → Mat A)
    (unit : ∀ j, (S j)ᴴ*S j=1) :
    ‖(∑ j, PhysicalCNOT.penalty (S j))-((Fintype.card J:ℂ)/2) • (1:Mat A)‖ ≤
      (Fintype.card J:ℝ)/2 := by
  have eq : (∑ j, PhysicalCNOT.penalty (S j))-((Fintype.card J:ℂ)/2) • (1:Mat A)=
      (-(2:ℂ)⁻¹) • ∑ j, S j := by
    simp only [PhysicalCNOT.penalty,smul_sub,sum_sub_distrib,← Finset.smul_sum,sum_const,
      card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,div_eq_mul_inv,mul_comm,
      sub_sub_cancel_left,neg_smul]
  rw [eq,norm_smul,norm_neg,norm_inv,show ‖(2:ℂ)‖=2 by norm_num]
  have b : ‖∑ j, S j‖≤(Fintype.card J:ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := (univ : Finset J)) (fun j _ => MemoryProofs.Diagonal.norm_unitary_le (unit j)))
  simpa only [div_eq_mul_inv,mul_comm] using
    (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤(2:ℝ)⁻¹))

/-- On the control with six stabilizer penalties and eight on-site
fields, the free spin Hamiltonian costs at most 3+8ε during the CNOT. -/
theorem control_pulse_budget {J K : Type*} [Fintype J] [Fintype K]
    (S : J → Mat A) (V : K → Mat A) (checks : Fintype.card J=6) (sites : Fintype.card K=8)
    (unit : ∀ j, (S j)ᴴ*S j=1) (ε : ℝ) (weak : ∀ k, ‖V k‖≤ε) :
    ‖(∑ j, PhysicalCNOT.penalty (S j))-(3:ℂ) • (1:Mat A)+∑ k, V k‖≤3+8*ε := by
  have h := centered_checks S unit
  rw [checks] at h
  norm_num at h
  have v : ‖∑ k, V k‖≤8*ε := by
    apply (norm_sum_le _ _).trans
    simpa [sites,nsmul_eq_mul] using
      (sum_le_sum (s := (univ : Finset K)) (fun k _ => weak k))
  exact (norm_add_le _ _).trans (add_le_add h v)

/-- A scalar shift of the microscopic generator is exactly a global phase. -/
theorem phase_shift (H : Mat A) (c t : ℝ) :
    evolution (H+(c:ℂ) • (1:Mat A)) t=
      Complex.exp (((-t:ℂ)*Complex.I)*(c:ℂ)) • evolution H t := by
  let a : ℂ := (-t:ℂ)*Complex.I
  have commute : Commute (a • H) ((a*(c:ℂ)) • (1:Mat A)) :=
    (Commute.one_right _).smul_right _
  have exp1 : NormedSpace.exp ℂ ((a*(c:ℂ)) • (1:Mat A))=
      Complex.exp (a*(c:ℂ)) • (1:Mat A) := by
    rw [← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.exp_diagonal]
    rw [← Matrix.diagonal_smul]
    apply congrArg Matrix.diagonal
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,mul_one,Pi.exp_def,Complex.exp_eq_exp_ℂ]
  change NormedSpace.exp ℂ (a • (H+(c:ℂ) • (1:Mat A)))=_
  rw [smul_add,smul_smul,NormedSpace.exp_add_of_commute commute,exp1,Matrix.mul_smul,Matrix.mul_one]
  rfl

/-- The actual six-check, eight-site control pulse lies within the
certificate's linear perturbation budget of the ideal driven pulse. -/
theorem actual_control_pulse {J K : Type*} [Fintype J] [Fintype K]
    (D : Mat A) (S : J → Mat A) (V : K → Mat A)
    (checks : Fintype.card J=6) (sites : Fintype.card K=8)
    (unit : ∀ j, (S j)ᴴ*S j=1) (ε τ : ℝ) (time : 0≤τ) (weak : ∀ k, ‖V k‖≤ε)
    (bareHerm : (D+(3:ℂ) • (1:Mat A))ᴴ=D+(3:ℂ) • 1)
    (realHerm : (D+(∑ j, PhysicalCNOT.penalty (S j))+(∑ k, V k))ᴴ=
      D+(∑ j, PhysicalCNOT.penalty (S j))+(∑ k, V k)) :
    ‖evolution (D+(∑ j, PhysicalCNOT.penalty (S j))+(∑ k, V k)) τ-
      Complex.exp (((-τ:ℂ)*Complex.I)*3) • evolution D τ‖ ≤ τ*(3+8*ε) := by
  have h := unitary_change _ _ realHerm bareHerm τ time
  have diff : (D+(∑ j, PhysicalCNOT.penalty (S j))+(∑ k, V k))-(D+(3:ℂ) • (1:Mat A))=
      (∑ j, PhysicalCNOT.penalty (S j))-(3:ℂ) • (1:Mat A)+(∑ k, V k) := by abel
  have phase := phase_shift D 3 τ
  rw [Complex.ofReal_ofNat] at phase
  rw [phase,diff] at h
  rw [mul_comm τ]
  exact h.trans (mul_le_mul_of_nonneg_right (control_pulse_budget S V checks sites unit ε weak) time)

/-- A full unit-time hold with all eight static fields retained has the
additive microscopic perturbation cost used by the replay. -/
theorem actual_control_hold {K : Type*} [Fintype K] (H : Mat A) (V : K → Mat A)
    (sites : Fintype.card K=8) (ε : ℝ) (weak : ∀ k, ‖V k‖≤ε)
    (hH : Hᴴ=H) (hV : (H+∑ k, V k)ᴴ=H+∑ k, V k) :
    ‖evolution (H+∑ k, V k) 1-evolution H 1‖≤8*ε := by
  have h := unitary_change _ _ hV hH 1 (by norm_num)
  rw [add_sub_cancel_left,mul_one] at h
  refine h.trans ((norm_sum_le _ _).trans ?_)
  simpa [sites,nsmul_eq_mul] using
    (sum_le_sum (s := (univ : Finset K)) (fun k _ => weak k))

omit [Fintype A] [DecidableEq A] in
/-- A global phase on the joint carrier disappears under the final
reduced channel, even when its output is correlated with old packets. -/
theorem reduced_phase {L B : Type*} [Fintype B]
    (U : ReducedChannel.Dilation L L B) (a : ℂ) (norm : ‖a‖=1) :
    ReducedChannel.reduced (a • U)=ReducedChannel.reduced U := by
  have unit : a*star a=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm]
    norm_num
  funext i j p q
  simp only [ReducedChannel.reduced,ReducedChannel.cross,Matrix.smul_apply,smul_eq_mul,map_mul]
  apply sum_congr rfl
  intro b _
  calc
    _ = (a*star a)*(U (p,b) i*star (U (q,b) j)) := by
      simp only [Complex.star_def]
      ring
    _ = _ := by rw [unit,one_mul]; rfl

omit [Fintype A] [DecidableEq A] in
/-- A perturbation budget for each actual unitary segment gives the
unhalved diamond comparison after one final physical reduction. -/
theorem microscopic_comparison {L B : Type*}
    [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (U V : ℕ → Mat (L × B)) (initial : ReducedChannel.Dilation L L B)
    (D : ℕ) (cost : ℕ → ℝ) (init : ‖initial‖≤1)
    (u : ∀ j<D, ‖U j‖≤1) (v : ∀ j<D, ‖V j‖≤1)
    (close : ∀ j<D, ‖U j-V j‖≤cost j) :
    let run (W : ℕ → Mat (L × B)) (n : ℕ) : ReducedChannel.Dilation L L B :=
      Nat.rec initial (fun j C => W j*C) n
    OperationalLimit.diamond (ReducedChannel.reduced (run U D)-ReducedChannel.reduced (run V D))≤
      2*(∑ j ∈ range D, cost j) := by
  intro run
  have cap (W : ℕ → Mat (L × B)) (Wc : ∀ j<D, ‖W j‖≤1) (n : ℕ) (hn : n≤D) :
      ‖run W n‖≤1 := by
    induction n with
    | zero => exact init
    | succ n ih =>
      change ‖W n*run W n‖≤1
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_one₀ (Wc n (Nat.lt_of_succ_le hn)) (norm_nonneg _)
          (ih (Nat.le_of_succ_le hn)))
  have steps (j : ℕ) (hj : j<D) : ‖U j*run V j-run V (j+1)‖≤cost j := by
    change ‖U j*run V j-V j*run V j‖≤cost j
    rw [← Matrix.sub_mul]
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (cap V v j hj.le)).trans (close j hj))
  have distance := PacketRestart.telescope_restart U initial (run V) rfl cost D u steps
  exact (ReducedChannel.two_displacement (run U D) (run V D) (cap U u D le_rfl)
    (cap V v D le_rfl)).trans
      (mul_le_mul_of_nonneg_left distance (by norm_num))

/-- Each step acts on the same retained purification and history
register. The factor two at the final reduction is the same unhalved
diamond convention used by the integer certificate. -/
theorem protocol_budget (n holds : ℕ) (τ ε : ℝ)
    {d p : ℝ} (perPulse perHold : ℝ)
    (pulse : perPulse≤τ*(3+8*ε)) (hold : perHold≤8*ε)
    (comparison : |d-2*p|≤2*((holds:ℝ)*perHold+(n:ℝ)*perPulse)) :
    |d-2*p|≤2*((holds:ℝ)*8*ε+(n:ℝ)*τ*(3+8*ε)) := by
  apply comparison.trans
  have pp := mul_le_mul_of_nonneg_left pulse (Nat.cast_nonneg (α := ℝ) n)
  have hh := mul_le_mul_of_nonneg_left hold (Nat.cast_nonneg (α := ℝ) holds)
  linarith

omit [Fintype A] [DecidableEq A] in
/-- At the experimental duration and disorder threshold, the exact
integer allowance in every published row equals the physical budget. -/
theorem integer_allowance (n holds : ℕ) :
    ((2*(holds*8*4096+n*(3*4096+8))*(PacketIntegerReplay.scale/(4096^2)):ℕ):ℝ) /
      PacketIntegerReplay.scale =
      2*((holds:ℝ)*8*(1/4096)+(n:ℝ)*(1/4096)*(3+8*(1/4096))) := by
  simp only [PacketIntegerReplay.scale,Nat.cast_mul,Nat.cast_add]
  norm_num
  ring

end
end MemoryProofs.PacketControlStability

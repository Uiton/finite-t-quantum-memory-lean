import MemoryProofs.OrderedVolume
import MemoryProofs.SwapTransport

namespace MemoryProofs.PacketIntegerTail
open Matrix Finset MeasureTheory
open MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.Dyson MemoryProofs.SwapTransport
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

section Iteration
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A constant microscopic generator has the exact Taylor polynomial as
its truncated Dyson expansion. -/
theorem constant_ordered (K : A) (t : ℝ) (n : ℕ) :
    iter (fun _ => K) (fun _ => 1) n t=(t^n/(n.factorial:ℝ)) • K^n := by
  induction n generalizing t with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter,ih,mul_smul_comm,pow_succ']
    rw [intervalIntegral.integral_smul_const,intervalIntegral.integral_div,integral_pow]
    congr 1
    simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_succ,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
end Iteration

variable {I : Type*} [Fintype I] [DecidableEq I]
local instance : NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

/-- Taylor truncation of the actual unitary uses the factorial remainder
with a unitary norm bound on the unexpanded factor. -/
theorem unitary_taylor (H : Mat I) (herm : Hᴴ=H) (t : ℝ) (ht : 0≤t) (n : ℕ) :
    let K := DrivenContour.Chip.negI • H
    ‖evolution H t-(∑ k ∈ range n, (t^k/(k.factorial:ℝ)) • K^k)‖ ≤
      (‖H‖*t)^n/(n.factorial:ℝ) := by
  intro K
  let P := hold H herm
  have eqn (s : ℝ) : P.u s=1+iter (fun _ => K) P.u 1 s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun x _ => P.forward x)
      ((continuous_const.mul (continuous_iff_continuousAt.mpr fun x => (P.forward x).continuousAt)).intervalIntegrable ..)
    change (∫ x in (0:ℝ)..s, K*P.u x)=P.u s-P.u 0 at h
    rw [P.start] at h
    simp only [iter,h]
    abel
  have cont : Continuous P.u := continuous_iff_continuousAt.mpr (fun x => (P.forward x).continuousAt)
  have exp := truncated (A := fun _ => K) continuous_const cont eqn t n
  have out := iter_bound (A := fun _ => K) (f := P.u) (T := t) (a := ‖K‖) (b := 1)
    continuous_const cont (fun _ _ => le_rfl) (fun s _ => P.norm_u s) (norm_nonneg _) n t ht le_rfl
  have kNorm : ‖K‖=‖H‖ := by simp [K,DrivenContour.Chip.negI,norm_smul]
  simp only [kNorm,one_mul,← mul_div_assoc,mul_comm _ (t^n),← mul_pow] at out
  have simp_poly : (∑ k ∈ range n, iter (fun _ => K) (fun _ => 1) k t) =
      ∑ k ∈ range n, (t^k/(k.factorial:ℝ)) • K^k :=
    sum_congr rfl (fun k _ => constant_ordered K t k)
  rw [simp_poly] at exp
  have eq : P.u t-(∑ k ∈ range n, (t^k/(k.factorial:ℝ)) • K^k)=iter (fun _ => K) P.u n t := by
    rw [exp]
    abel
  change ‖P.u t-(∑ k ∈ range n, (t^k/(k.factorial:ℝ)) • K^k)‖≤_
  rw [eq]
  simpa only [mul_comm t ‖H‖] using out

/-- The order-42 packet certificate's numerical remainder bound. -/
theorem degree_42 (H : Mat I) (herm : Hᴴ=H) (h : ‖H‖≤4) :
    let K := DrivenContour.Chip.negI • H
    ‖evolution H 1-(∑ k ∈ range 43, ((k.factorial:ℝ)⁻¹) • K^k)‖ ≤ 4^43/(Nat.factorial 43:ℝ) := by
  intro K
  have b := unitary_taylor H herm 1 (by norm_num) 43
  dsimp only at b
  simp only [one_pow,one_div,mul_one] at b
  exact b.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (Nat.cast_nonneg _))

/-- An entrywise modulus error from the unitary Taylor bound gives the
outward squared-modulus padding used by the integer certificate. -/
theorem squared_modulus_padding (x y : ℂ) (r : ℝ) (hx : ‖x‖≤1) (hr : ‖x-y‖≤r) :
    ‖y‖^2-r*(2+r)≤‖x‖^2 := by
  have reverse : ‖y-x‖≤r := (norm_sub_rev y x).trans_le hr
  have yr : ‖y‖≤1+r := calc
    _ = ‖y-x+x‖ := congrArg norm (sub_add_cancel y x).symm
    _ ≤ ‖y-x‖+‖x‖ := norm_add_le _ _
    _ ≤ r+1 := add_le_add reverse hx
    _ = _ := add_comm _ _
  have diff : ‖y‖-‖x‖≤r := (norm_sub_norm_le y x).trans reverse
  have nonneg : 0≤r := (norm_nonneg _).trans hr
  have d : (‖x‖+‖y‖)*(‖y‖-‖x‖)≤(2+r)*r :=
    (mul_le_mul_of_nonneg_left diff (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) nonneg)
  nlinarith

end
end MemoryProofs.PacketIntegerTail

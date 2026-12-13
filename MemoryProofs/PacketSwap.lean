import MemoryProofs.PacketHamiltonianVolterra
import MemoryProofs.DecodedProtocol

namespace MemoryProofs.PacketSwap
open Matrix MemoryProofs.Thermal MemoryProofs.DrivenContour
open MemoryProofs.PacketHamiltonianVolterra MemoryProofs.SwapTransport
open scoped Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {A L : Type*} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
local instance : NormedAlgebra ℝ (Mat A) := NormedAlgebra.restrictScalars ℝ ℂ (Mat A)
local instance : NormedSpace ℝ (Matrix A L ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix A L ℂ)

/-- Integrate a dressed swap on the actual joint orbit of a hold.
At switches the commutator uses the generator on the right. -/
theorem flow_move (H : ℝ → Mat A) (P : Flow H) (herm : ∀ s, (H s)ᴴ=H s)
    (S : Mat A) (C : Matrix A L ℂ) {t m : ℝ} (ht : 0≤t)
    (bound : ∀ s∈Set.Ico 0 t,
      ‖(S*(Chip.negI • H s)-(Chip.negI • H s)*S)*(P.U s*C)‖≤m) :
    ‖(P.U t*S-S*P.U t)*C‖≤m*t := by
  let G s := Chip.negI • H s
  let f := fun s => (P.U t*(P.U s)ᴴ*S*P.U s)*C
  let d := fun s => (P.U t*(P.U s)ᴴ)*((S*G s-G s*S)*(P.U s*C))
  have adj (s : ℝ) :
      HasDerivWithinAt (fun s => (P.U s)ᴴ) (-(P.U s)ᴴ*G s) (Set.Ici s) s := by
    have h := ContourIntegrals.adjoint.hasFDerivAt.comp_hasDerivWithinAt s (P.equation s)
    change HasDerivWithinAt (fun s => (P.U s)ᴴ) ((G s*P.U s)ᴴ) (Set.Ici s) s at h
    have skew : (G s)ᴴ=-(G s) := by
      have sign : star Chip.negI = -Chip.negI := by simp [Chip.negI,Complex.star_def]
      simp only [G,Matrix.conjTranspose_smul,herm,sign,neg_smul]
    simpa only [Matrix.conjTranspose_mul,skew,Matrix.mul_neg,Matrix.neg_mul] using h
  have derivative (s : ℝ) : HasDerivWithinAt f (d s) (Set.Ici s) s := by
    have a := (((hasDerivWithinAt_const s (Set.Ici s) (P.U t)).mul (adj s)).mul
      (hasDerivWithinAt_const s (Set.Ici s) S)).mul (P.equation s)
    have applied := (rightColumn C).hasFDerivAt.comp_hasDerivWithinAt s a
    change HasDerivWithinAt f ((((0*(P.U s)ᴴ+P.U t* (-(P.U s)ᴴ*G s))*S+P.U t*(P.U s)ᴴ*0)*P.U s+
      P.U t*(P.U s)ᴴ*S*(G s*P.U s))*C) (Set.Ici s) s at applied
    convert applied using 1
    dsimp only [d]
    simp only [zero_mul,mul_zero,zero_add,add_zero,Matrix.mul_neg,Matrix.neg_mul,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.add_mul,Matrix.mul_assoc]
    abel
  have cont : Continuous f :=
    (rightColumn C).continuous.comp (((continuous_const.mul
      (ContourIntegrals.adjoint.continuous.comp P.continuous_U)).mul continuous_const).mul P.continuous_U)
  have major (s : ℝ) (hs : s∈Set.Ico 0 t) : ‖d s‖≤m := by
    have ut : ‖P.U t‖≤1 := MemoryProofs.CarrierSwap.opnorm_of_gram _ (mul_eq_one_comm.mp (P.unitary_U t))
    have us : ‖(P.U s)ᴴ‖≤1 := MemoryProofs.CarrierSwap.opnorm_of_gram _ (by
      rw [Matrix.conjTranspose_conjTranspose,P.unitary_U])
    have ad : ‖P.U t*(P.U s)ᴴ‖≤1 := (norm_mul_le ..).trans
      ((mul_le_mul ut us (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    change ‖(P.U t*(P.U s)ᴴ)*((S*G s-G s*S)*(P.U s*C))‖≤_
    exact (Matrix.l2_opNorm_mul ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ad).trans (bound s hs))
  have out := norm_image_sub_le_of_norm_deriv_right_le_segment cont.continuousOn
    (fun s _ => derivative s) major t ⟨ht,le_rfl⟩
  simp only [f,P.start,Matrix.conjTranspose_one,P.unitary_U,Matrix.one_mul,Matrix.mul_one,sub_zero] at out
  rw [Matrix.sub_mul,norm_sub_rev]
  exact out

/-- A uniform unsafe-collar amplitude times the generator norm bounds
logical transport through the entire piecewise-constant schedule. -/
theorem flow_collar (H : ℝ → Mat A) (P : Flow H) (herm : ∀ s, (H s)ᴴ=H s)
    (S Q : Mat A) (C : Matrix A L ℂ) {t J leak : ℝ}
    (ht : 0≤t) (hJ : 0≤J) (swapNorm : ‖S‖≤1)
    (safe : ∀ s∈Set.Ico 0 t, (H s*S-S*H s)*(1-Q)=0)
    (amp : ∀ s∈Set.Ico 0 t, ‖Q*(P.U s*C)‖≤leak)
    (strength : ∀ s∈Set.Ico 0 t, ‖H s‖≤J) :
    ‖(P.U t*S-S*P.U t)*C‖≤2*J*leak*t := by
  refine flow_move H P herm S C ht (fun s hs => ?_)
  have eq : (S*(Chip.negI • H s)-(Chip.negI • H s)*S)*(P.U s*C)=
      (-Chip.negI) • ((H s*S-S*H s)*(P.U s*C)) := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,neg_smul]
    rw [← smul_neg,← Matrix.neg_mul,neg_sub]
  rw [eq,norm_smul,Chip.negI,neg_neg,Complex.norm_I,one_mul]
  have h := MemoryProofs.DecodedProtocol.safe_column (H s) S S Q (P.U s*C)
    swapNorm swapNorm (safe s hs)
  have nonneg : 0 ≤ ‖Q*(P.U s*C)‖ := norm_nonneg (Q*(P.U s*C))
  have op := mul_le_mul_of_nonneg_left (strength s hs) (by norm_num : (0:ℝ)≤2)
  exact h.trans (mul_le_mul op (amp s hs) nonneg (by positivity : 0≤2*J))

end
end MemoryProofs.PacketSwap

import MemoryProofs.TensorDynamics
import MemoryProofs.TraceEstimates

namespace MemoryProofs.SpinPartition
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Diagonal MemoryProofs.TensorDynamics
open MemoryProofs.BranchExpansion MemoryProofs.CarrierSwap
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
variable {S B J : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype J]

def joint (K : Mat S) (E : B → ℝ) (A : J → Mat S) (F : J → Mat B) :=
  system B K + reservoir S (realDiag E) + ∑ j, A j ⊗ₖ F j

theorem joint_hermitian (K : Mat S) (E : B → ℝ) (A : J → Mat S) (F : J → Mat B)
    (hk : Kᴴ=K) (ha : ∀ j, (A j)ᴴ=A j) (hf : ∀ j, (F j)ᴴ=F j) :
    (joint K E A F).IsHermitian := by
  have he : (realDiag E)ᴴ=realDiag E := by
    ext i j; by_cases h : i=j <;> simp [realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,Ne.symm,Complex.star_def]
  change (_+_+_)ᴴ=_+_+_
  simp only [joint,system,reservoir,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    Matrix.conjTranspose_add,Matrix.conjTranspose_sum,adj_tensor,Matrix.conjTranspose_one,hk,he,ha,hf]

theorem change_basis (U K : Mat S) (E : B → ℝ) (A : J → Mat S) (F : J → Mat B) (hu : Uᴴ*U=1) :
    (system B U)ᴴ*joint K E A F*system B U =
      joint (Uᴴ*K*U) E (fun j => Uᴴ*A j*U) F := by
  have e (X : Mat S) (Y : Mat B) :
      (system B U)ᴴ*(X ⊗ₖ Y)*system B U=(Uᴴ*X*U) ⊗ₖ Y := by
    change (U ⊗ₖ (1:Mat B))ᴴ*(X ⊗ₖ Y)*(U ⊗ₖ (1:Mat B))=_
    rw [adj_tensor,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  unfold joint
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul]
  change _*(K ⊗ₖ 1)*_+_*((1:Mat S) ⊗ₖ realDiag E)*_+_ = _
  simp only [e,Matrix.mul_one,hu]; rfl

theorem trace_basis {D : Type*} [Fintype D] [DecidableEq D] (W H : Mat D) (z : ℂ) (unit : Wᴴ*W=1) :
    (heat (Wᴴ*H*W) z).trace=(heat H z).trace := by
  have inv := Matrix.inv_eq_left_inv unit
  have iw := (Matrix.isUnit_iff_isUnit_det W).mpr (Matrix.isUnit_det_of_left_inverse unit)
  unfold heat
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← inv,Matrix.exp_conj' ℂ W _ iw,Matrix.trace_mul_comm _ W,
    ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_left_inverse unit),Matrix.one_mul]

theorem diagonal (K : Mat S) (E : B → ℝ) (A : J → Mat S) (F : J → Mat B)
    (center : ∀ j b, F j b b=0) (a : S) (b : B) :
    joint K E A F (a,b) (a,b)=K a a+(E b:ℂ) := by
  change ((K ⊗ₖ (1:Mat B))+((1:Mat S) ⊗ₖ (realDiag E))+(∑ j, A j ⊗ₖ F j)) (a,b) (a,b)=_
  simp [Matrix.kronecker_apply,Matrix.sum_apply,realDiag,center]

def bathZ (E : B → ℝ) (β : ℝ) := ∑ b, Real.exp (-β*E b)

omit [DecidableEq B] in
theorem bathZ_pos [Nonempty B] (E : B → ℝ) (β : ℝ) : 0<bathZ E β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- All joint diagonal trial states can be used after diagonalizing the
spin. Every linear field has zero number-basis diagonal, including at cutoff. -/
theorem lower (K : Mat S) (E : B → ℝ) (A : J → Mat S) (F : J → Mat B)
    (hk : K.IsHermitian) (hh : (joint K E A F).IsHermitian) (center : ∀ j b, F j b b=0) (β : ℝ) :
    (∑ a, Real.exp (-β*hk.eigenvalues a))*bathZ E β ≤ (heat (joint K E A F) (-(β:ℂ))).trace.re := by
  let U : Mat S := hk.eigenvectorUnitary
  let W := system B U
  have unit : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hk.eigenvectorUnitary.2
  have unitW : Wᴴ*W=1 := tensor_unit U (1:Mat B) unit (by simp [gramUnit])
  have basis : Uᴴ*K*U=realDiag hk.eigenvalues := hk.star_mul_self_mul_eq_diagonal
  let H := joint K E A F
  have herm : (Wᴴ*H*W).IsHermitian := by
    change (Wᴴ*H*W)ᴴ=Wᴴ*H*W
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,show Hᴴ=H from hh,Matrix.mul_assoc]
  have d (a : S) (b : B) : ((Wᴴ*H*W) (a,b) (a,b)).re=hk.eigenvalues a+E b := by
    change (((system B U)ᴴ*joint K E A F*system B U) (a,b) (a,b)).re=_
    rw [change_basis _ _ _ _ _ unit,basis,diagonal _ _ _ _ center]
    simp [realDiag]
  rw [← trace_basis W H (-(β:ℂ)) unitW]
  unfold bathZ
  rw [Finset.sum_mul]
  change _≤(∑ p, (heat (Wᴴ*H*W) (-(β:ℂ))) p p).re
  rw [Complex.re_sum,Fintype.sum_prod_type]
  apply sum_le_sum; intro a _
  rw [Finset.mul_sum]
  apply sum_le_sum; intro b _
  rw [← Real.exp_add,← mul_add,← d]
  simpa only [Complex.ofReal_neg,heat] using TraceEstimates.exponential_diagonal (Wᴴ*H*W) herm (-β) (a,b)

/-- A single trial eigenvalue also gives the shifted or unshifted relative
partition bound, independently of the number or norm of oscillator fields. -/
theorem relative [Nonempty B] (K : Mat S) (E : B → ℝ) (A : J → Mat S) (F : J → Mat B)
    (hk : K.IsHermitian) (hh : (joint K E A F).IsHermitian) (center : ∀ j b, F j b b=0)
    (a : S) {β δ : ℝ} (hp : 0≤β) (trial : hk.eigenvalues a≤δ) :
    Real.exp (-β*δ) ≤ (heat (joint K E A F) (-(β:ℂ))).trace.re / bathZ E β := by
  apply (le_div_iff₀ (bathZ_pos E β)).2
  apply LE.le.trans _ (lower K E A F hk hh center β)
  apply mul_le_mul_of_nonneg_right _ (bathZ_pos E β).le
  apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left trial (neg_nonpos.mpr hp))).trans
  exact single_le_sum (f := fun i => Real.exp (-β*hk.eigenvalues i)) (fun i _ => (Real.exp_pos _).le) (mem_univ a)

end
end MemoryProofs.SpinPartition

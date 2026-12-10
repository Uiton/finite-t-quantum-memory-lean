import MemoryProofs.OrderedVolume
import MemoryProofs.DisorderedPartition
namespace MemoryProofs.CodeWeights
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Diagonal
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem spectrum_sum (Q : Mat S) (h : Q.IsHermitian) : Q.trace.re=∑ i, h.eigenvalues i := by
  let U : Mat S := h.eigenvectorUnitary
  have unit : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2
  have spec : Q=U*realDiag h.eigenvalues*Uᴴ := h.spectral_theorem
  have eq := congrArg (fun X : Mat S => X.trace.re) spec
  dsimp only at eq
  rw [Matrix.trace_mul_comm _ Uᴴ,← Matrix.mul_assoc,unit,Matrix.one_mul] at eq
  simpa only [realDiag,Matrix.trace_diagonal,Complex.re_sum,Complex.ofReal_re] using eq

theorem weighted_trace (Q X : Mat S) (hq : Q.PosSemidef) : ‖(Q*X).trace‖≤Q.trace.re*‖X‖ := by
  let h := hq.isHermitian
  let U : Mat S := h.eigenvectorUnitary
  have u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2
  have co := mul_eq_one_comm.mp u
  let Y := Uᴴ*X*U
  have normY : ‖Y‖=‖X‖ := by
    unfold Y; rw [Sylvester.right_norm co,Sylvester.left_norm (U := Uᴴ) (by simpa only [Matrix.conjTranspose_conjTranspose] using co)]
  have eq : (Q*X).trace=(realDiag h.eigenvalues*Y).trace := by
    have spec : Q=U*realDiag h.eigenvalues*Uᴴ := h.spectral_theorem
    have r := congrArg (fun A : Mat S => (A*X).trace) spec
    change (Q*X).trace=(U*realDiag h.eigenvalues*Uᴴ*X).trace at r
    rw [r,Matrix.mul_assoc U,Matrix.mul_assoc U,Matrix.trace_mul_comm U]; simp only [Y,Matrix.mul_assoc]
  rw [eq,spectrum_sum Q h,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum; intro i _
  change ‖(realDiag h.eigenvalues*Y) i i‖≤_
  rw [realDiag,Matrix.diagonal_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hq.eigenvalues_nonneg i)]
  exact mul_le_mul_of_nonneg_left ((OrderedVolume.entry_le_norm Y i i).trans_eq normY) (hq.eigenvalues_nonneg i)

theorem square_psd (η : Mat S) (herm : η.IsHermitian) : (η^2).PosSemidef := by
  simpa only [pow_two,show ηᴴ=η from herm] using Matrix.posSemidef_conjTranspose_mul_self η

theorem square_trace (η : Mat S) (h : η.IsHermitian) : (η^2).trace.re=∑ i, (h.eigenvalues i)^2 := by
  let U : Mat S := h.eigenvectorUnitary
  have unit : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2
  let D := realDiag h.eigenvalues
  have spec : η=U*D*Uᴴ := h.spectral_theorem
  have sq : η^2=U*(D*D)*Uᴴ := by
    rw [pow_two,spec]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U,unit,Matrix.one_mul]
  rw [sq,Matrix.trace_mul_comm _ Uᴴ,← Matrix.mul_assoc,unit,Matrix.one_mul]
  simp [D,realDiag,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,pow_two]

theorem purity (η : Mat S) (pos : η.PosSemidef) (unit : η.trace.re=1) : (η^2).trace.re≤1 := by
  let h := pos.isHermitian
  have tot : (∑ i, h.eigenvalues i)=1 := (spectrum_sum η h).symm.trans unit
  rw [square_trace η h,← tot]
  apply sum_le_sum; intro i _
  have le : h.eigenvalues i≤1 := (single_le_sum (f := h.eigenvalues) (fun j _ => pos.eigenvalues_nonneg j) (mem_univ i)).trans_eq tot
  rw [pow_two]; exact mul_le_of_le_one_right (pos.eigenvalues_nonneg i) le

theorem mixed (P : Mat S) (idemp : P^2=P) {D : ℝ} (tr : P.trace.re=D) (pos : 0<D) :
    let η := (D:ℂ)⁻¹ • P
    (η^2).trace.re=D⁻¹ := by
  simp only [smul_pow,idemp,Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.re_ofReal_mul,tr]
  field_simp
  ring

end
end MemoryProofs.CodeWeights

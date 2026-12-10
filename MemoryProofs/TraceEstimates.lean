import MemoryProofs.Gibbs
import MemoryProofs.CheckGate
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
namespace MemoryProofs.TraceEstimates
open Matrix MemoryProofs.Diagonal MemoryProofs.Thermal MemoryProofs.Gibbs
open scoped Matrix.L2OpNorm BigOperators ComplexConjugate
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem diag_re (U : Mat n) (f : n → ℝ) (i : n) :
    ((U*realDiag f*Uᴴ) i i).re = ∑ j, Complex.normSq (U i j)*f j := by
  rw [Matrix.mul_apply]; simp only [realDiag,Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def,Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  have h : U i j*(f j:ℂ)*conj (U i j) = ((Complex.normSq (U i j)*f j:ℝ):ℂ) := by
    rw [Complex.ofReal_mul,← Complex.mul_conj]; ring
  rw [h,Complex.ofReal_re]

theorem exponential_diagonal (H : Mat n) (hH : H.IsHermitian) (a : ℝ) (i : n) :
    Real.exp (a*(H i i).re) ≤ ((NormedSpace.exp ℂ ((a:ℂ) • H)) i i).re := by
  let U : Mat n := hH.eigenvectorUnitary
  let e := hH.eigenvalues
  have unit : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have co : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have decomp : H=U*realDiag e*Uᴴ := hH.spectral_theorem
  have inv : U⁻¹=Uᴴ := Matrix.inv_eq_left_inv unit
  have iu : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse unit)
  have sum : ∑ j, Complex.normSq (U i j)=1 := by
    have eq := diag_re U (fun _ => 1) i; simpa [realDiag,co] using eq.symm
  have eig : (H i i).re=∑ j,Complex.normSq (U i j)*e j := decomp ▸ diag_re U e i
  have hs : (a:ℂ) • H=U*((a:ℂ) • realDiag e)*U⁻¹ := by
    rw [inv,Matrix.mul_smul,Matrix.smul_mul,decomp]
  rw [hs,Matrix.exp_conj ℂ U _ iu,inv,exp_realDiag,diag_re,eig,Finset.mul_sum]
  have jensen := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun j => Complex.normSq (U i j))
    (p := fun j => a*e j) (fun j _ => Complex.normSq_nonneg _) sum (by simp)
  simpa only [smul_eq_mul,mul_left_comm] using jensen

/-- Jensen on any orthonormal subset of trial basis states. Choose a code
vector times a free bath energy basis and δ as the interaction/disorder shift. -/
theorem partition_lower {b : Type*} [Fintype b] (H : Mat n) (hH : H.IsHermitian)
    (trial : b ↪ n) (E : b → ℝ) (β δ : ℝ) (hβ : 0≤β)
    (diag : ∀ j, (H (trial j) (trial j)).re ≤ E j+δ) :
    Real.exp (-β*δ)*(∑ j,Real.exp (-β*E j)) ≤
      (NormedSpace.exp ℂ ((-β:ℂ) • H)).trace.re := by
  let U := NormedSpace.exp ℂ ((-β:ℂ) • H)
  have jens i : Real.exp (-β*(H i i).re) ≤ (U i i).re := by
    simpa [U] using exponential_diagonal H hH (-β) i
  rw [Finset.mul_sum]
  calc _ ≤ ∑ j, (U (trial j) (trial j)).re := by
            apply Finset.sum_le_sum; intro j _
            rw [← Real.exp_add]
            apply LE.le.trans _ (jens _); apply Real.exp_le_exp.mpr
            nlinarith [mul_le_mul_of_nonneg_left (diag j) hβ]
       _ = ∑ i ∈ Finset.univ.map trial, (U i i).re := by rw [Finset.sum_map]
       _ ≤ ∑ i, (U i i).re := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
           (Real.exp_pos _).le.trans (jens i))
       _ = _ := by simp [Matrix.trace,Matrix.diag,U]

theorem inverse_gibbs (H : Mat n) (β Z : ℝ) (hZ : Z≠0) :
    (equilibrium H β Z)⁻¹ = (Z:ℂ) • NormedSpace.exp ℂ ((β:ℂ) • H) := by
  apply Matrix.inv_eq_right_inv
  unfold equilibrium
  have h : ((-β:ℂ) • H) + ((β:ℂ) • H)=0 := by rw [← add_smul]; simp
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ (by exact_mod_cast hZ),one_smul,
    ← Matrix.exp_add_of_commute ℂ _ _ (((Commute.refl H).smul_left _).smul_right _),h,NormedSpace.exp_zero]

/-- Work identity at Petz order two. The positive imaginary branch has length β
and the negative branch has length 2β. -/
theorem work_identity (H X : Mat n) (β Z : ℝ) (hZ : Z≠0) (hX : Xᴴ*X=1) :
    expect ((push X (equilibrium H β Z))^2) (equilibrium H β Z)⁻¹ =
      (NormedSpace.exp ℂ (((-2*β:ℝ):ℂ) • H)*Xᴴ*NormedSpace.exp ℂ ((β:ℂ) • H)*X).trace.re / Z := by
  let A := NormedSpace.exp ℂ ((-β:ℂ) • H)
  let B := NormedSpace.exp ℂ ((β:ℂ) • H)
  have sq : A*A=NormedSpace.exp ℂ (((-2*β:ℝ):ℂ) • H) := by
    change NormedSpace.exp ℂ ((-(β:ℂ)) • H)*NormedSpace.exp ℂ ((-(β:ℂ)) • H) =
      NormedSpace.exp ℂ (((-2*β:ℝ):ℂ) • H)
    rw [← Matrix.exp_add_of_commute ℂ _ _ (Commute.refl _),← add_smul]
    exact congrArg (fun z : ℂ => NormedSpace.exp ℂ (z • H)) (by push_cast; ring)
  have pair : (X*A*Xᴴ)*(X*A*Xᴴ)=X*(A*A)*Xᴴ := calc
    _ = X*A*(Xᴴ*X)*A*Xᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hX]; simp only [Matrix.mul_one,Matrix.mul_assoc]
  have cycle : (X*(A*A)*Xᴴ*B).trace=(A*A*Xᴴ*B*X).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm X ((A*A)*(Xᴴ*B))
  rw [inverse_gibbs H β Z hZ]
  unfold expect push equilibrium
  change (((X*((Z:ℂ)⁻¹ • A)*Xᴴ)^2)*((Z:ℂ) • B)).trace.re=_
  have sc : X*((Z:ℂ)⁻¹ • A)*Xᴴ = (Z:ℂ)⁻¹ • (X*A*Xᴴ) := by rw [Matrix.mul_smul,Matrix.smul_mul]
  have cz : (Z:ℂ)≠0 := by exact_mod_cast hZ
  have eq : ((X*((Z:ℂ)⁻¹ • A)*Xᴴ)^2)*((Z:ℂ) • B) = (Z:ℂ)⁻¹ • (X*(A*A)*Xᴴ*B) := by
    rw [sc]; simp only [pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pair]
    apply congrArg (fun z : ℂ => z • (X*(A*A)*Xᴴ*B)); field_simp
  rw [eq,Matrix.trace_smul,smul_eq_mul,cycle,sq,← Complex.ofReal_inv,Complex.re_ofReal_mul]
  change _ = (NormedSpace.exp ℂ (((-2*β:ℝ):ℂ) • H)*Xᴴ*B*X).trace.re/Z
  ring

end
end MemoryProofs.TraceEstimates

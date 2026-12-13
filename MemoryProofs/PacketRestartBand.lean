import MemoryProofs.PacketRestart

namespace MemoryProofs.PacketRestartBand
open Matrix MemoryProofs.Thermal MemoryProofs.CarrierSwap
open MemoryProofs.ReducedChannel MemoryProofs.PacketRestart
open scoped Matrix.L2OpNorm ComplexInnerProductSpace
noncomputable section
set_option autoImplicit false

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B]

/-- Project a comparison carrier into the entrance band and normalize
it. The resulting bound is uniform over the logical dilation columns. -/
theorem restart_column (D : Dilation L L B) (G : Mat L) (unitG : Gᴴ*G=1)
    (x y : EuclideanSpace ℂ B) (unit : ‖x‖=1) (orth : ⟪x-y, y⟫=0)
    {ε η : ℝ} (hη : 0 ≤ η) (small : η<1) (weight : 1-η ≤ ‖y‖^2)
    (comparison : ‖D-prep L (fun b => x b)*G‖≤ε) :
    let z := ((‖y‖⁻¹ : ℝ):ℂ) • y
    mass (fun b => z b)=1 ∧
      ‖D-prep L (fun b => z b)*G‖≤ε+Real.sqrt (2*η) := by
  intro z
  obtain ⟨unitZ,close⟩ := normalized_projection_close x y unit orth hη small weight
  have summass (w : EuclideanSpace ℂ B) : mass (fun b => w b)=‖w‖^2 :=
    (PiLp.norm_sq_eq_of_L2 (fun _ : B => ℂ) w).symm
  refine ⟨by rw [summass,unitZ,one_pow],?_⟩
  let A := prep L (fun b => x b)*G
  let B' := prep L (fun b => z b)*G
  have normG := opnorm_of_gram G unitG
  have dprep : prep L (fun b => x b)-prep L (fun b => z b)=prep L (fun b => (x-z) b) := by
    ext i j
    by_cases same : i.1=j <;> simp [prep,same]
  have change : ‖A-B'‖≤‖x-z‖ := by
    rw [show A-B'=(prep L (fun b => x b)-prep L (fun b => z b))*G from
      (Matrix.sub_mul ..).symm,dprep]
    have b := norm_prep (L := L) (fun b => (x-z) b)
    rw [summass,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at b
    exact (Matrix.l2_opNorm_mul ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) normG).trans b)
  have eq : D-B'=(D-A)+(A-B') := by abel
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add comparison (change.trans close))

/-- A nearly isometric restart column can be normalized without a
dimension-dependent loss. The normalization stays on the already
selected gauge support. -/
theorem normalize_column [Nonempty L] (D : Dilation L L B) (G : Mat L)
    (unitD : Dᴴ*D=1) (unitG : Gᴴ*G=1) (x : EuclideanSpace ℂ B)
    {δ : ℝ} (small : δ<1) (close : ‖D-prep L (fun i => x i)*G‖≤δ) :
    let z := ((‖x‖⁻¹ : ℝ):ℂ) • x
    mass (fun i => z i)=1 ∧ ‖D-prep L (fun i => z i)*G‖≤2*δ := by
  intro z
  let A := prep L (fun i => x i)*G
  have summass (w : EuclideanSpace ℂ B) : mass (fun b => w b)=‖w‖^2 :=
    (PiLp.norm_sq_eq_of_L2 (fun _ : B => ℂ) w).symm
  have idNorm : ‖(1:Mat L)‖=1 := norm_one
  have normD : ‖D‖=1 := by
    have sq := Matrix.l2_opNorm_conjTranspose_mul_self D
    rw [unitD,idNorm] at sq
    nlinarith [norm_nonneg D]
  have gramA : Aᴴ*A=(‖x‖^2:ℝ) • (1:Mat L) := by
    unfold A
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (prep L (fun i => x i))ᴴ,
      gram_prep,summass,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,unitG]
    rfl
  have normA : ‖A‖=‖x‖ := by
    have sq := Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [gramA,norm_smul,Real.norm_of_nonneg (sq_nonneg _),idNorm,mul_one] at sq
    nlinarith [norm_nonneg A,norm_nonneg x]
  have difference := (abs_norm_sub_norm_le D A).trans close
  rw [normD,normA] at difference
  have nx : 0 < ‖x‖ := by linarith [(abs_le.mp difference).2]
  have zunit : ‖z‖=1 := by
    dsimp only [z]
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr nx.le),inv_mul_cancel₀ nx.ne']
  have near : ‖x-z‖≤δ := by
    have dx : x-z=((1-‖x‖⁻¹ : ℝ):ℂ) • x := by
      dsimp only [z]
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    rw [dx,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ = |(1-‖x‖⁻¹)*‖x‖| := by rw [abs_mul,abs_of_nonneg nx.le]
      _ = |1-‖x‖| := by rw [sub_mul,one_mul,inv_mul_cancel₀ nx.ne',abs_sub_comm]
      _ ≤ _ := difference
  let B' := prep L (fun b => z b)*G
  have dprep : prep L (fun b => x b)-prep L (fun b => z b)=prep L (fun b => (x-z) b) := by
    ext i j
    by_cases same : i.1=j <;> simp [prep,same]
  have delta : ‖A-B'‖≤δ := by
    rw [show A-B'=(prep L (fun b => x b)-prep L (fun b => z b))*G from
      (Matrix.sub_mul ..).symm,dprep]
    have q := norm_prep (L := L) (fun b => (x-z) b)
    rw [summass,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at q
    exact (Matrix.l2_opNorm_mul ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (opnorm_of_gram G unitG)).trans (q.trans near))
  refine ⟨by rw [summass,zunit,one_pow],?_⟩
  rw [show D-B'=(D-A)+(A-B') by abel]
  exact (norm_add_le ..).trans ((add_le_add close delta).trans_eq (by ring))

end
end MemoryProofs.PacketRestartBand

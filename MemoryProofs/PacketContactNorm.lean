import MemoryProofs.CSSPhysicalContacts

namespace MemoryProofs.PacketContactNorm
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketSupport
open MemoryProofs.PacketExchangeSupport MemoryProofs.PacketCheckReadout
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

section Spectrum
variable {I X : Type*} [Fintype I] [DecidableEq I] [DecidableEq X]

omit [DecidableEq I] in
theorem preserve_eigenvector {A B : Mat I} (comm : Commute A B)
    (v : I → ℂ) (ev : ℂ) (eig : A *ᵥ v=ev • v) :
    A *ᵥ (B *ᵥ v)=ev • (B *ᵥ v) := by
  rw [Matrix.mulVec_mulVec,comm.eq,← Matrix.mulVec_mulVec,eig,Matrix.mulVec_smul]

/-- Refine a nonzero eigenvector to a common check eigenvector while
preserving every check eigenvalue already fixed on the input vector. -/
theorem joint_sign_vector (D : Mat I) (Z : X → Mat I)
    (same : ∀ i, Commute D (Z i)) (comm : ∀ i j, Commute (Z i) (Z j))
    (square : ∀ i, Z i*Z i=1) (s : Finset X) (ev : ℂ)
    (v : I → ℂ) (nz : v ≠ 0) (eig : D *ᵥ v=ev • v) :
    ∃ w : I → ℂ, w ≠ 0 ∧ D *ᵥ w=ev • w ∧
      (∀ i ∈ s, ∃ b : Bool, Z i *ᵥ w=(sign b:ℂ) • w) ∧
      ∀ i (c : ℂ), Z i *ᵥ v=c • v → Z i *ᵥ w=c • w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,nz,eig,by simp,fun _ _ h => h⟩
  | insert i s _ ih =>
    obtain ⟨w,hw,he,hs,old⟩ := ih
    let B := 1-Z i
    by_cases zero : B *ᵥ w=0
    · have new : Z i *ᵥ w=w := by
        change (1-Z i) *ᵥ w=0 at zero
        rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at zero
        exact zero.symm
      refine ⟨w,hw,he,?_,old⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨false,by simpa [sign] using new⟩
      · exact hs j hj
    · have commute (j : X) : Commute (Z j) B :=
        (Commute.one_right (Z j)).sub_right (comm j i)
      refine ⟨B *ᵥ w,zero,preserve_eigenvector ((Commute.one_right D).sub_right (same i)) w ev he,?_,?_⟩
      swap
      · exact fun j c h => preserve_eigenvector (commute j) w c (old j c h)
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · have eq : Z j*B= -B := by
          simp [B,Matrix.mul_sub,square,neg_sub]
        refine ⟨true,?_⟩
        rw [Matrix.mulVec_mulVec,eq,Matrix.neg_mulVec]
        simp [sign]
      · obtain ⟨b,hb⟩ := hs j hj
        exact ⟨b,preserve_eigenvector (commute j) w _ hb⟩

/-- Every physical eigenvalue of the signed check sum is a candidate drop,
including eigenvectors outside a chosen syndrome embedding. -/
theorem signed_eigenvalue_mem (Z : X → Mat I) (s : Finset X)
    (comm : ∀ i j, Commute (Z i) (Z j)) (square : ∀ i, Z i*Z i=1)
    (ev : ℝ) (v : I → ℂ) (nz : v ≠ 0)
    (eig : (∑ i ∈ s, -Z i) *ᵥ v=(ev:ℂ) • v) :
    ev ∈ candidates (fun _ : s => (1:ℝ)) := by
  classical
  let D := ∑ i ∈ s, -Z i
  have cd (i : X) : Commute D (Z i) :=
    Commute.sum_left s (fun j => -Z j) (Z i) (fun j _ => (comm j i).neg_left)
  obtain ⟨w,hw,he,hs,_⟩ := joint_sign_vector D Z cd comm square s (ev:ℂ) v nz eig
  choose b hb using fun i : s => hs i i.property
  let a (i : s) : ℝ := if b i then 1 else -1
  have mulSum : D *ᵥ w=(∑ i : s, (a i:ℂ)) • w := by
    have neg (i : s) : (-Z i) *ᵥ w=(a i:ℂ) • w := by
      rw [Matrix.neg_mulVec,hb i,← neg_smul]
      cases h : b i <;> simp [a,sign,h]
    have distribute (t : Finset s) :
        (∑ i ∈ t, -Z i) *ᵥ w=∑ i ∈ t, (-Z i) *ᵥ w := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih => rw [sum_insert hi,sum_insert hi,Matrix.add_mulVec,ih]
    change (∑ i ∈ s, -Z i) *ᵥ w=_
    rw [← Finset.sum_attach s,distribute]
    simp_rw [neg]
    rw [Finset.sum_smul]
    rfl
  have eq : (ev:ℂ)=∑ i : s, (a i:ℂ) := smul_left_injective ℂ hw (he.symm.trans mulSum)
  refine mem_image.mpr ⟨b,mem_univ _,?_⟩
  apply Complex.ofReal_injective
  rw [eq,Complex.ofReal_sum]

/-- A frequency polynomial evaluated on the full physical signed check
sum is a contraction. Each eigenvalue gives a zero or one coefficient. -/
theorem check_selector_norm (Z : X → Mat I) (s : Finset X)
    (herm : ∀ i, (Z i)ᴴ=Z i) (comm : ∀ i j, Commute (Z i) (Z j))
    (square : ∀ i, Z i*Z i=1) (ω : ℝ) :
    ‖Polynomial.aeval (∑ i ∈ s, -Z i) (gapPolynomial (candidates (fun _ : s => 1)) ω)‖ ≤ 1 := by
  let D := ∑ i ∈ s, -Z i
  have hD : D.IsHermitian := by
    show Dᴴ=D
    simp [D,Matrix.conjTranspose_sum,Matrix.conjTranspose_neg,herm]
  let U : Mat I := hD.eigenvectorUnitary
  let diag := Diagonal.realDiag hD.eigenvalues
  let p := gapPolynomial (candidates (fun _ : s => (1:ℝ))) ω
  have left : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hD.eigenvectorUnitary.2
  have right : U*Uᴴ=1 := mul_eq_one_comm.mp left
  have intertwine : D*U=U*diag := by
    conv_lhs => rw [show D=U*diag*Uᴴ from hD.spectral_theorem]
    rw [Matrix.mul_assoc, left,Matrix.mul_one]
  have eval := PacketContactConstruction.aeval_action U intertwine p
  have changeBasis : Polynomial.aeval D p=U*Polynomial.aeval diag p*Uᴴ := by
    rw [← eval,Matrix.mul_assoc,right,Matrix.mul_one]
  change ‖Polynomial.aeval D p‖ ≤ 1
  rw [changeBasis,Sylvester.right_norm (by simpa only [Matrix.conjTranspose_conjTranspose] using left),
    Sylvester.left_norm left]
  dsimp only [diag,p]
  rw [evaluate_diag]
  apply Diagonal.diag_norm_le _ zero_le_one
  intro i
  have eig : D *ᵥ (hD.eigenvectorBasis i)=(hD.eigenvalues i:ℂ) • (hD.eigenvectorBasis i) := by
    simpa only [RCLike.real_smul_eq_coe_smul] using hD.mulVec_eigenvectorBasis i
  have mem := signed_eigenvalue_mem Z s comm square _ _ (hD.eigenvectorBasis.orthonormal.ne_zero i) eig
  rw [indicator_eq _ mem]
  split <;> simp

end Spectrum

section Operators
open MemoryProofs.PrivatePacket MemoryProofs.PacketContactConstruction
variable {Y K X : Type*} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]

/-- The anticommutation of a single qubit factor lifts through the
full tensor of the corresponding check. -/
theorem tensor_anticommute_at (f : Y → Mat K) (i : Y) (B : Mat K)
    (anti : B*f i= -(f i*B)) :
    ModeTensor.localOp i B*ModeTensor.tensor f = -(ModeTensor.tensor f*ModeTensor.localOp i B) := by
  simp only [ModeTensor.localOp,ModeTensor.mul]
  ext x y
  simp only [ModeTensor.tensor,Matrix.neg_apply]
  rw [← Finset.mul_prod_erase _ _ (mem_univ i),← Finset.mul_prod_erase _ _ (mem_univ i)]
  simp only [if_pos rfl,if_true]
  have rest : (∏ j ∈ (univ : Finset Y).erase i, ((if i=j then B else 1)*f j) (x j) (y j)) =
      ∏ j ∈ (univ : Finset Y).erase i, (f j*(if i=j then B else 1)) (x j) (y j) := by
    apply prod_congr rfl
    intro j hj
    have ne : i ≠ j := (mem_erase.mp hj).1.symm
    simp [ne]
  rw [rest,anti,Matrix.neg_apply,neg_mul]

/-- Conjugating each flipped half-penalty by the Pauli turns its
contribution to the energy difference into the negative check sign. -/
theorem incident_difference (Z : X → Op Y K) (s : Finset X) (A : Op Y K)
    (square : A*A=1) (anti : ∀ i ∈ s, A*Z i= -(Z i*A)) :
    (∑ i ∈ s, PhysicalCNOT.penalty (Z i)) -
      A*(∑ i ∈ s, PhysicalCNOT.penalty (Z i))*A = ∑ i ∈ s, -Z i := by
  simp only [Matrix.mul_sum,Matrix.sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have flipped : A*Z i*A= -Z i := by
    rw [anti i hi,neg_mul,Matrix.mul_assoc,square,Matrix.mul_one]
  simp only [PhysicalCNOT.penalty,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,square,flipped]
  rw [← smul_sub,show (1-Z i)-(1- -Z i)=(-Z i)+(-Z i) by abel]
  exact PhysicalCNOT.half_double _

/-- A contraction on the private packet and a contractive frequency
selector yield the same bound for every system size. -/
theorem contact_norm_of_selector (A N R : Op Y K) (values : Finset ℝ) (ω : ℝ)
    (unitary : Aᴴ*A=1) (packet : ‖R‖ ≤ 1)
    (select : ‖Polynomial.aeval (N-A*N*A) (gapPolynomial values ω)‖ ≤ 1) :
    ‖physicalContact A N R values ω‖ ≤ 2*couplingScale ω := by
  let T := A*Polynomial.aeval (N-A*N*A) (gapPolynomial values ω)*R
  have transfer : ‖T‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul ..).trans
      (mul_le_one₀ ((Matrix.l2_opNorm_mul ..).trans
        (mul_le_one₀ (Diagonal.norm_unitary_le unitary) (norm_nonneg _) select))
        (norm_nonneg _) packet)
  have scale : 0 ≤ couplingScale ω := by
    unfold couplingScale
    split <;> positivity
  have sum : ‖T+Tᴴ‖ ≤ 2 := by
    apply (norm_add_le ..).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    linarith
  change ‖(couplingScale ω:ℂ) • (T+Tᴴ)‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg scale,mul_comm 2]
  exact mul_le_mul_of_nonneg_left sum scale

theorem twice_coupling_scale_le (ω : ℝ) : 2*couplingScale ω ≤ 2 := by
  unfold couplingScale
  split
  · have root : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have denom : 1 ≤ 2*Real.sqrt 2 := by linarith
    have bound : (2*Real.sqrt 2)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 denom
    linarith
  · norm_num

omit [Fintype K] [DecidableEq K] in
/-- The one-site component of a private packet is contractive on the
full physical tensor product for both frequencies. -/
theorem packet_component_norm (ω : Y → ℝ) (j : Y) : ‖packetComponent ω j‖ ≤ 1 := by
  let R : Mat Bool := if ω j=0 then PrivatePacket.flip else raising
  let f (b : Bool) : ℂ := if ω j=0 ∨ b=false then 1 else 0
  have gram : Rᴴ*R=Matrix.diagonal f := by
    ext a b
    by_cases h : ω j=0 <;> cases a <;> cases b <;>
      simp [R,f,h,PrivatePacket.flip,raising,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.univ_bool,Matrix.diagonal_apply]
  have lift : (ModeTensor.localOp j R)ᴴ * ModeTensor.localOp j R =
      ModeTensor.localOp j (Matrix.diagonal f) := by
    rw [ModeTensor.local_adjoint]
    simp only [ModeTensor.localOp,ModeTensor.mul]
    apply congrArg ModeTensor.tensor
    funext i
    by_cases h : j=i <;> simp [h,gram]
  have diagonal : ModeTensor.localOp j (Matrix.diagonal f) =
      Matrix.diagonal (fun x : Y → Bool => f (x j)) := by
    ext x y
    by_cases eq : x=y
    · subst y
      simp only [ModeTensor.diag_local,Matrix.diagonal_apply_eq]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
      unfold ModeTensor.localOp ModeTensor.tensor
      rw [Matrix.diagonal_apply_ne _ eq]
      apply prod_eq_zero (mem_univ i)
      by_cases same : j=i <;> simp [same,Matrix.diagonal_apply,Matrix.one_apply,hi]
  have bound : ‖Matrix.diagonal (fun x : Y → Bool => f (x j))‖ ≤ 1 := by
    apply Diagonal.diag_norm_le _ zero_le_one
    intro x
    dsimp only [f]
    split <;> simp
  rw [← diagonal,← lift,Matrix.l2_opNorm_conjTranspose_mul_self] at bound
  change ‖ModeTensor.localOp j R‖ ≤ 1
  nlinarith [norm_nonneg (ModeTensor.localOp j R)]

end Operators
end
end MemoryProofs.PacketContactNorm

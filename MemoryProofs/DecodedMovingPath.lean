import MemoryProofs.GaussianPinnedPulse
import MemoryProofs.LocalPauliExpansion

namespace MemoryProofs.DecodedMovingPath
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalCNOT MemoryProofs.PhysicalMoments MemoryProofs.NativeCNOTWork
open MemoryProofs.PhysicalBank MemoryProofs.CarrierSwap MemoryProofs.GaussianEndpoint
open MemoryProofs.SwapTransport MemoryProofs.DecodedHold MemoryProofs.SafeSwap
open scoped BigOperators Kronecker Matrix.L2OpNorm ComplexOrder
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 512
set_option autoImplicit false

section Frame
variable {P L S B A : Type*} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
  [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]

private def inFrame {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (U : Matrix X Y ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) : Mat X →ₐ[ℂ] Mat Y where
  toFun O := Uᴴ*O*U
  map_one' := by rw [Matrix.mul_one,left]
  map_zero' := by rw [Matrix.mul_zero,Matrix.zero_mul]
  map_add' O Q := by rw [Matrix.mul_add,Matrix.add_mul]
  map_mul' O Q := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,right,Matrix.one_mul]
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,left]

private def frameAssoc (L S B A : Type*) : (L × (S × B)) × A ≃ L × (S × (B × A)) :=
  (Equiv.prodAssoc L (S × B) A).trans (Equiv.prodCongr (Equiv.refl L) (Equiv.prodAssoc S B A))

/-- Change to decoder coordinates on the joint system and keep the
purification coordinate untouched. -/
def actionFrame (U : Matrix P (L × (S × B)) ℂ)
    (left : Uᴴ*U=1) (right : U*Uᴴ=1) :
    Mat P →ₐ[ℂ] Mat (L × (S × (B × A))) :=
  (Matrix.reindexAlgEquiv ℂ ℂ (frameAssoc L S B A)).toAlgHom.comp
    ((TensorDynamics.system A).comp (inFrame U left right))

private theorem actionFrame_apply (U : Matrix P (L × (S × B)) ℂ)
    (left : Uᴴ*U=1) (right : U*Uᴴ=1) (O : Mat P)
    (i j : L × (S × (B × A))) :
    actionFrame U left right O i j =
      (Uᴴ*O*U) (i.1,i.2.1,i.2.2.1) (j.1,j.2.1,j.2.2.1)*(1:Mat A) i.2.2.2 j.2.2.2 := rfl

theorem actionFrame_adjoint (U : Matrix P (L × (S × B)) ℂ)
    (left : Uᴴ*U=1) (right : U*Uᴴ=1) (O : Mat P) :
    (actionFrame (A := A) U left right O)ᴴ=actionFrame U left right Oᴴ := by
  ext ⟨l,s,b,a⟩ ⟨m,t,c,d⟩
  simp only [Matrix.conjTranspose_apply, actionFrame_apply, star_mul']
  rw [← Matrix.conjTranspose_apply (Uᴴ*O*U), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp [Matrix.one_apply,eq_comm]

/-- The transported evolution acts on the same prepared purification as
the physical propagator. -/
theorem actionFrame_carrier (U : Matrix P (L × (S × B)) ℂ)
    (left : Uᴴ*U=1) (right : U*Uᴴ=1) (O W : Mat P) :
    actionFrame U left right O *ᵥ carrier U W = carrier U (O*W) := by
  have eq : (Uᴴ*O*U)*(Uᴴ*W)=Uᴴ*(O*W) := by
    rw [Matrix.mul_assoc (Uᴴ*O),← Matrix.mul_assoc U,right,Matrix.one_mul,Matrix.mul_assoc]
  funext ⟨l,s,b,a⟩
  change _ = (Uᴴ*(O*W)) (l,s,b) a
  rw [← eq]
  simp only [Matrix.mulVec,dotProduct,carrier,Fintype.sum_prod_type,actionFrame_apply,Matrix.one_apply,
    mul_ite,mul_zero,ite_mul,mul_one,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Matrix.mul_apply]

omit [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype B] in
private theorem joint_submatrix (U : Matrix P (L × S) ℂ) :
    jointFrame (B := B) U = (U ⊗ₖ (1:Mat B)).submatrix id (Equiv.prodAssoc L S B).symm := rfl

omit [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype B] in
private theorem joint_adjoint_submatrix (U : Matrix P (L × S) ℂ) :
    (jointFrame (B := B) U)ᴴ = (Uᴴ ⊗ₖ (1:Mat B)).submatrix (Equiv.prodAssoc L S B).symm id := by
  ext ⟨l,s,b⟩ ⟨p,c⟩
  by_cases h : b=c <;> simp [jointFrame, Matrix.kronecker_apply, Matrix.one_apply,h,eq_comm]

omit [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] in
private theorem jointFrame_tensor (U : Matrix P (L × S) ℂ) (O : Mat P) (F : Mat B) :
    (jointFrame U)ᴴ*(O ⊗ₖ F)*jointFrame U =
      ((Uᴴ*O*U) ⊗ₖ F).submatrix (Equiv.prodAssoc L S B).symm (Equiv.prodAssoc L S B).symm := by
  let a := (Equiv.prodAssoc L S B).symm
  rw [joint_adjoint_submatrix,joint_submatrix]
  change ((Uᴴ ⊗ₖ (1:Mat B)).submatrix a id)*(O ⊗ₖ F)*
    ((U ⊗ₖ (1:Mat B)).submatrix id a) = _
  have first : (Uᴴ ⊗ₖ (1:Mat B)).submatrix a id * (O ⊗ₖ F) =
      ((Uᴴ*O) ⊗ₖ F).submatrix a id := by
    simpa only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using
      (Matrix.submatrix_mul_equiv (Uᴴ ⊗ₖ (1:Mat B)) (O ⊗ₖ F) a (Equiv.refl _) id)
  rw [first]
  simpa only [Equiv.coe_refl, ← Matrix.mul_kronecker_mul, Matrix.mul_one] using
    (Matrix.submatrix_mul_equiv ((Uᴴ*O) ⊗ₖ F) (U ⊗ₖ (1:Mat B)) a (Equiv.refl _) a)

omit [Fintype L] [Fintype S] in
theorem jointFrame_left (U : Matrix P (L × S) ℂ) (left : Uᴴ*U=1) :
    (jointFrame (B := B) U)ᴴ*jointFrame (B := B) U=(1:Mat (L × (S × B))) := by
  have h := jointFrame_tensor U (1:Mat P) (1:Mat B)
  rw [Matrix.one_kronecker_one,Matrix.mul_one,Matrix.mul_one,left,Matrix.one_kronecker_one] at h
  exact h.trans (by
    ext ⟨l,s,b⟩ ⟨m,t,c⟩
    simp [Matrix.one_apply,Prod.mk.injEq,and_assoc])

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Each physical generator letter separates into the decoded spin
letter, the same rotated bath letter, and the idle purifier. -/
theorem actionFrame_tensor (U : Matrix P (Chip L S T) ℂ)
    (left : (jointFrame (B := B) U)ᴴ*jointFrame U=1)
    (right : jointFrame (B := B) U*(jointFrame U)ᴴ=1)
    (O : Mat P) (F : Mat B) :
    actionFrame (A := A) (jointFrame U) left right (O ⊗ₖ F) =
      siteTensor (Uᴴ*O*U) (F ⊗ₖ (1:Mat A)) := by
  ext ⟨l,s,b,a⟩ ⟨m,t,c,d⟩
  rw [actionFrame_apply,jointFrame_tensor,siteTensor_apply]
  simp [Matrix.kronecker_apply,mul_assoc]

/-- The spin factor in the commutator rate, with identities on both
spectator registers. -/
def spinRateNorm (U : Matrix P (Chip L S T) ℂ) (O : Mat P) (B : Type*) [Fintype B] [DecidableEq B] : ℝ :=
  ‖lift L (siteTensor (Uᴴ*O*U) (1:Mat B))‖

theorem reindex_norm_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (O : Mat X) :
    ‖Matrix.reindex e e O‖ ≤ ‖O‖ := by
  rw [Matrix.l2_opNorm_def (Matrix.reindex e e O)]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg O)
  intro v
  let w : EuclideanSpace ℂ X := (WithLp.equiv 2 _).symm (fun i => v (e i))
  let z : EuclideanSpace ℂ X := (WithLp.equiv 2 _).symm (O *ᵥ w)
  have normW : ‖w‖=‖v‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Fintype.sum_equiv e _ _ (fun i => rfl))
  have entry (i : X) : ((Matrix.reindex e e O) *ᵥ v) (e i)=z i := by
    change _ = (O *ᵥ w) i
    simp only [Matrix.mulVec,dotProduct,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    exact (Fintype.sum_equiv e _ _ (fun j => by simp [w])).symm
  change ‖(WithLp.equiv 2 _).symm ((Matrix.reindex e e O) *ᵥ v)‖ ≤ _
  calc
    _ = ‖z‖ := by
      rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt ((Fintype.sum_equiv e _ _ (fun i => by change ‖z i‖^2 = ‖((Matrix.reindex e e O) *ᵥ v) (e i)‖^2; rw [entry])).symm)
    _ ≤ ‖O‖*‖v‖ := by rw [← normW]; exact Matrix.l2_opNorm_mulVec O w

private theorem tensor_one_norm_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (O : Mat X) :
    ‖O ⊗ₖ (1:Mat Y)‖ ≤ ‖O‖ := by
  rw [Matrix.l2_opNorm_def (O ⊗ₖ (1:Mat Y))]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg O)
  intro v
  let w (b : Y) : EuclideanSpace ℂ X := (WithLp.equiv 2 _).symm (fun i => v (i,b))
  let z (b : Y) : EuclideanSpace ℂ X := (WithLp.equiv 2 _).symm (O *ᵥ w b)
  have entry (i : X) (b : Y) : ((O ⊗ₖ (1:Mat Y)) *ᵥ v) (i,b)=z b i := by
    simp [z,w,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,
      Matrix.one_apply,mul_ite,ite_mul]
  let out : EuclideanSpace ℂ (X × Y) := (WithLp.equiv 2 _).symm ((O ⊗ₖ (1:Mat Y)) *ᵥ v)
  change ‖out‖ ≤ _
  have squared (x : EuclideanSpace ℂ (X × Y)) : ‖x‖^2 = ∑ b : Y, ∑ i : X, ‖x (i,b)‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : X × Y => ℂ) x,Fintype.sum_prod_type,sum_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [squared out,mul_pow,squared v,mul_sum]
  apply sum_le_sum
  intro b _
  change (∑ i : X, ‖((O ⊗ₖ (1:Mat Y)) *ᵥ v) (i,b)‖^2) ≤ _
  simp only [entry, ← PiLp.norm_sq_eq_of_L2 (fun _ : X => ℂ) (z b)]
  change ‖z b‖^2 ≤ ‖O‖^2 * ∑ i, ‖w b i‖^2
  rw [← PiLp.norm_sq_eq_of_L2 (fun _ : X => ℂ) (w b), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec O (w b)) 2

private theorem frame_norm_le (U : Matrix P (Chip L S T) ℂ) (left : Uᴴ*U=1) (O : Mat P) :
    ‖Uᴴ*O*U‖ ≤ ‖O‖ := by
  have idNorm : ‖(1:Mat (Chip L S T))‖ ≤ 1 :=
    by simpa only [Matrix.diagonal_one] using
      (Diagonal.diag_norm_le (fun _ : Chip L S T => (1:ℂ)) zero_le_one (by simp))
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [left] at hn
  have nU : ‖U‖ ≤ 1 := by nlinarith [norm_nonneg U]
  have nAdj : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact nU
  calc
    _ ≤ ‖Uᴴ*O‖*‖U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Uᴴ*O‖ := mul_le_of_le_one_right (norm_nonneg _) nU
    _ ≤ ‖Uᴴ‖*‖O‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) nAdj

private theorem reservoir_norm_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (O : Mat X) :
    ‖(1:Mat Y) ⊗ₖ O‖ ≤ ‖O‖ := by
  have eq : (1:Mat Y) ⊗ₖ O = Matrix.reindex (Equiv.prodComm X Y) (Equiv.prodComm X Y)
      (O ⊗ₖ (1:Mat Y)) := by
    ext ⟨y,x⟩ ⟨v,u⟩
    simp [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.kronecker_apply,mul_comm]
  rw [eq]
  exact (reindex_norm_le _ _).trans (tensor_one_norm_le O)

/-- Decoder transport and the spectator identities preserve the
volume-independent upper bound for the rotating spin letter. -/
theorem spinRateNorm_le (U : Matrix P (Chip L S T) ℂ) (left : Uᴴ*U=1) (O : Mat P)
    (B : Type*) [Fintype B] [DecidableEq B] : spinRateNorm U O B ≤ ‖O‖ := by
  unfold spinRateNorm lift
  refine (reservoir_norm_le (Y := L) (siteTensor (Uᴴ*O*U) (1:Mat B))).trans ?_
  change ‖Matrix.reindex (Equiv.prodAssoc L (S × T) B) (Equiv.prodAssoc L (S × T) B)
    ((Uᴴ*O*U) ⊗ₖ (1:Mat B))‖ ≤ _
  exact (reindex_norm_le _ _).trans ((tensor_one_norm_le _).trans (frame_norm_le U left O))

end Frame

section PathMap
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
local instance : NormedAlgebra ℝ (Mat X) := NormedAlgebra.restrictScalars ℝ ℂ (Mat X)
local instance : NormedAlgebra ℝ (Mat Y) := NormedAlgebra.restrictScalars ℝ ℂ (Mat Y)

/-- Matrix algebra transport preserves the full first-order path equations. -/
def mapPath (f : Mat X →ₐ[ℂ] Mat Y) (adj : ∀ O, (f O)ᴴ=f Oᴴ) (P : Path X) : Path Y where
  u s := f (P.u s)
  back s := f (P.back s)
  gen s := f (P.gen s)
  start := by rw [P.start,map_one]
  startBack := by rw [P.startBack,map_one]
  inverse s := by rw [← map_mul,P.inverse,map_one]
  adjoint s := by rw [P.adjoint,adj]
  forward s := by
    let lin := f.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
    have h := lin.hasFDerivAt.comp_hasDerivAt s (P.forward s)
    change HasDerivAt (fun t => f (P.u t)) (f (P.gen s*P.u s)) s at h
    rw [map_mul] at h
    exact h
  backward s := by
    let lin := f.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
    have h := lin.hasFDerivAt.comp_hasDerivAt s (P.backward s)
    change HasDerivAt (fun t => f (P.back t)) (f (-(P.back s*P.gen s))) s at h
    rw [map_neg,map_mul] at h
    exact h

end PathMap

section Hardware
open MemoryProofs.NativeCNOTSupport
variable {I A F C J L S T : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C] [Fintype L] [Fintype S] [Fintype T] in
private theorem eigenFrame_left (D : Hardware I A F C J)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) : (D.Vᴴ*U)ᴴ*(D.Vᴴ*U)=1 := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc D.V D.Vᴴ,mul_eq_one_comm.mp D.unit,Matrix.one_mul,left]

omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C] [DecidableEq L] [DecidableEq S] [DecidableEq T] in
private theorem eigenFrame_right (D : Hardware I A F C J)
    (U : Matrix (Space I) (Chip L S T) ℂ) (right : U*Uᴴ=1) : (D.Vᴴ*U)*(D.Vᴴ*U)ᴴ=1 := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc U Uᴴ,right,Matrix.one_mul,D.unit]

/-- Transport a physical joint operator to the decoded carrier with its purifier. -/
def nativeFrame (D : Hardware I A F C J) (m k : ℕ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) :
    Mat (Space I × Config F m (k+1)) →ₐ[ℂ]
      Mat (L × Gauge S T (Config F m (k+1) × (Space I × Config F m (k+1)))) :=
  let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
  let leftJ := jointFrame_left (B := Config F m (k+1)) _ (eigenFrame_left D U left)
  let rightJ := jointFrame_right (B := Config F m (k+1)) _ (eigenFrame_right D U right)
  actionFrame Ujoint leftJ rightJ

omit [Fintype A] [DecidableEq C] in
theorem nativeFrame_adjoint (D : Hardware I A F C J) (m k : ℕ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (O : Mat (Space I × Config F m (k+1))) :
    (nativeFrame D m k U left right O)ᴴ=nativeFrame D m k U left right Oᴴ :=
  actionFrame_adjoint _ _ _ O

/-- The actual finite Gaussian interaction-picture path, in the decoder
coordinates with the physical bath and its purification coordinate. -/
def nativePath (D : Hardware I A F C J) (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) :
    Path (L × Gauge S T (Config F m (k+1) × (Space I × Config F m (k+1)))) :=
  let P := D.finiteChip μ β τ m k
  mapPath (nativeFrame D m k U left right) (nativeFrame_adjoint D m k U left right)
    (moving (P.H+P.control) P.driveFree (D.finiteChip_total_hermitian μ β τ m k)
      (D.finiteChip_drive_hermitian μ β τ m k))

omit [Fintype A] [DecidableEq C] in
theorem nativeFrame_carrier (D : Hardware I A F C J) (m k : ℕ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (O W : Mat (Space I × Config F m (k+1))) :
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    nativeFrame D m k U left right O *ᵥ carrier Ujoint W = carrier Ujoint (O*W) :=
  actionFrame_carrier _ _ _ O W

omit [DecidableEq C] in
theorem nativePath_carrier (D : Hardware I A F C J) (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (W : Mat (Space I × Config F m (k+1))) (s : ℝ) :
    let P := D.finiteChip μ β τ m k
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    (nativePath D μ β τ m k U left right).u s *ᵥ carrier Ujoint W =
      carrier Ujoint (P.R s*W) := by
  dsimp only [nativePath,mapPath]
  exact actionFrame_carrier _ _ _ _ _

omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C] in
private theorem rotate_spin (D : Hardware I A F C J) (τ s : ℝ) (O : Mat (Space I)) :
    (evolution (D.drive τ) s)ᴴ * (DrivenContour.Chip.negI • pullAlg D.V D.unit O) * evolution (D.drive τ) s =
      pullAlg D.V D.unit (WorkSamples.spinAt (NativeDrive.control I τ) O DrivenContour.Chip.negI s) := by
  let K := NativeDrive.control I τ
  let alg := pullAlg D.V D.unit
  have ev : evolution (D.drive τ) s = alg (evolution K s) := by
    change evolution (alg K) s = _
    unfold evolution
    rw [NormedSpace.map_exp ℂ alg alg.toLinearMap.continuous_of_finiteDimensional,map_smul]
  have adj : (evolution (D.drive τ) s)ᴴ=alg (evolution K s)ᴴ := by
    rw [ev]
    change (D.Vᴴ*evolution K s*D.V)ᴴ=D.Vᴴ*(evolution K s)ᴴ*D.V
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [adj,ev,← map_smul,← map_mul,← map_mul]
  congr 1
  rw [DrivenContour.Chip.inverse_time _ (NativeDrive.control_herm τ),DrivenContour.Chip.evolution_as_heat]
  simp only [WorkSamples.spinAt,mul_neg,K]

omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C] in
/-- The spin letter in laboratory spin coordinates, including its
interaction-picture rotation and Schrödinger factor. -/
def spinLetter (D : Hardware I A F C J) (τ s : ℝ) (l : C ⊕ (A ⊕ F)) : Mat (Space I) :=
  WorkSamples.spinAt (NativeDrive.control I τ) (Sum.elim D.ops D.site l) DrivenContour.Chip.negI s

omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C] in
theorem spinLetter_norm_le (D : Hardware I A F C J) (τ s : ℝ) (l : C ⊕ (A ⊕ F)) :
    ‖spinLetter D τ s l‖ ≤ ‖Sum.elim D.ops D.site l‖ := by
  let K := NativeDrive.control I τ
  let E := evolution K s
  let O := Sum.elim D.ops D.site l
  have eq : spinLetter D τ s l=Eᴴ*(DrivenContour.Chip.negI • O)*E := by
    dsimp only [E]
    rw [DrivenContour.Chip.inverse_time _ (NativeDrive.control_herm τ),
      DrivenContour.Chip.evolution_as_heat]
    simp only [spinLetter,WorkSamples.spinAt,mul_neg,K,O]
  have u := evolution_unitary K (NativeDrive.control_herm τ) s
  have nE : ‖E‖ ≤ 1 := Diagonal.norm_unitary_le (mul_eq_one_comm.mp u)
  have nAdj : ‖Eᴴ‖ ≤ 1 := Diagonal.norm_unitary_le (by rw [Matrix.conjTranspose_conjTranspose]; exact u)
  have nO : ‖DrivenContour.Chip.negI • O‖=‖O‖ := by
    simp [norm_smul,DrivenContour.Chip.negI]
  rw [eq]
  calc
    _ ≤ ‖Eᴴ*(DrivenContour.Chip.negI • O)‖*‖E‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Eᴴ*(DrivenContour.Chip.negI • O)‖ := mul_le_of_le_one_right (norm_nonneg _) nE
    _ ≤ ‖Eᴴ‖*‖DrivenContour.Chip.negI • O‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ _ := by rw [nO]; exact mul_le_of_le_one_left (norm_nonneg O) nAdj

omit [DecidableEq C] in
private theorem rotate_bath (μ : F → Measure ℝ) (β s : ℝ) (m k : ℕ) (label : Option F) :
    (evolution (PhysicalBank.free F m (k+1)) s)ᴴ * WorkSamples.fieldAt μ β m k 0 label *
      evolution (PhysicalBank.free F m (k+1)) s =
        WorkSamples.fieldAt μ β m k (Complex.I*s) label := by
  cases label with
  | none =>
    simp only [WorkSamples.fieldAt,Matrix.mul_one]
    exact mul_eq_one_comm.mp (evolution_unitary _ (ThermalHistories.free_herm (m,k)) s)
  | some j => exact GaussianPinnedPulse.rotated_insertion μ β m k j s

omit [DecidableEq C] in
theorem nativePath_generator (D : Hardware I A F C J) (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) (s : ℝ) :
    let Ref := Space I × Config F m (k+1)
    (nativePath D μ β τ m k U left right).gen s =
      ∑ l : C ⊕ (A ⊕ F), siteTensor (Uᴴ*spinLetter D τ s l*U)
        (WorkSamples.fieldAt μ β m k (Complex.I*s) (NativeGaussianWork.realLabel l) ⊗ₖ (1:Mat Ref)) := by
  dsimp only [nativePath,mapPath,nativeFrame]
  rw [DecodedPulse.gaussian_moving_generator,map_sum]
  apply sum_congr rfl
  intro l _
  rw [actionFrame_tensor,rotate_bath]
  have letter : Sum.elim (fun j => Diagonal.realDiag (D.e j)) D.bareSite l =
      pullAlg D.V D.unit (Sum.elim D.ops D.site l) := by
    cases l with
    | inl j => exact (D.basis j).symm
    | inr i => rfl
  rw [letter,rotate_spin]
  have spin :
      (D.Vᴴ*U)ᴴ*(D.Vᴴ*spinLetter D τ s l*D.V)*(D.Vᴴ*U)=Uᴴ*spinLetter D τ s l*U := by
    have inv := mul_eq_one_comm.mp D.unit
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.V D.Vᴴ, inv, Matrix.one_mul,
      ← Matrix.mul_assoc D.V D.Vᴴ, inv, Matrix.one_mul]
  exact congrArg (fun X => siteTensor X _) spin

omit [Fintype A] [DecidableEq C] in
theorem nativeFrame_gram (D : Hardware I A F C J) (m k : ℕ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (O : Mat (Space I × Config F m (k+1))) (unit : gramUnit O) :
    gramUnit (nativeFrame D m k U left right O) := by
  unfold gramUnit at unit ⊢
  rw [nativeFrame_adjoint,← map_mul,unit,map_one]

omit [Fintype A] [DecidableEq C] in
theorem nativeFrame_free_pulse (D : Hardware I A F C J) (μ : F → Measure ℝ) (β τ s : ℝ) (m k : ℕ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) :
    let Ref := Space I × Config F m (k+1)
    let Hb := PhysicalBank.free F m (k+1)
    nativeFrame D m k U left right ((D.finiteChip μ β τ m k).D s) =
      siteTensor (Uᴴ*evolution (NativeDrive.control I τ) s*U)
        (evolution (TensorDynamics.system Ref Hb) s) := by
  dsimp only [nativeFrame]
  unfold Hardware.finiteChip NativeGaussianWork.chip
  rw [TensorDynamics.pulse_free,actionFrame_tensor]
  let alg := pullAlg D.V D.unit
  have spin : evolution (D.drive τ) s = alg (evolution (NativeDrive.control I τ) s) := by
    change evolution (alg (NativeDrive.control I τ)) s = _
    unfold evolution
    rw [NormedSpace.map_exp ℂ alg alg.toLinearMap.continuous_of_finiteDimensional,map_smul]
  let bath := TensorDynamics.system (S := Config F m (k+1)) (Space I × Config F m (k+1))
  have bathMove : evolution (bath (PhysicalBank.free F m (k+1))) s =
      bath (evolution (PhysicalBank.free F m (k+1)) s) := by
    unfold evolution
    rw [NormedSpace.map_exp ℂ bath bath.toLinearMap.continuous_of_finiteDimensional,map_smul]
  rw [spin,bathMove]
  let E := evolution (NativeDrive.control I τ) s
  have eq : (D.Vᴴ*U)ᴴ*(D.Vᴴ*E*D.V)*(D.Vᴴ*U)=Uᴴ*E*U := by
    have inv := mul_eq_one_comm.mp D.unit
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.V D.Vᴴ, inv, Matrix.one_mul,
      ← Matrix.mul_assoc D.V D.Vᴴ, inv, Matrix.one_mul]
  exact congrArg (fun X => siteTensor X (bath (evolution (PhysicalBank.free F m (k+1)) s))) eq

omit [Fintype A] [DecidableEq C] in
theorem nativeFrame_tensor (D : Hardware I A F C J) (m k : ℕ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (O : Mat (Space I)) (B : Mat (Config F m (k+1))) :
    let U₀ := D.Vᴴ*U
    nativeFrame D m k U left right (O ⊗ₖ B) =
      siteTensor (U₀ᴴ*O*U₀) (B ⊗ₖ (1:Mat (Space I × Config F m (k+1)))) :=
  actionFrame_tensor _ _ _ O B

omit [DecidableEq C] in
theorem nativeFrame_physical_pulse (D : Hardware I A F C J) (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) :
    let P := D.finiteChip μ β τ m k
    nativeFrame D m k U left right (P.U τ) =
      nativeFrame D m k U left right (P.D τ)*(nativePath D μ β τ m k U left right).u τ := by
  dsimp only [nativePath,mapPath]
  let P := D.finiteChip μ β τ m k
  change nativeFrame D m k U left right (P.U τ) =
    nativeFrame D m k U left right (P.D τ)*nativeFrame D m k U left right (P.R τ)
  rw [← map_mul]
  exact congrArg (nativeFrame D m k U left right) ((P.physical_X (D.finiteChip_drive_hermitian μ β τ m k) τ).symm)

end Hardware

section Soundness
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy MemoryProofs.NativeCNOTSupport
open MemoryProofs.CNOT (Bit)
variable {I A F C J L X Z : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype X] [Fintype Z]

/-- The actual interacting moving pulse after the first static wait
satisfies the integrated swap bound. The rate uses the zero-pin collar
for checks and disorder and the one-pin estimate for each field label. -/
theorem native_moving_displacement (D : Hardware I A F C J) (μ : F → Measure ℝ)
    [∀ j, IsFiniteMeasure (μ j)] (u : Params) (m k : ℕ)
    (spec : PulseBath.Spectrum μ u.β u.v₂) (bath : ReverseWords.Bath μ u.β u.vβ)
    (hv : 0 ≤ u.v) (mass : ∀ j, (μ j).real Set.univ ≤ u.v)
    (aCode : Space I) (code : (∑ c, D.e c aCode)=0)
    (size : u.M=2*Fintype.card I) (siteCount : Fintype.card A=u.M)
    (fieldCount : Fintype.card F=3*u.M) (degree : u.q=D.q) (spread : u.d₀=2*D.width)
    (singleSite : ∀ l, (D.sitePatch l).card ≤ 1) (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g)
    (disorder : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g)
    (gamma : u.γ*u.q ≤ u.b/2) (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (hz : 1 ≤ u.z) (lb : 0 ≤ u.Lb) (hτ : 0 < u.τ)
    (η : Mat (Space I)) (pos : η.PosSemidef) (one : η.trace.re=1)
    (clean : η*(∑ c, Diagonal.realDiag (D.e c))=0)
    (T₀ : Mat (Space I × Config F m (k+1)))
    (prepared : PurifiedCollar.density T₀ = CleanPetz.prepared (J := F) η u.β m (k+1))
    (H : Bits (Bool × I) →+ Bits X) (Kz : Bits (Bool × I) →+ Bits Z)
    [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
    {κ R : ℝ} (κ₀ : 0 < κ) (hx : Sound H κ) (hzSound : Sound Kz κ)
    (margin : u.b*u.M/κ+2*(D.width:ℝ)<R)
    (U : Matrix (Space I) (Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli) (rangeColumn H) (rangeColumn Kz) R)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy H Kz l.2)
    (t₁ : ℝ) (anchor : F) (base : L) :
    let P := D.finiteChip μ u.β u.τ m k
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    let χ := carrier Ujoint (evolution P.H t₁*T₀)
    let path := nativePath D μ u.β u.τ m k U left right
    let pins := fun l : C ⊕ (A ⊕ F) => (NativeGaussianWork.realLabel l).elim 0 (fun _ => 1)
    ‖(lift L (path.u u.τ)*CarrierSwap.swap-CarrierSwap.swap*lift L (path.u u.τ))*prep L χ‖ ≤
      (∑ l, 2*‖Sum.elim D.ops D.site l‖*NativeCollarTransport.pinBound u (pins l))*u.τ := by
  classical
  dsimp only
  let P := D.finiteChip μ u.β u.τ m k
  let B := Config F m (k+1)
  let Ref := Space I × B
  let Ujoint := jointFrame (B := B) (D.Vᴴ*U)
  let χ := carrier Ujoint (evolution P.H t₁*T₀)
  let path := nativePath D μ u.β u.τ m k U left right
  let good := fun v => penaltyEnergy H Kz v < u.b*u.M
  let Ls := fun s l => Uᴴ*spinLetter D u.τ s l*U
  let Lb := fun (s : ℝ) (l : C ⊕ (A ⊕ F)) =>
    WorkSamples.fieldAt μ u.β m k (Complex.I*s) (NativeGaussianWork.realLabel l) ⊗ₖ (1:Mat Ref)
  let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag
    (fun i : Gauge H.range Kz.range (B × Ref) => if u.b*u.M≤penaltyEnergy H Kz i.1 then 1 else 0)
  have collar : 1-((1:Mat L) ⊗ₖ safeGauge (B := B × Ref) good)=Q := by
    rw [safe_input_diagonal]
    ext ⟨i,s,b⟩ ⟨j,t,c⟩
    by_cases same : i=j <;> by_cases gauge : (s,b)=(t,c) <;>
      by_cases en : u.b*u.M≤penaltyEnergy H Kz t <;>
      simp [Q,good,Matrix.one_apply,Matrix.diagonal_apply,Diagonal.realDiag,
        Matrix.kronecker_apply,same,gauge,en,not_lt.mpr,lt_of_not_ge]
  have supported (l : C ⊕ (A ⊕ F)) :
      chart I (Sum.elim D.ops D.site l) ∈ PacketSupport.algebra Bit (Sum.elim D.checkPatch D.sitePatch l) ∧
      (Sum.elim D.checkPatch D.sitePatch l).card ≤ D.width := by
    cases l with
    | inl j => exact ⟨D.checkSupport j,D.checkWidth j⟩
    | inr j => exact ⟨D.siteSupport j,D.siteWidth j⟩
  have short (s : ℝ) (l : C ⊕ (A ⊕ F)) :
      ∃ (w : (Bool × I → Bool × Bool) → Word (Bool × I))
        (coef : (Bool × I → Bool × Bool) → ℂ),
        (∀ a, u.b*u.M/κ+wx (w a)<R) ∧ (∀ a, u.b*u.M/κ+wz (w a)<R) ∧
        Ls s l=∑ a, coef a • wordMatrix (CSSFrame.decoded U DecodedCNOT.pauli) (w a) := by
    let p := Sum.elim D.checkPatch D.sitePatch l
    have localSpin : chart I (spinLetter D u.τ s l) ∈ PacketSupport.algebra Bit (NativeCNOTSupport.spread p) :=
      real_letter_support p _ u.τ s (supported l).1
    obtain ⟨w,coef,cost,eq⟩ := LocalPauliExpansion.native_short_expansion _ _ localSpin
    have bound : ((NativeCNOTSupport.spread p).card:ℝ) ≤ 2*(D.width:ℝ) := by
      exact_mod_cast (spread_card p).trans (Nat.mul_le_mul_left 2 (supported l).2)
    refine ⟨w,coef,?_,?_,?_⟩
    · intro a
      exact (add_le_add_left ((by exact_mod_cast (cost a).1 : (wx (w a):ℝ) ≤
        (NativeCNOTSupport.spread p).card).trans bound) _).trans_lt margin
    · intro a
      exact (add_le_add_left ((by exact_mod_cast (cost a).2 : (wz (w a):ℝ) ≤
        (NativeCNOTSupport.spread p).card).trans bound) _).trans_lt margin
    · dsimp only [Ls]
      rw [eq]
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        CSSFrame.change_frame U DecodedCNOT.pauli left right]
  apply DecodedPulse.moving_displacement (N := Bool × I → Bool × Bool) (CSSFrame.decoded U DecodedCNOT.pauli) (rangeColumn H)
    (rangeColumn Kz) dec base good (fun _ hs => low_energy_safe H Kz κ₀ hx hzSound hs)
    Ls Lb path χ hτ.le
  · intro s _
    exact nativePath_generator D μ u.β u.τ m k U left right s
  · intro s _
    choose w c sx sz eq using short s
    exact ⟨w,c,sx,sz,eq⟩
  · intro s hs
    dsimp only
    rw [collar,nativePath_carrier]
    apply sum_le_sum
    intro l _
    have pinned := GaussianPinnedPulse.native_moving_label_mass D μ u m k spec bath hv mass
      aCode code size siteCount fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ
      hz lb hτ η pos one clean T₀ prepared U right (penaltyEnergy H Kz) energy t₁ s
      hs.1 hs.2.le anchor (NativeGaussianWork.realLabel l)
    have stronger : ‖lift L (siteTensor (Ls s l) (1:Mat (B × Ref)))‖ ≤ ‖Sum.elim D.ops D.site l‖ :=
      (spinRateNorm_le U left (spinLetter D u.τ s l) (B × Ref)).trans (spinLetter_norm_le D u.τ s l)
    exact mul_le_mul (mul_le_mul_of_nonneg_left stronger (by norm_num)) pinned
      (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))

end Soundness
end
end MemoryProofs.DecodedMovingPath

import MemoryProofs.BoundedCarrier

namespace MemoryProofs.BoundedStore
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalCNOT MemoryProofs.PhysicalMoments MemoryProofs.NativeCNOTWork
open MemoryProofs.CarrierSwap MemoryProofs.GaussianEndpoint MemoryProofs.GaussianPinnedPulse
open MemoryProofs.SwapTransport MemoryProofs.DecodedHold MemoryProofs.SafeSwap
open MemoryProofs.DecodedMovingPath MemoryProofs.BoundedCarrier MemoryProofs.BoundedCNOTWork
open MemoryProofs.BoundedStrip MemoryProofs.NativeCNOTSupport
open MemoryProofs.DecodedMovingPath (actionFrame actionFrame_adjoint actionFrame_carrier)
open scoped BigOperators Kronecker Matrix.L2OpNorm ComplexOrder ComplexConjugate
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
variable {Y : Type*} [Fintype Y] [DecidableEq Y] {Λ mB : ℝ}
section Hardware
open MemoryProofs.NativeCNOTSupport
variable {I A F C J L S T : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [Fintype C] [DecidableEq C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

omit [Fintype A] [Fintype F] [DecidableEq C] [Fintype L] [Fintype S] [Fintype T] in
private theorem eigenFrame_left (D : Hardware I A F C J)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) : (D.Vᴴ*U)ᴴ*(D.Vᴴ*U)=1 := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc D.V D.Vᴴ,mul_eq_one_comm.mp D.unit,Matrix.one_mul,left]

omit [Fintype A] [Fintype F] [DecidableEq C] [DecidableEq L] [DecidableEq S] [DecidableEq T] in
private theorem eigenFrame_right (D : Hardware I A F C J)
    (U : Matrix (Space I) (Chip L S T) ℂ) (right : U*Uᴴ=1) : (D.Vᴴ*U)*(D.Vᴴ*U)ᴴ=1 := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc U Uᴴ,right,Matrix.one_mul,D.unit]

/-- Transport a physical joint operator to the decoded carrier with its purifier. -/
def bathFrame (D : Hardware I A F C J) (_bth : Bath F Y Λ mB)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) :
    Mat (Space I × Y) →ₐ[ℂ]
      Mat (L × Gauge S T (Y × (Space I × Y))) :=
  let Ujoint := jointFrame (B := Y) (D.Vᴴ*U)
  let leftJ := jointFrame_left (B := Y) _ (eigenFrame_left D U left)
  let rightJ := jointFrame_right (B := Y) _ (eigenFrame_right D U right)
  actionFrame Ujoint leftJ rightJ

omit [Fintype A] [Fintype F] [DecidableEq C] in
theorem bathFrame_adjoint (D : Hardware I A F C J) (bth : Bath F Y Λ mB)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (O : Mat (Space I × Y)) :
    (bathFrame D bth U left right O)ᴴ=bathFrame D bth U left right Oᴴ :=
  actionFrame_adjoint _ _ _ O

/-- The actual finite bounded-bath interaction-picture path, in the decoder
coordinates with the physical bath and its purification coordinate. -/
def bathPath (D : Hardware I A F C J) (bth : Bath F Y Λ mB) (τ : ℝ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) :
    Path (L × Gauge S T (Y × (Space I × Y))) :=
  let P := device D bth τ
  mapPath (bathFrame D bth U left right) (bathFrame_adjoint D bth U left right)
    (moving (P.H+P.control) P.driveFree (total_adj D bth τ)
      (drive_adj D bth τ))

omit [Fintype A] [Fintype F] [DecidableEq C] in
theorem bathFrame_carrier (D : Hardware I A F C J) (bth : Bath F Y Λ mB)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (O W : Mat (Space I × Y)) :
    let Ujoint := jointFrame (B := Y) (D.Vᴴ*U)
    bathFrame D bth U left right O *ᵥ carrier Ujoint W = carrier Ujoint (O*W) :=
  actionFrame_carrier _ _ _ O W

omit [DecidableEq C] in
theorem bathPath_carrier (D : Hardware I A F C J) (bth : Bath F Y Λ mB) (τ : ℝ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (W : Mat (Space I × Y)) (s : ℝ) :
    let P := device D bth τ
    let Ujoint := jointFrame (B := Y) (D.Vᴴ*U)
    (bathPath D bth τ U left right).u s *ᵥ carrier Ujoint W =
      carrier Ujoint (P.R s*W) := by
  dsimp only [bathPath,mapPath]
  exact actionFrame_carrier _ _ _ _ _

omit [Fintype A] [Fintype F] [DecidableEq C] in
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

def rotated (bth : Bath F Y Λ mB) (s : ℝ) (l : C ⊕ (A ⊕ F)) :=
  let V := evolution (Diagonal.realDiag bth.energy) s
  Vᴴ * Sum.elim (fun _ : C => 1) (shortBath bth) l * V

omit [DecidableEq C] in
theorem bathPath_generator (D : Hardware I A F C J) (bth : Bath F Y Λ mB) (τ : ℝ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) (s : ℝ) :
    let Ref := Space I × Y
    (bathPath D bth τ U left right).gen s =
      ∑ l : C ⊕ (A ⊕ F), siteTensor (Uᴴ*spinLetter D τ s l*U)
        (rotated bth s l ⊗ₖ (1:Mat Ref)) := by
  dsimp only [bathPath,mapPath,bathFrame]
  unfold device
  rw [DecodedPulse.tensor_moving_generator,map_sum]
  apply sum_congr rfl
  intro l _
  rw [actionFrame_tensor]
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

omit [Fintype A] [Fintype F] [DecidableEq C] in
theorem bathFrame_gram (D : Hardware I A F C J) (bth : Bath F Y Λ mB)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (O : Mat (Space I × Y)) (unit : gramUnit O) :
    gramUnit (bathFrame D bth U left right O) := by
  unfold gramUnit at unit ⊢
  rw [bathFrame_adjoint,← map_mul,unit,map_one]

omit [Fintype A] [Fintype F] [DecidableEq C] in
theorem bathFrame_free_pulse (D : Hardware I A F C J) (bth : Bath F Y Λ mB) (τ s : ℝ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) :
    let Ref := Space I × Y
    let Hb := Diagonal.realDiag bth.energy
    bathFrame D bth U left right ((device D bth τ).D s) =
      siteTensor (Uᴴ*evolution (NativeDrive.control I τ) s*U)
        (evolution (TensorDynamics.system Ref Hb) s) := by
  dsimp only [bathFrame]
  unfold device
  rw [TensorDynamics.pulse_free,actionFrame_tensor]
  let alg := pullAlg D.V D.unit
  have spin : evolution (D.drive τ) s = alg (evolution (NativeDrive.control I τ) s) := by
    change evolution (alg (NativeDrive.control I τ)) s = _
    unfold evolution
    rw [NormedSpace.map_exp ℂ alg alg.toLinearMap.continuous_of_finiteDimensional,map_smul]
  let bath := TensorDynamics.system (S := Y) (Space I × Y)
  have bathMove : evolution (bath (Diagonal.realDiag bth.energy)) s =
      bath (evolution (Diagonal.realDiag bth.energy) s) := by
    unfold evolution
    rw [NormedSpace.map_exp ℂ bath bath.toLinearMap.continuous_of_finiteDimensional,map_smul]
  rw [spin,bathMove]
  let E := evolution (NativeDrive.control I τ) s
  have eq : (D.Vᴴ*U)ᴴ*(D.Vᴴ*E*D.V)*(D.Vᴴ*U)=Uᴴ*E*U := by
    have inv := mul_eq_one_comm.mp D.unit
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.V D.Vᴴ, inv, Matrix.one_mul,
      ← Matrix.mul_assoc D.V D.Vᴴ, inv, Matrix.one_mul]
  exact congrArg (fun X => siteTensor X (bath (evolution (Diagonal.realDiag bth.energy) s))) eq

omit [Fintype A] [Fintype F] [DecidableEq C] in
theorem bathFrame_tensor (D : Hardware I A F C J) (bth : Bath F Y Λ mB)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (O : Mat (Space I)) (B : Mat Y) :
    let U₀ := D.Vᴴ*U
    bathFrame D bth U left right (O ⊗ₖ B) =
      siteTensor (U₀ᴴ*O*U₀) (B ⊗ₖ (1:Mat (Space I × Y))) :=
  actionFrame_tensor _ _ _ O B

omit [DecidableEq C] in
theorem bathFrame_physical_pulse (D : Hardware I A F C J) (bth : Bath F Y Λ mB) (τ : ℝ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) :
    let P := device D bth τ
    bathFrame D bth U left right (P.U τ) =
      bathFrame D bth U left right (P.D τ)*(bathPath D bth τ U left right).u τ := by
  dsimp only [bathPath,mapPath]
  let P := device D bth τ
  change bathFrame D bth U left right (P.U τ) =
    bathFrame D bth U left right (P.D τ)*bathFrame D bth U left right (P.R τ)
  rw [← map_mul]
  exact congrArg (bathFrame D bth U left right) ((P.physical_X (drive_adj D bth τ) τ).symm)


omit [Fintype A] [Fintype F] in
theorem bareHerm (bth : Bath F Y Λ mB) (l : A ⊕ F) :
    (shortBath bth l)ᴴ = shortBath bth l := by
  cases l with
  | inl => exact Matrix.conjTranspose_one
  | inr j => exact bth.herm j

omit [Fintype A] [Fintype F] [Fintype C] [DecidableEq C] in
theorem rotated_bound (bth : Bath F Y Λ mB) (s : ℝ) (l : C ⊕ (A ⊕ F)) :
    (rotated bth s l)ᴴ = rotated bth s l ∧
    ‖rotated bth s l‖ ≤ Sum.elim (fun _ : C => 1) (BoundedClean.amplitudes mB) l := by
  let F₀ := Sum.elim (fun _ : C => (1:Mat Y)) (shortBath bth) l
  have adj : F₀ᴴ=F₀ := by
    cases l with
    | inl => exact Matrix.conjTranspose_one
    | inr j => exact bareHerm bth j
  have e := evolution_unitary _ (BoundedBathWork.diag_adj bth.energy) s
  dsimp only [rotated]
  constructor
  · simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc]
    exact congrArg (fun Z => _ * Z * _) adj
  · rw [Sylvester.right_norm e,Sylvester.left_norm (by simpa using e)]
    cases l with
    | inl => exact Diagonal.norm_unitary_le (G := (1:Mat Y)) (by simp)
    | inr j => exact BoundedClean.field_sizes bth j

omit [Fintype A] [Fintype F] [DecidableEq C] in
theorem carrier_pin (D : Hardware I A F C J) (u : Params)
    (U : Matrix (Space I) (L × S) ℂ) (right : U*Uᴴ=1) (eDec : S → ℝ)
    (energy : ∀ i j, (D.Vᴴ*U) i j ≠ 0 → (∑ c, D.e c i)=eDec j.2)
    (W : Mat (Space I × Y)) (sm : small D (Λ := Λ) (m := mB) u W)
    (V : Mat Y) (vh : Vᴴ=V) {p : ℝ} (bound : ‖V‖ ≤ p) :
    let Ujoint := jointFrame (B := Y) (D.Vᴴ*U)
    let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag
      (fun i : S × (Y × (Space I × Y)) => if u.b*u.M≤eDec i.1 then 1 else 0)
    Real.sqrt (CarrierSwap.mass (Q *ᵥ (bathAction (Space I × Y) V *ᵥ carrier Ujoint W))) ≤
      p * decay D u Λ mB := by
  let U₀ := D.Vᴴ*U
  let Ujoint := jointFrame (B := Y) U₀
  have right₀ : U₀*U₀ᴴ=1 := by
    simp only [U₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, right, Matrix.one_mul, D.unit]
  have rightJ : Ujoint*Ujointᴴ=1 := jointFrame_right U₀ right₀
  let Q := collar (T := Y) D u
  have eq : Q = Diagonal.realDiag (fun i : Space I × Y =>
      if u.b*u.M ≤ ∑ c, D.e c i.1 then 1 else 0) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i=j <;> by_cases g : a=b <;>
      simp [Q,collar,projector,Diagonal.realDiag,Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply,Matrix.one_apply,h,g]
  have proj := jointFrame_collar (B := Y) U₀ (fun i => ∑ c, D.e c i) eDec (u.b*u.M) energy
  rw [← eq] at proj
  dsimp only
  rw [reservoir_carrier,collar_carrier Ujoint Q _ (fun i => if u.b*u.M≤eDec i then 1 else 0)
    (collar_projection D u).1 proj,carrier_mass Ujoint rightJ,← Matrix.mul_assoc]
  have prod : Q * TensorDynamics.reservoir (Space I) V = projector D u ⊗ₖ V :=
    TensorDynamics.separated _ _
  rw [prod]
  exact (sm _ vh).trans (mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le)

end Hardware

end
end MemoryProofs.BoundedStore

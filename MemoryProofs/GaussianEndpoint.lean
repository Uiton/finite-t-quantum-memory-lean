import MemoryProofs.DecodedCNOT
import MemoryProofs.NativeCollarTransport

namespace MemoryProofs.GaussianEndpoint
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalCNOT MemoryProofs.PhysicalMoments MemoryProofs.NativeCNOTWork
open MemoryProofs.PhysicalBank MemoryProofs.CarrierSwap MemoryProofs.DecodedHold
open scoped BigOperators Kronecker Matrix.L2OpNorm ComplexOrder
noncomputable section
set_option maxHeartbeats 4400000

section Coordinates
variable {A L S B : Type*} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
  [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

/-- Decoder coordinates with the purifier kept next to the bath. -/
def carrier (U : Matrix A (L × (S × B)) ℂ) (W : Mat A) :
    L × (S × (B × A)) → ℂ := fun i => (Uᴴ*W) (i.1,i.2.1,i.2.2.1) i.2.2.2

omit [DecidableEq B] [DecidableEq L] [DecidableEq S] in
theorem carrier_mass (U : Matrix A (L × (S × B)) ℂ) (right : U*Uᴴ=1) (W : Mat A) :
    mass (carrier U W) = hs W := by
  rw [← decoded_carrier_mass U right W]
  simp only [mass,carrier,decodedCarrier,Fintype.sum_prod_type]

/-- The collar is transported before the reference is traced out. -/
theorem collar_carrier (U : Matrix A (L × (S × B)) ℂ) (Q W : Mat A) (q : S → ℝ)
    (herm : Qᴴ=Q) (intertwines : Q*U=U*Diagonal.realDiag (fun i : L × (S × B) => q i.2.1)) :
    ((1:Mat L) ⊗ₖ Diagonal.realDiag (fun i : S × (B × A) => q i.1)) *ᵥ carrier U W =
      carrier U (Q*W) := by
  let F := Diagonal.realDiag (fun i : L × (S × B) => q i.2.1)
  have adj (h : Qᴴ=Q) : Uᴴ*Q=F*Uᴴ := by
    have hF : Fᴴ=F := by simp [F,Diagonal.realDiag,Matrix.diagonal_conjTranspose]
    change Q*U=U*F at intertwines
    simpa only [Matrix.conjTranspose_mul,h,hF] using congrArg Matrix.conjTranspose intertwines
  have diag : (1:Mat L) ⊗ₖ Diagonal.realDiag (fun i : S × (B × A) => q i.1) =
      Diagonal.realDiag (fun i : L × (S × (B × A)) => q i.2.1) := by
    rw [← Matrix.diagonal_one,Diagonal.realDiag,Matrix.diagonal_kronecker_diagonal]
    simp [Diagonal.realDiag]
  rw [diag]
  funext ⟨l,s,b,a⟩
  rw [Diagonal.realDiag,Matrix.mulVec_diagonal]
  change (q s:ℂ)*(Uᴴ*W) (l,s,b) a = (Uᴴ*(Q*W)) (l,s,b) a
  rw [← Matrix.mul_assoc,adj herm,Matrix.mul_assoc]
  exact (Matrix.diagonal_mul (fun i : L × (S × B) => (q i.2.1:ℂ)) (Uᴴ*W) (l,s,b) a).symm

/-- Spectator bath columns enter the frame by tensoring the identity
and associating the logical index to the left. -/
def jointFrame {P : Type*} (U : Matrix P (L × S) ℂ) :
    Matrix (P × B) (L × (S × B)) ℂ :=
  fun i j => U i.1 (j.1,j.2.1)*(1:Mat B) i.2 j.2.2

omit [DecidableEq L] [DecidableEq S] in
theorem jointFrame_right {P : Type*} [DecidableEq P] (U : Matrix P (L × S) ℂ)
    (right : U*Uᴴ=1) : jointFrame (B := B) U*(jointFrame (B := B) U)ᴴ=1 := by
  ext ⟨i,b⟩ ⟨j,c⟩
  have eq : ((jointFrame (B := B) U)* (jointFrame (B := B) U)ᴴ) (i,b) (j,c) =
      ((U*Uᴴ) ⊗ₖ ((1:Mat B)*(1:Mat B))) (i,b) (j,c) := by
    have adj : (U ⊗ₖ (1:Mat B))ᴴ=Uᴴ ⊗ₖ (1:Mat B) := by
      ext ⟨⟨l,s⟩,b⟩ ⟨p,c⟩
      simp only [Matrix.conjTranspose_apply,Matrix.kronecker_apply,Complex.star_def,map_mul]
      simp [Matrix.one_apply,eq_comm]
    rw [Matrix.mul_kronecker_mul,← adj]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,jointFrame]
    exact (Fintype.sum_equiv (Equiv.prodAssoc L S B).symm _ _ (fun a => rfl))
  rw [eq,right,Matrix.mul_one,Matrix.one_kronecker_one]

theorem jointFrame_collar {P : Type*} [Fintype P] [DecidableEq P]
    (U : Matrix P (L × S) ℂ) (e : P → ℝ) (f : S → ℝ) (cut : ℝ)
    (energy : ∀ i j, U i j ≠ 0 → e i=f j.2) :
    Diagonal.realDiag (fun i : P × B => if cut≤e i.1 then 1 else 0) * jointFrame (B := B) U =
      jointFrame U * Diagonal.realDiag (fun i : L × (S × B) => if cut≤f i.2.1 then 1 else 0) := by
  ext ⟨i,b⟩ ⟨l,s,c⟩
  simp only [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,jointFrame]
  by_cases nz : U i (l,s)=0
  · simp [nz]
  · rw [energy i (l,s) nz,mul_comm]

end Coordinates

section Hardware
variable {I A F C J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J]

open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy MemoryProofs.DecodedCNOT
open MemoryProofs.NativeCNOTSupport

omit [Fintype A] [DecidableEq C] in
/-- The native drive endpoint in the check eigenbasis retains the free
bath propagator, with the exact physical CNOT and its phase. -/
theorem finite_drive_endpoint (D : Hardware I A F C J)
    (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ) (hτ : 0 < τ) :
    (D.finiteChip μ β τ m k).D τ =
      (D.Vᴴ*G*D.V) ⊗ₖ evolution (PhysicalBank.free F m (k+1)) τ := by
  let alg := pullAlg D.V D.unit
  have mapE : evolution (alg (NativeDrive.control I τ)) τ = alg (evolution (NativeDrive.control I τ) τ) := by
    unfold evolution
    rw [NormedSpace.map_exp ℂ alg alg.toLinearMap.continuous_of_finiteDimensional,map_smul]
  unfold Hardware.finiteChip NativeGaussianWork.chip
  rw [TensorDynamics.pulse_free,Hardware.drive,mapE,NativeDrive.native_endpoint τ hτ]
  rfl

variable {L S T : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T]

omit [Fintype A] [DecidableEq C] in
/-- The actual total free drive is intertwined by the same decoder frame
as the Gaussian carrier. The bath evolution is kept in both frames. -/
theorem finite_drive_in_frame (D : Hardware I A F C J)
    (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ) (hτ : 0 < τ)
    (U : Matrix (Space I) (SafeSwap.Chip L S T) ℂ) (right : U*Uᴴ=1) :
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    (D.finiteChip μ β τ m k).D τ*Ujoint =
      Ujoint*siteTensor (spinGate U) (evolution (PhysicalBank.free F m (k+1)) τ) := by
  dsimp only
  rw [finite_drive_endpoint D μ β τ m k hτ]
  let V := evolution (PhysicalBank.free F m (k+1)) τ
  let a := (Equiv.prodAssoc L (S × T) (Config F m (k+1))).symm
  change ((D.Vᴴ*G*D.V) ⊗ₖ V) * ((D.Vᴴ*U) ⊗ₖ (1:Mat (Config F m (k+1)))).submatrix id a =
    ((D.Vᴴ*U) ⊗ₖ (1:Mat (Config F m (k+1)))).submatrix id a *
      ((spinGate U) ⊗ₖ V).submatrix a a
  rw [Matrix.submatrix_mul_equiv _ _ _ a _]
  have assoc :
      ((D.Vᴴ*G*D.V) ⊗ₖ V)*((D.Vᴴ*U) ⊗ₖ (1:Mat (Config F m (k+1)))).submatrix id a =
      (((D.Vᴴ*G*D.V) ⊗ₖ V)*((D.Vᴴ*U) ⊗ₖ (1:Mat (Config F m (k+1))))).submatrix id a := by
    simpa only [Equiv.coe_refl,Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul_equiv ((D.Vᴴ*G*D.V) ⊗ₖ V)
        ((D.Vᴴ*U) ⊗ₖ (1:Mat (Config F m (k+1)))) id (Equiv.refl _) a)
  rw [assoc,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have eq : (D.Vᴴ*G*D.V)*(D.Vᴴ*U)=(D.Vᴴ*U)*spinGate U := by
    have inv := mul_eq_one_comm.mp D.unit
    dsimp only [spinGate]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.V D.Vᴴ U,inv,Matrix.one_mul,
      ← Matrix.mul_assoc U Uᴴ (G*U),right,Matrix.one_mul]
  rw [eq]

end Hardware

section NativeDisplacement
variable {I A F C J L X Z : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype X] [Fintype Z]
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy MemoryProofs.DecodedCNOT

set_option synthInstance.maxSize 512 in
/-- The endpoint displacement on the unmodified moving-pulse Gaussian
carrier is controlled by exactly the same finite-cutoff collar moment. -/
theorem native_gaussian_endpoint (D : Hardware I A F C J) (μ : F → Measure ℝ)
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
    (T : Mat (Space I × Config F m (k+1)))
    (prepared : PurifiedCollar.density T = CleanPetz.prepared (J := F) η u.β m (k+1))
    (H : Bits (Bool × I) →+ Bits X) (Kz : Bits (Bool × I) →+ Bits Z)
    [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
    {κ R : ℝ} (κ₀ : 0 < κ) (hx : Sound H κ) (hzSound : Sound Kz κ)
    (margin : 2*(u.b*u.M/κ)<R)
    (U : Matrix (Space I) (SafeSwap.Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : SafeSwap.Corrects (CSSFrame.decoded U pauli) (rangeColumn H) (rangeColumn Kz) R)
    (Glogic : Mat L) (g : gramUnit Glogic) (encoded : spinGate U*CSSFrame.selectCol 0=CSSFrame.selectCol 0*Glogic)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy H Kz l.2)
    (t₁ : ℝ) (anchor : F) :
    let P := D.finiteChip μ u.β u.τ m k
    let W := P.R u.τ*(evolution P.H t₁*T)
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    let χ := carrier Ujoint W
    let Vbath := PhysicalBank.free F m (k+1)
    let E := siteTensor (Uᴴ*evolution (NativeDrive.control I u.τ) u.τ*U)
      (evolution (TensorDynamics.system (Space I × Config F m (k+1)) Vbath) u.τ)
    ‖(lift L E*CarrierSwap.swap-twist Glogic*lift L E)*prep L χ‖ ≤
      2*NativeCollarTransport.pinBound u 0 := by
  dsimp only
  let P := D.finiteChip μ u.β u.τ m k
  let W := P.R u.τ*(evolution P.H t₁*T)
  let U₀ := D.Vᴴ*U
  let Ujoint := jointFrame (B := Config F m (k+1)) U₀
  let Vbath := PhysicalBank.free F m (k+1)
  let V := TensorDynamics.system (Space I × Config F m (k+1)) Vbath
  let χ := carrier Ujoint W
  have vHerm : Vᴴ=V := by
    have h : Vbathᴴ=Vbath := ThermalHistories.free_herm (m,k)
    change (Vbath ⊗ₖ (1:Mat (Space I × Config F m (k+1))))ᴴ=_
    rw [CarrierSwap.adj_tensor,h,Matrix.conjTranspose_one]
    rfl
  have right₀ : U₀*U₀ᴴ=1 := by
    simp only [U₀,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,right,Matrix.one_mul,D.unit]
  have rightJ : Ujoint*Ujointᴴ=1 := jointFrame_right U₀ right₀
  have projected := collar_carrier Ujoint (D.energyCollar u m k) W
    (fun s => if u.b*u.M≤penaltyEnergy H Kz s then 1 else 0)
    (D.energyCollar_projector u m k).1 (jointFrame_collar U₀ (fun i => ∑ c, D.e c i) _ _ energy)
  have tail := NativeCollarTransport.native_carrier_mass_orbit D μ u m k spec bath hv mass
    aCode code size siteCount fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ
    hz lb hτ η pos one clean T prepared false u.τ hτ.le le_rfl t₁ 0 anchor 0 0
  have e0 : evolution P.H 0=1 := by simp [evolution]
  dsimp only at tail
  rw [if_neg (by decide : ¬false=true),e0,Matrix.one_mul,NativeOrbitCollar.pinned_zero] at tail
  have h := sound_endpoint_transport H Kz κ₀ hx hzSound margin U left right dec Glogic g
    encoded V vHerm u.τ hτ χ
  dsimp only at h
  apply h.trans
  rw [projected,carrier_mass Ujoint rightJ]
  rw [PurifiedCollar.mass_vector] at tail
  exact mul_le_mul_of_nonneg_left tail (by norm_num)

end NativeDisplacement
end
end MemoryProofs.GaussianEndpoint

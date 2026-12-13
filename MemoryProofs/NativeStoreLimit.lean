import MemoryProofs.NativePulseChannel
import MemoryProofs.DecodedSpinRepresentation

namespace MemoryProofs.NativeStoreLimit
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalCNOT MemoryProofs.PhysicalMoments MemoryProofs.NativeCNOTWork
open MemoryProofs.PhysicalBank MemoryProofs.CarrierSwap MemoryProofs.GaussianEndpoint
open MemoryProofs.DecodedHold MemoryProofs.SafeSwap MemoryProofs.DecodedMovingPath
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy
open MemoryProofs.ThermalTests MemoryProofs.RealProgram MemoryProofs.SpinInstruments
open MemoryProofs.OperationalLimit
open scoped Topology BigOperators Kronecker Matrix.L2OpNorm ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 768
set_option autoImplicit false

variable {I A F C J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J]

omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C] in
private theorem bare_herm (D : Hardware I A F C J) (a : A ⊕ F) : (D.bareSite a)ᴴ=D.bareSite a := by
  change (D.Vᴴ*D.site a*D.V)ᴴ=D.Vᴴ*D.site a*D.V
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,D.siteHerm]

omit [Fintype F] [DecidableEq F] [DecidableEq C] in
private theorem spin_herm (D : Hardware I A F C J) : D.spinHamiltonian.IsHermitian := by
  show D.spinHamiltonianᴴ=D.spinHamiltonian
  have check (c : C) : (Diagonal.realDiag (D.e c))ᴴ=Diagonal.realDiag (D.e c) := by
    ext i j
    by_cases h : i=j <;> simp [Diagonal.realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply,
      Complex.star_def,h,eq_comm]
  simp [Hardware.spinHamiltonian, Matrix.conjTranspose_add,Matrix.conjTranspose_sum,check,bare_herm]
/-- The storage and gate devices share the same reservoir and coupling
operators. The gate adds only the native CNOT control to the spin part. -/
def holdDevice (D : Hardware I A F C J) : Device (Space I) F where
  spin := D.spinHamiltonian
  coupling j := D.bareSite (.inr j)
  spinHerm := spin_herm D
  couplingHerm j := bare_herm D (.inr j)

def pulseDevice (D : Hardware I A F C J) (τ : ℝ) : Device (Space I) F where
  spin := D.spinHamiltonian+D.drive τ
  coupling j := D.bareSite (.inr j)
  spinHerm := by
    show (D.spinHamiltonian+D.drive τ)ᴴ=_
    rw [Matrix.conjTranspose_add,(spin_herm D).eq,D.drive_hermitian]
  couplingHerm j := bare_herm D (.inr j)

def stages (D : Hardware I A F C J) (t₁ τ t₂ : ℝ) : List (Stage (Space I) F) :=
  [.pulse (holdDevice D) t₂,.pulse (pulseDevice D τ) τ,.pulse (holdDevice D) t₁]

omit [DecidableEq C] in
private theorem holdJoint (D : Hardware I A F C J) (μ : F → Measure ℝ)
    (β τ : ℝ) (m k : ℕ) :
    let H := holdDevice D
    GibbsExhaustion.joint H.spin H.coupling μ β m (k+1)=(D.finiteChip μ β τ m k).H := by
  dsimp only
  rw [D.finiteChip_joint]
  rfl

omit [DecidableEq C] in
private theorem pulseJoint (D : Hardware I A F C J) (μ : F → Measure ℝ)
    (β τ : ℝ) (m k : ℕ) :
    let H := pulseDevice D τ
    let P := D.finiteChip μ β τ m k
    GibbsExhaustion.joint H.spin H.coupling μ β m (k+1)=P.H+P.control := by
  dsimp only
  rw [← holdJoint D μ β τ m k]
  change GibbsExhaustion.joint (D.spinHamiltonian+D.drive τ) (fun j : F => D.bareSite (.inr j)) μ β m (k+1)=
    GibbsExhaustion.joint D.spinHamiltonian (fun j : F => D.bareSite (.inr j)) μ β m (k+1)+
      TensorDynamics.system (Config F m (k+1)) (D.drive τ)
  unfold GibbsExhaustion.joint ForwardGibbs.base
  rw [map_add]
  abel

omit [DecidableEq C] in
/-- The reservoir-limit program has exactly the finite native joint
propagator, in the same physical multiplication order. -/
theorem cutoff_program (D : Hardware I A F C J) (μ : F → Measure ℝ)
    (β t₁ τ t₂ : ℝ) (m k : ℕ) :
    let P := D.finiteChip μ β τ m k
    physical μ β (m,k) (fleet (stages D t₁ τ t₂)) =
      evolution P.H t₂*P.U τ*evolution P.H t₁ := by
  dsimp [physical,fleet,stages,stage,matrix]
  rw [holdJoint D μ β τ m k,pulseJoint,Matrix.mul_one]
  simp only [DrivenContour.Chip.U,phase,BranchExpansion.heat,evolution,neg_mul,Matrix.mul_assoc]

omit [Fintype A] [Fintype C] [DecidableEq C] [Fintype J] in
/-- The canonical product root used in the reservoir limit is a valid
native finite-cutoff clean preparation. -/
theorem cutoff_prepared (b : ThermalHistories.Bath F) (R : Mat (Space I)) (d : Cut) :
    PurifiedCollar.density (ReservoirChannels.cleanRoot b R d) =
      CleanPetz.prepared (J := F) (R*Rᴴ) b.β d.1 (d.2+1) := by
  rw [PurifiedCollar.density,ReservoirChannels.clean_square,CleanPetz.free_trace]
  rfl

section Limit
variable {L X Z S T : Type*} [Fintype L] [DecidableEq L] [Fintype X] [Fintype Z]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

def finiteDecoded (D : Hardware I A F C J) (b : ThermalHistories.Bath F) (t₁ τ t₂ : ℝ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (root : Mat (Space I)) (d : Cut) : Channel L L :=
  let P := D.finiteChip b.μ b.β τ d.1 d.2
  let Ujoint := jointFrame (B := Box F d) (D.Vᴴ*U)
  let ψ := carrier Ujoint (ReservoirChannels.cleanRoot b root d)
  let frame := nativeFrame D d.1 d.2 U left right
  ReducedChannel.reduced (DecodedProtocol.output (frame (evolution P.H t₂*P.U τ*evolution P.H t₁)) ψ)

def storeBudget (D : Hardware I A F C J) (u : Params) (t₁ t₂ : ℝ) : ℝ :=
  let pins := fun l : C ⊕ (A ⊕ F) => (NativeGaussianWork.realLabel l).elim 0 (fun _ => 1)
  let rate := ∑ l, 2*‖Sum.elim D.ops D.site l‖*NativeCollarTransport.pinBound u (pins l)
  let waitRate := ∑ l : A ⊕ F, 2*‖D.site l‖*NativeCollarTransport.pinBound u
    ((NativeGaussianWork.heatLabel l).elim 0 (fun _ => 1))
  2*(waitRate*(t₁+t₂)+rate*u.τ)+4*NativeCollarTransport.pinBound u 0


omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C] [Fintype L] [Fintype S] [Fintype T] in
private theorem check_basis_left (D : Hardware I A F C J)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) :
    (D.Vᴴ*U)ᴴ*(D.Vᴴ*U)=1 := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc D.V D.Vᴴ,mul_eq_one_comm.mp D.unit,Matrix.one_mul,left]

omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C]
  [DecidableEq L] [DecidableEq S] [DecidableEq T] in
private theorem check_basis_right (D : Hardware I A F C J)
    (U : Matrix (Space I) (Chip L S T) ℂ) (right : U*Uᴴ=1) :
    (D.Vᴴ*U)*(D.Vᴴ*U)ᴴ=1 := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc U Uᴴ,right,Matrix.one_mul,D.unit]

def spinInput (D : Hardware I A F C J) (U : Matrix (Space I) (Chip L S T) ℂ)
    (left : Uᴴ*U=1) (right : U*Uᴴ=1) : ReservoirChannels.Input L L (Space I) :=
  DecodedSpinRepresentation.input (D.Vᴴ*U) (check_basis_left D U left) (check_basis_right D U right)

def spinReadout (D : Hardware I A F C J) (U : Matrix (Space I) (Chip L S T) ℂ) :
    Channel (Space I) L :=
  DecodedSpinRepresentation.readout (D.Vᴴ*U)

omit [DecidableEq C] in
/-- The cutoff representation used for the clean reservoir limit is
exactly the finite native decoded swap channel. -/
theorem cutoff_decoded (D : Hardware I A F C J) (b : ThermalHistories.Bath F) (t₁ τ t₂ : ℝ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (root : Mat (Space I)) (d : Cut) :
    DecodedThermalLimit.post (spinReadout D U)
      (ReservoirChannels.finite b (spinInput D U left right) (stages D t₁ τ t₂) d
        (ReservoirChannels.cleanRoot b root d)) = finiteDecoded D b t₁ τ t₂ U left right root d := by
  obtain ⟨m,k⟩ := d
  let B := Box F (m,k)
  let K := spinInput D U left right
  let W := ReservoirChannels.cleanRoot b root (m,k)
  change DecodedThermalLimit.post (spinReadout D U)
    (ReducedChannel.reduced (fun (x : Space I × (L × B × (Space I × B))) i =>
      (physical b.μ b.β (m,k) (fleet (stages D t₁ τ t₂))*TensorDynamics.system B (K.op x.2.1 i)*W)
        (x.1,x.2.2.1) x.2.2.2)) = _
  rw [cutoff_program D b.μ b.β t₁ τ t₂ m k]
  exact DecodedSpinRepresentation.finite_representation (D.Vᴴ*U)
    (check_basis_left D U left) (check_basis_right D U right) _ _

/-- The exact finite Gaussian Store--CNOT--Store bound passes to the
continuum channel with the same coefficient. -/
theorem native_gaussian_store_inherited (D : Hardware I A F C J) (b : ThermalHistories.Bath F)
    (u : Params) (temperature : b.β=u.β)
    (spec : PulseBath.Spectrum b.μ u.β u.v₂) (bath : ReverseWords.Bath b.μ u.β u.vβ)
    (hv : 0 ≤ u.v) (mass : ∀ j, (b.μ j).real Set.univ ≤ u.v)
    (aCode : Space I) (code : (∑ c, D.e c aCode)=0)
    (size : u.M=2*Fintype.card I) (siteCount : Fintype.card A=u.M)
    (fieldCount : Fintype.card F=3*u.M) (degree : u.q=D.q) (spread : u.d₀=2*D.width)
    (singleSite : ∀ l, (D.sitePatch l).card ≤ 1) (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g)
    (disorder : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g)
    (gamma : u.γ*u.q ≤ u.b/2) (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (hz : 1 ≤ u.z) (lb : 0 ≤ u.Lb) (hτ : 0 < u.τ)
    (root : Mat (Space I)) (traceOne : (root*rootᴴ).trace=1)
    (clean : (root*rootᴴ)*(∑ c, Diagonal.realDiag (D.e c))=0)
    (H : Bits (Bool × I) →+ Bits X) (Kz : Bits (Bool × I) →+ Bits Z)
    [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
    {κ R : ℝ} (κ₀ : 0 < κ) (hx : Sound H κ) (hzSound : Sound Kz κ)
    (speedMargin : u.b*u.M/κ+2*(D.width:ℝ)<R) (endpointMargin : 2*(u.b*u.M/κ)<R)
    (U : Matrix (Space I) (Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli) (rangeColumn H) (rangeColumn Kz) R)
    (Glogic : Mat L) (g : gramUnit Glogic) (gi : gramUnit Glogicᴴ)
    (encoded : DecodedCNOT.spinGate U*CSSFrame.selectCol 0=CSSFrame.selectCol 0*Glogic)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy H Kz l.2)
    (t₁ t₂ : ℝ) (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (anchor : F) (base : L) :
    let encode := spinInput D U left right
    let readout := spinReadout D U
    let target : Channel L L := fun i j a c => Glogic a i*conj (Glogic c j)
    let out := DecodedThermalLimit.post readout
      (ObservableProtocols.measured b (stages D t₁ u.τ t₂) encode
        (GaussianVectors.bra b (root*rootᴴ) []))
    CP out ∧ TP out ∧
      Tendsto (fun d => diamond (finiteDecoded D b t₁ u.τ t₂ U left right root d-out)) atTop (𝓝 0) ∧
      diamond (out-target) ≤ storeBudget D u t₁ t₂ := by
  dsimp only
  let l := stages D t₁ u.τ t₂
  let encode := spinInput D U left right
  let readout := spinReadout D U
  have valid : CP readout ∧ TP readout :=
    DecodedSpinRepresentation.readout_cptp _ (check_basis_right D U right)
  have identify (d : Cut) :
      DecodedThermalLimit.post readout
        (ReservoirChannels.finite b encode l d (ReservoirChannels.cleanRoot b root d)) =
        finiteDecoded D b t₁ u.τ t₂ U left right root d :=
    cutoff_decoded D b t₁ u.τ t₂ U left right root d
  have transported := DecodedThermalLimit.clean_protocol b encode l root traceOne readout valid
  dsimp only at transported
  have cap (d : Cut) : diamond (finiteDecoded D b t₁ u.τ t₂ U left right root d-
      (fun i j a c => Glogic a i*conj (Glogic c j))) ≤ storeBudget D u t₁ t₂ := by
    have h := cutoff_prepared b root d
    rw [temperature] at h
    have prepTrace : (root*rootᴴ).trace.re=1 := by simp [traceOne]
    have finite :=
      NativePulseChannel.native_gaussian_store_channel D b.μ u d.1 d.2 spec bath hv mass aCode code
        size siteCount fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ hz lb hτ
        (root*rootᴴ) (Matrix.posSemidef_self_mul_conjTranspose root) prepTrace clean
        (ReservoirChannels.cleanRoot b root d) h H Kz κ₀ hx hzSound speedMargin endpointMargin
        U left right dec Glogic g gi encoded energy t₁ t₂ h₁ h₂ anchor base
    dsimp only [finiteDecoded]
    rw [temperature]
    exact finite
  have nonneg : 0 ≤ storeBudget D u t₁ t₂ := by
    unfold storeBudget NativeCollarTransport.pinBound
    positivity
  refine ⟨transported.1,transported.2.1,?_,?_⟩
  · apply transported.2.2.congr' (Filter.Eventually.of_forall ?_)
    intro d
    rw [identify d]
  · rw [ObservableProtocols.clean_eq]
    exact DecodedThermalLimit.inherited readout _ _ _
      (ReservoirChannels.clean_entries b encode l root) nonneg (fun d => identify d ▸ cap d)

end Limit
end
end MemoryProofs.NativeStoreLimit

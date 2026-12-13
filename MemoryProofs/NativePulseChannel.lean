import MemoryProofs.NativeStaticWait

namespace MemoryProofs.NativePulseChannel
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalCNOT MemoryProofs.PhysicalMoments MemoryProofs.NativeCNOTWork
open MemoryProofs.PhysicalBank MemoryProofs.CarrierSwap MemoryProofs.GaussianEndpoint
open MemoryProofs.DecodedHold MemoryProofs.SafeSwap MemoryProofs.DecodedMovingPath
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy
open scoped BigOperators Kronecker Matrix.L2OpNorm ComplexOrder ComplexConjugate
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 512
set_option autoImplicit false

variable {I A F C J L X Z : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype X] [Fintype Z]

private theorem lifted_contract {M B : Type*} [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    (E : Mat (M × B)) (unit : gramUnit E) (C : Matrix (M × (M × B)) M ℂ) :
    ‖lift M E*C‖ ≤ ‖C‖ :=
  DecodedProtocol.contract_left _ _ (opnorm_of_gram _ (lift_unit (L := M) E unit))


/-- Combine the two actual wait defects and the physical pulse defect
on the same propagated bath carrier. -/
theorem store_from_defects {M B : Type*} [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    (W V E : Mat (M × B)) (G : Mat M) (ψ : M × B → ℂ)
    (uW : gramUnit W) (uV : gramUnit V) (uE : gramUnit E)
    (g : gramUnit G) (gi : gramUnit Gᴴ) (normalized : mass ψ=1)
    {before during after : ℝ}
    (first : ‖(lift M W*CarrierSwap.swap-CarrierSwap.swap*lift M W)*prep M ψ‖ ≤ before)
    (pulse : ‖(lift M V*CarrierSwap.swap-twist G*lift M V)*prep M (W *ᵥ ψ)‖ ≤ during)
    (last : ‖(lift M E*twist G-twist G*lift M E)*prep M (V *ᵥ (W *ᵥ ψ))‖ ≤ after) :
    OperationalLimit.diamond
      (ReducedChannel.reduced (DecodedProtocol.output (E*V*W) ψ)-
        (fun i j a b => G a i*conj (G b j))) ≤ 2*(before+during+after) := by
  apply (DecodedProtocol.decoded (E*V*W) G ψ (gram_mul (gram_mul uE uV) uW) g gi normalized).trans
  let S := CarrierSwap.swap (L := M) (B := B)
  let T := twist (B := B) G
  let C := prep M ψ
  let h₁ := (lift M W*S-S*lift M W)*C
  let h₂ := (lift M V*S-T*lift M V)*prep M (W *ᵥ ψ)
  let h₃ := (lift M E*T-T*lift M E)*prep M (V *ᵥ (W *ᵥ ψ))
  have eq : (lift M (E*V*W)*S-T*lift M (E*V*W))*C =
      lift M E*(lift M V*h₁)+lift M E*h₂+h₃ := by
    simp only [h₁,h₂,h₃,C,← lift_prep,lift_product,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  change 2*‖(lift M (E*V*W)*S-T*lift M (E*V*W))*C‖ ≤ _
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have n₁ := (lifted_contract E uE (lift M V*h₁)).trans
    ((lifted_contract V uV h₁).trans first)
  have n₂ := (lifted_contract E uE h₂).trans pulse
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n₁ n₂)) last)

/-- The full physical pulse contributes the moving and free endpoint
defects on the same first-wait carrier. -/
theorem native_gaussian_pulse_defect (D : Hardware I A F C J) (μ : F → Measure ℝ)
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
    (speedMargin : u.b*u.M/κ+2*(D.width:ℝ)<R) (endpointMargin : 2*(u.b*u.M/κ)<R)
    (U : Matrix (Space I) (Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli) (rangeColumn H) (rangeColumn Kz) R)
    (Glogic : Mat L) (g : gramUnit Glogic)
    (encoded : DecodedCNOT.spinGate U*CSSFrame.selectCol 0=CSSFrame.selectCol 0*Glogic)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy H Kz l.2)
    (t₁ : ℝ) (anchor : F) (base : L) :
    let P := D.finiteChip μ u.β u.τ m k
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    let χ := carrier Ujoint (evolution P.H t₁*T₀)
    let gate := nativeFrame D m k U left right (P.U u.τ)
    let pins := fun l : C ⊕ (A ⊕ F) => (NativeGaussianWork.realLabel l).elim 0 (fun _ => 1)
    let rate := ∑ l, 2*‖Sum.elim D.ops D.site l‖*NativeCollarTransport.pinBound u (pins l)
    ‖(lift L gate*CarrierSwap.swap-twist Glogic*lift L gate)*prep L χ‖ ≤
      rate*u.τ+2*NativeCollarTransport.pinBound u 0 := by
  dsimp only
  let P := D.finiteChip μ u.β u.τ m k
  let frame := nativeFrame D m k U left right
  let U₀ := D.Vᴴ*U
  let Ujoint := jointFrame (B := Config F m (k+1)) U₀
  let W := evolution P.H t₁*T₀
  let χ := carrier Ujoint W
  let E := frame (P.D u.τ)
  let M := (nativePath D μ u.β u.τ m k U left right).u u.τ
  let S := CarrierSwap.swap (L := L)
    (B := Gauge H.range Kz.range (Config F m (k+1) × (Space I × Config F m (k+1))))
  let pins := fun l : C ⊕ (A ⊕ F) => (NativeGaussianWork.realLabel l).elim 0 (fun _ => 1)
  let rate := ∑ l, 2*‖Sum.elim D.ops D.site l‖*NativeCollarTransport.pinBound u (pins l)
  have bareUnit : gramUnit (P.D u.τ) :=
    mul_eq_one_comm.mp (evolution_unitary _ (D.finiteChip_drive_hermitian μ u.β u.τ m k) _)
  have move : ‖(lift L M*S-S*lift L M)*prep L χ‖ ≤ rate*u.τ :=
    native_moving_displacement D μ u m k spec bath hv mass aCode code size siteCount fieldCount degree
      spread singleSite ep gp disorder field gamma hT hTβ hz lb hτ η pos one clean T₀ prepared
      H Kz κ₀ hx hzSound speedMargin U left right dec energy t₁ anchor base
  have endpoint : ‖(lift L E*S-twist Glogic*lift L E)*prep L (M *ᵥ χ)‖ ≤
      2*NativeCollarTransport.pinBound u 0 := by
    change ‖(lift L (nativeFrame D m k U left right (P.D u.τ))*S-
      twist Glogic*lift L (nativeFrame D m k U left right (P.D u.τ)))*
        prep L ((nativePath D μ u.β u.τ m k U left right).u u.τ *ᵥ carrier Ujoint W)‖ ≤ _
    rw [nativeFrame_free_pulse D μ u.β u.τ u.τ m k U left right,nativePath_carrier]
    exact native_gaussian_endpoint D μ u m k spec bath hv mass aCode code size siteCount fieldCount degree
      spread singleSite ep gp disorder field gamma hT hTβ hz lb hτ η pos one clean T₀ prepared
      H Kz κ₀ hx hzSound endpointMargin U left right dec Glogic g encoded energy t₁ anchor
  have split :
      (lift L (E*M)*S-twist Glogic*lift L (E*M))*prep L χ =
        lift L E*((lift L M*S-S*lift L M)*prep L χ)+
        (lift L E*S-twist Glogic*lift L E)*prep L (M *ᵥ χ) := by
    rw [← lift_prep,lift_product]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  have contraction := lifted_contract E (nativeFrame_gram D m k U left right _ bareUnit)
    ((lift L M*S-S*lift L M)*prep L χ)
  change ‖(lift L (nativeFrame D m k U left right (P.U u.τ))*S-
    twist Glogic*lift L (nativeFrame D m k U left right (P.U u.τ)))*prep L χ‖ ≤ _
  rw [nativeFrame_physical_pulse D μ u.β u.τ m k U left right]
  change ‖(lift L (E*M)*S-twist Glogic*lift L (E*M))*prep L χ‖ ≤ _
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add (contraction.trans move) endpoint)


/-- The full physical CNOT pulse acts on the original correlated carrier
after the first wait. -/
theorem native_gaussian_pulse_channel (D : Hardware I A F C J) (μ : F → Measure ℝ)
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
    (speedMargin : u.b*u.M/κ+2*(D.width:ℝ)<R) (endpointMargin : 2*(u.b*u.M/κ)<R)
    (U : Matrix (Space I) (Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli) (rangeColumn H) (rangeColumn Kz) R)
    (Glogic : Mat L) (g : gramUnit Glogic) (gi : gramUnit Glogicᴴ)
    (encoded : DecodedCNOT.spinGate U*CSSFrame.selectCol 0=CSSFrame.selectCol 0*Glogic)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy H Kz l.2)
    (t₁ : ℝ) (anchor : F) (base : L) :
    let P := D.finiteChip μ u.β u.τ m k
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    let χ := carrier Ujoint (evolution P.H t₁*T₀)
    let gate := nativeFrame D m k U left right (P.U u.τ)
    let pins := fun l : C ⊕ (A ⊕ F) => (NativeGaussianWork.realLabel l).elim 0 (fun _ => 1)
    let rate := ∑ l, 2*‖Sum.elim D.ops D.site l‖*NativeCollarTransport.pinBound u (pins l)
    OperationalLimit.diamond
      (ReducedChannel.reduced (DecodedProtocol.output gate χ)-
        (fun i j a b => Glogic a i*conj (Glogic b j))) ≤
      2*rate*u.τ+4*NativeCollarTransport.pinBound u 0 := by
  dsimp only
  let P := D.finiteChip μ u.β u.τ m k
  let frame := nativeFrame D m k U left right
  let U₀ := D.Vᴴ*U
  let Ujoint := jointFrame (B := Config F m (k+1)) U₀
  let W := evolution P.H t₁*T₀
  let χ := carrier Ujoint W
  have gateUnit : gramUnit (P.U u.τ) :=
    mul_eq_one_comm.mp (evolution_unitary _ (D.finiteChip_total_hermitian μ u.β u.τ m k) _)
  have holdUnit : gramUnit (evolution P.H t₁) :=
    mul_eq_one_comm.mp (evolution_unitary _ (D.finiteChip_hermitian μ u.β u.τ m k).eq _)
  have right₀ : U₀*U₀ᴴ=1 := by
    simp only [U₀,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,right,Matrix.one_mul,D.unit]
  have jointRight : Ujoint*Ujointᴴ=1 := jointFrame_right U₀ right₀
  have χNorm : CarrierSwap.mass χ=1 := by
    change CarrierSwap.mass (carrier Ujoint (evolution P.H t₁*T₀))=1
    rw [← nativeFrame_carrier D m k U left right,
      mass_unit _ (nativeFrame_gram D m k U left right _ holdUnit),carrier_mass _ jointRight,
      ← hs_trace,Matrix.trace_mul_comm]
    change (PurifiedCollar.density T₀).trace.re=1
    rw [prepared,CleanPetz.prepared_trace,one]
  refine (DecodedProtocol.decoded (frame (P.U u.τ)) Glogic χ
    (nativeFrame_gram D m k U left right _ gateUnit) g gi χNorm).trans ?_
  have hp := native_gaussian_pulse_defect D μ u m k spec bath hv mass aCode code size siteCount fieldCount
    degree spread singleSite ep gp disorder field gamma hT hTβ hz lb hτ η pos one clean T₀ prepared
    H Kz κ₀ hx hzSound speedMargin endpointMargin U left right dec Glogic g encoded energy t₁ anchor base
  exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

/-- Both static waits and the physical CNOT are assembled in one frame.
The first wait acts on the prepared purification and the second wait
acts on the true post-pulse system--bath state. -/
theorem native_gaussian_store_channel (D : Hardware I A F C J) (μ : F → Measure ℝ)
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
    (speedMargin : u.b*u.M/κ+2*(D.width:ℝ)<R) (endpointMargin : 2*(u.b*u.M/κ)<R)
    (U : Matrix (Space I) (Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli) (rangeColumn H) (rangeColumn Kz) R)
    (Glogic : Mat L) (g : gramUnit Glogic) (gi : gramUnit Glogicᴴ)
    (encoded : DecodedCNOT.spinGate U*CSSFrame.selectCol 0=CSSFrame.selectCol 0*Glogic)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy H Kz l.2)
    (t₁ t₂ : ℝ) (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (anchor : F) (base : L) :
    let P := D.finiteChip μ u.β u.τ m k
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    let frame := nativeFrame D m k U left right
    let ψ := carrier Ujoint T₀
    let pins := fun l : C ⊕ (A ⊕ F) => (NativeGaussianWork.realLabel l).elim 0 (fun _ => 1)
    let rate := ∑ l, 2*‖Sum.elim D.ops D.site l‖*NativeCollarTransport.pinBound u (pins l)
    let waitRate := ∑ l : A ⊕ F, 2*‖D.site l‖*NativeCollarTransport.pinBound u
      ((NativeGaussianWork.heatLabel l).elim 0 (fun _ => 1))
    OperationalLimit.diamond
      (ReducedChannel.reduced (DecodedProtocol.output
        (frame (evolution P.H t₂*P.U u.τ*evolution P.H t₁)) ψ)-
          (fun i j a b => Glogic a i*conj (Glogic b j))) ≤
      2*(waitRate*(t₁+t₂)+rate*u.τ)+4*NativeCollarTransport.pinBound u 0 := by
  dsimp only
  let P := D.finiteChip μ u.β u.τ m k
  let frame := nativeFrame D m k U left right
  let U₀ := D.Vᴴ*U
  let Ujoint := jointFrame (B := Config F m (k+1)) U₀
  let ψ := carrier Ujoint T₀
  let W := frame (evolution P.H t₁)
  let V := frame (P.U u.τ)
  let E := frame (evolution P.H t₂)
  have hH := (D.finiteChip_hermitian μ u.β u.τ m k).eq
  have uWait (t : ℝ) : gramUnit (frame (evolution P.H t)) :=
    nativeFrame_gram D m k U left right _ (mul_eq_one_comm.mp (evolution_unitary _ hH t))
  have uPulse : gramUnit V := nativeFrame_gram D m k U left right _
    (mul_eq_one_comm.mp (evolution_unitary _ (D.finiteChip_total_hermitian μ u.β u.τ m k) _))
  have right₀ : U₀*U₀ᴴ=1 := by
    simp only [U₀,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,right,Matrix.one_mul,D.unit]
  have normalized : CarrierSwap.mass ψ=1 := by
    rw [carrier_mass _ (jointFrame_right U₀ right₀),← hs_trace,Matrix.trace_mul_comm]
    change (PurifiedCollar.density T₀).trace.re=1
    rw [prepared,CleanPetz.prepared_trace,one]
  have ev0 : evolution P.H 0=1 := by simp [evolution]
  have firstUnit : gramUnit (1:Mat L) := by simp [gramUnit]
  have firstAdj : gramUnit (1:Mat L)ᴴ := by simp [gramUnit]
  have pre := NativeStaticWait.native_wait_displacement D μ u m k spec bath hv mass aCode code size siteCount
    fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ hz lb hτ η pos one clean T₀ prepared
    H Kz κ₀ hx hzSound speedMargin U left right dec energy
    1 firstUnit firstAdj false 0 t₁ h₁ anchor base
  have post := NativeStaticWait.native_wait_displacement D μ u m k spec bath hv mass aCode code size siteCount
    fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ hz lb hτ η pos one clean T₀ prepared
    H Kz κ₀ hx hzSound speedMargin U left right dec energy
    Glogic g gi true t₁ t₂ h₂ anchor base
  dsimp only at pre post
  rw [if_neg (by decide : ¬false=true),ev0,Matrix.one_mul,Matrix.one_mul,twist_identity] at pre
  rw [if_pos rfl] at post
  have middle := native_gaussian_pulse_defect D μ u m k spec bath hv mass aCode code size siteCount
    fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ hz lb hτ η pos one
    clean T₀ prepared H Kz κ₀ hx hzSound speedMargin endpointMargin U left right dec
    Glogic g encoded energy t₁ anchor base
  dsimp only at middle
  rw [← nativeFrame_carrier D m k U left right] at middle
  rw [← nativeFrame_carrier D m k U left right (P.U u.τ),
    ← nativeFrame_carrier D m k U left right (evolution P.H t₁)] at post
  rw [map_mul,map_mul]
  exact (store_from_defects W V E Glogic ψ (uWait t₁) uPulse (uWait t₂) g gi normalized
    pre middle post).trans_eq (by ring)

end
end MemoryProofs.NativePulseChannel

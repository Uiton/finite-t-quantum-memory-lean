import MemoryProofs.BoundedDefects
import MemoryProofs.ReducedLimits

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

open MemoryProofs.OperationalLimit
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy
variable {I A F C J L X Z : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [Fintype C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype X] [Fintype Z]

private theorem lifted_contract {M B : Type*} [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    (E : Mat (M × B)) (unit : gramUnit E) (C : Matrix (M × (M × B)) M ℂ) :
    ‖lift M E*C‖ ≤ ‖C‖ :=
  DecodedProtocol.contract_left _ _ (opnorm_of_gram _ (lift_unit (L := M) E unit))

/-- The full physical pulse contributes the moving and free endpoint
defects on the same first-wait carrier. -/
theorem pulse_defect (D : Hardware I A F C J) (bth : Bath F Y Λ mB)
    (u : Params) (hτ : 0 < u.τ) (T₀ : Mat (Space I × Y)) (ctrl : Controlled D bth u T₀)
    (H : Bits (Bool × I) →+ Bits X) (Kz : Bits (Bool × I) →+ Bits Z)
    [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
    {κ R : ℝ} (κ₀ : 0 < κ) (hx : Sound H κ) (hzSound : Sound Kz κ)
    (speedMargin : u.b*u.M/κ+2*(D.width:ℝ)<R) (endpointMargin : 2*(u.b*u.M/κ)<R)
    (U : Matrix (Space I) (Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli) (rangeColumn H) (rangeColumn Kz) R)
    (Glogic : Mat L) (g : gramUnit Glogic)
    (encoded : DecodedCNOT.spinGate U*CSSFrame.selectCol 0=CSSFrame.selectCol 0*Glogic)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy H Kz l.2)
    (t₁ : ℝ) (base : L) :
    let P := device D bth u.τ
    let Ujoint := jointFrame (B := Y) (D.Vᴴ*U)
    let χ := carrier Ujoint (evolution P.H t₁*T₀)
    let gate := bathFrame D bth U left right (P.U u.τ)
    let pins : C ⊕ (A ⊕ F) → ℝ := Sum.elim (fun _ => 1) (BoundedClean.amplitudes mB)
    let rate := ∑ l, 2*‖Sum.elim D.ops D.site l‖*(pins l * decay D u Λ mB)
    ‖(lift L gate*CarrierSwap.swap-twist Glogic*lift L gate)*prep L χ‖ ≤
      rate*u.τ+2*decay D u Λ mB := by
  dsimp only
  let P := device D bth u.τ
  let frame := bathFrame D bth U left right
  let U₀ := D.Vᴴ*U
  let Ujoint := jointFrame (B := Y) U₀
  let W := evolution P.H t₁*T₀
  let χ := carrier Ujoint W
  let E := frame (P.D u.τ)
  let M := (bathPath D bth u.τ U left right).u u.τ
  let S := CarrierSwap.swap (L := L)
    (B := Gauge H.range Kz.range (Y × (Space I × Y)))
  let pins : C ⊕ (A ⊕ F) → ℝ := Sum.elim (fun _ => 1) (BoundedClean.amplitudes mB)
  let rate := ∑ l, 2*‖Sum.elim D.ops D.site l‖*(pins l * decay D u Λ mB)
  have bareUnit : gramUnit (P.D u.τ) :=
    mul_eq_one_comm.mp (evolution_unitary _ (drive_adj D bth u.τ) _)
  have move : ‖(lift L M*S-S*lift L M)*prep L χ‖ ≤ rate*u.τ :=
    moving_defect D bth u hτ T₀ ctrl
      H Kz κ₀ hx hzSound speedMargin U left right dec energy t₁ base
  have endpoint : ‖(lift L E*S-twist Glogic*lift L E)*prep L (M *ᵥ χ)‖ ≤
      2*decay D u Λ mB := by
    change ‖(lift L (bathFrame D bth U left right (P.D u.τ))*S-
      twist Glogic*lift L (bathFrame D bth U left right (P.D u.τ)))*
        prep L ((bathPath D bth u.τ U left right).u u.τ *ᵥ carrier Ujoint W)‖ ≤ _
    rw [bathFrame_free_pulse D bth u.τ u.τ U left right,bathPath_carrier]
    exact endpoint_defect D bth u hτ T₀ ctrl
      H Kz κ₀ hx hzSound endpointMargin U left right dec Glogic g encoded energy t₁
  have split :
      (lift L (E*M)*S-twist Glogic*lift L (E*M))*prep L χ =
        lift L E*((lift L M*S-S*lift L M)*prep L χ)+
        (lift L E*S-twist Glogic*lift L E)*prep L (M *ᵥ χ) := by
    rw [← lift_prep,lift_product]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  have contraction := lifted_contract E (bathFrame_gram D bth U left right _ bareUnit)
    ((lift L M*S-S*lift L M)*prep L χ)
  change ‖(lift L (bathFrame D bth U left right (P.U u.τ))*S-
    twist Glogic*lift L (bathFrame D bth U left right (P.U u.τ)))*prep L χ‖ ≤ _
  rw [bathFrame_physical_pulse D bth u.τ U left right]
  change ‖(lift L (E*M)*S-twist Glogic*lift L (E*M))*prep L χ‖ ≤ _
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add (contraction.trans move) endpoint)

/-- Both static waits and the physical CNOT are assembled in one frame.
The first wait acts on the prepared purification and the second wait
acts on the true post-pulse system--bath state. -/
theorem store_channel (D : Hardware I A F C J) (bth : Bath F Y Λ mB)
    (u : Params) (hτ : 0 < u.τ) (T₀ : Mat (Space I × Y)) (ctrl : Controlled D bth u T₀)
    (normalized₀ : (PurifiedCollar.density T₀).trace.re=1)
    (H : Bits (Bool × I) →+ Bits X) (Kz : Bits (Bool × I) →+ Bits Z)
    [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
    {κ R : ℝ} (κ₀ : 0 < κ) (hx : Sound H κ) (hzSound : Sound Kz κ)
    (speedMargin : u.b*u.M/κ+2*(D.width:ℝ)<R) (endpointMargin : 2*(u.b*u.M/κ)<R)
    (U : Matrix (Space I) (Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli) (rangeColumn H) (rangeColumn Kz) R)
    (Glogic : Mat L) (g : gramUnit Glogic) (gi : gramUnit Glogicᴴ)
    (encoded : DecodedCNOT.spinGate U*CSSFrame.selectCol 0=CSSFrame.selectCol 0*Glogic)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy H Kz l.2)
    (t₁ t₂ : ℝ) (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (base : L) :
    let P := device D bth u.τ
    let Ujoint := jointFrame (B := Y) (D.Vᴴ*U)
    let frame := bathFrame D bth U left right
    let ψ := carrier Ujoint T₀
    let pins : C ⊕ (A ⊕ F) → ℝ := Sum.elim (fun _ => 1) (BoundedClean.amplitudes mB)
    let rate := ∑ l, 2*‖Sum.elim D.ops D.site l‖*(pins l * decay D u Λ mB)
    let waitRate := ∑ l : A ⊕ F, 2*‖D.site l‖*(BoundedClean.amplitudes mB l * decay D u Λ mB)
    let out := ReducedChannel.reduced (DecodedProtocol.output
      (frame (evolution P.H t₂*P.U u.τ*evolution P.H t₁)) ψ)
    CP out ∧ TP out ∧ diamond (out-(fun i j a b => Glogic a i*conj (Glogic b j))) ≤
      2*(waitRate*(t₁+t₂)+rate*u.τ)+4*decay D u Λ mB := by
  dsimp only
  let P := device D bth u.τ
  let frame := bathFrame D bth U left right
  let U₀ := D.Vᴴ*U
  let Ujoint := jointFrame (B := Y) U₀
  let ψ := carrier Ujoint T₀
  let W := frame (evolution P.H t₁)
  let V := frame (P.U u.τ)
  let E := frame (evolution P.H t₂)
  have hH := (hermitian D bth u.τ).eq
  have uWait (t : ℝ) : gramUnit (frame (evolution P.H t)) :=
    bathFrame_gram D bth U left right _ (mul_eq_one_comm.mp (evolution_unitary _ hH t))
  have uPulse : gramUnit V := bathFrame_gram D bth U left right _
    (mul_eq_one_comm.mp (evolution_unitary _ (total_adj D bth u.τ) _))
  have right₀ : U₀*U₀ᴴ=1 := by
    simp only [U₀,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,right,Matrix.one_mul,D.unit]
  have normalized : CarrierSwap.mass ψ=1 := by
    rw [carrier_mass _ (jointFrame_right U₀ right₀),← hs_trace,Matrix.trace_mul_comm]
    change (PurifiedCollar.density T₀).trace.re=1
    exact normalized₀
  have ev0 : evolution P.H 0=1 := by simp [evolution]
  have firstUnit : gramUnit (1:Mat L) := by simp [gramUnit]
  have firstAdj : gramUnit (1:Mat L)ᴴ := by simp [gramUnit]
  have pre := hold_defect D bth u T₀ ctrl
    H Kz κ₀ hx hzSound speedMargin U left right dec energy
    1 firstUnit firstAdj false 0 t₁ h₁ base
  have post := hold_defect D bth u T₀ ctrl
    H Kz κ₀ hx hzSound speedMargin U left right dec energy
    Glogic g gi true t₁ t₂ h₂ base
  dsimp only at pre post
  rw [if_neg (by decide : ¬false=true),ev0,Matrix.one_mul,Matrix.one_mul,twist_identity] at pre
  rw [if_pos rfl] at post
  have middle := pulse_defect D bth u hτ T₀ ctrl H Kz κ₀ hx hzSound speedMargin endpointMargin U left right dec
    Glogic g encoded energy t₁ base
  dsimp only at middle
  rw [← bathFrame_carrier D bth U left right] at middle
  rw [← bathFrame_carrier D bth U left right (P.U u.τ),
    ← bathFrame_carrier D bth U left right (evolution P.H t₁)] at post
  rw [map_mul,map_mul]
  refine ⟨ReducedLimits.cp _,?_,?_⟩
  · apply ReducedLimits.tp
    have full := gram_mul (gram_mul (uWait t₂) uPulse) (uWait t₁)
    let B := Gauge H.range Kz.range (Y × (Space I × Y))
    have sw := swap_self (L := L) (B := B)
    have iso := gram_mul (gram_mul sw (lift_unit (L := L) _ full)) sw
    unfold DecodedProtocol.output
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ _ (prep L _),iso,
      Matrix.one_mul,gram_prep,normalized,Complex.ofReal_one,one_smul]
  exact (NativePulseChannel.store_from_defects W V E Glogic ψ (uWait t₁) uPulse (uWait t₂) g gi normalized
    pre middle post).trans_eq (by ring)

end
end MemoryProofs.BoundedStore

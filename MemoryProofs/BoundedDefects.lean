import MemoryProofs.BoundedFrame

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

def Controlled {I A F C J : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    [Fintype F] [Fintype C] [Fintype J] (D : Hardware I A F C J)
    (bth : Bath F Y Λ mB) (u : Params) (W : Mat (Space I × Y)) : Prop :=
  let P := device D bth u.τ
  (∀ t₁, small D (Λ := Λ) (m := mB) u (evolution P.H t₁ * W)) ∧
  (∀ t₁ t, 0 ≤ t → t ≤ u.τ → small D (Λ := Λ) (m := mB) u (P.R t * (evolution P.H t₁ * W))) ∧
  (∀ t₁ t₂, small D (Λ := Λ) (m := mB) u
    (evolution P.H t₂ * (P.U u.τ * (evolution P.H t₁ * W))))

section Terms
variable {I A F C J L S T W : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [Fintype C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]

private theorem spectator_tensor (B : Mat W) :
    siteTensor (L := L) (S := S) (T := T) 1 B =
      (1:Mat L) ⊗ₖ ((1:Mat (S × T)) ⊗ₖ B) := by
  ext ⟨i,s,b⟩ ⟨j,t,c⟩
  by_cases hl : i=j <;> by_cases hs : s=t <;>
    simp [siteTensor_apply,Matrix.kronecker_apply,Matrix.one_apply,hl,hs]

private theorem spin_bath_product (A : Mat (Chip L S T)) (B : Mat W) :
    siteTensor A (1:Mat W)*((1:Mat L) ⊗ₖ ((1:Mat (S × T)) ⊗ₖ B))=siteTensor A B := by
  rw [← spectator_tensor,siteTensor,siteTensor,siteTensor,← map_mul,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]

private theorem diagonal_tensor (e : S × T → ℝ) :
    siteTensor (L := L) (Diagonal.realDiag (fun i : Chip L S T => e i.2)) (1:Mat W) =
      (1:Mat L) ⊗ₖ (Diagonal.realDiag e ⊗ₖ (1:Mat W)) := by
  ext ⟨i,s,b⟩ ⟨j,t,c⟩
  by_cases hl : i=j <;> by_cases hs : s=t <;>
    simp [siteTensor_apply,Matrix.kronecker_apply,Matrix.one_apply,Diagonal.realDiag,
      Matrix.diagonal_apply,hl,hs]

private theorem static_terms (D : Hardware I A F C J) (bth : Bath F Y Λ mB) (τ : ℝ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (e : S × T → ℝ) (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c,D.e c i)=e l.2) :
    let P := device D bth τ
    let B := Y
    let Ref := Space I × B
    let Hb := Diagonal.realDiag bth.energy
    let bg := Diagonal.realDiag e ⊗ₖ (1:Mat (B × Ref)) +
      (1:Mat (S × T)) ⊗ₖ (Hb ⊗ₖ (1:Mat Ref))
    bathFrame D bth U left right P.H = (1:Mat L) ⊗ₖ bg +
      ∑ l : A ⊕ F, siteTensor (Uᴴ*D.site l*U)
        (shortBath bth l ⊗ₖ (1:Mat Ref)) := by
  dsimp only
  let B := Y
  let Ref := Space I × B
  let P := device D bth τ
  let frame := bathFrame D bth U left right
  let U₀ := D.Vᴴ*U
  let Q := Diagonal.realDiag (fun i => ∑ c, D.e c i)
  let E := Diagonal.realDiag (fun i : Chip L S T => e i.2)
  have inv := mul_eq_one_comm.mp D.unit
  have left₀ : U₀ᴴ*U₀=1 := by
    simp only [U₀,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.V D.Vᴴ,inv,Matrix.one_mul,left]
  have matchEnergy : Q*U₀=U₀*E := by
    ext i l
    simp only [Q,E,Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases z : U₀ i l=0
    · simp [z]
    · rw [energy i l z,mul_comm]
  have spin : U₀ᴴ*Q*U₀=E := by
    rw [Matrix.mul_assoc,matchEnergy,← Matrix.mul_assoc,left₀,Matrix.one_mul]
  have sum : (∑ c, Diagonal.realDiag (D.e c))=Q := by
    ext i j
    by_cases eq : i=j <;> simp [Q,Diagonal.realDiag,Matrix.diagonal_apply,
      Matrix.sum_apply,eq,Complex.ofReal_sum]
  have free : P.free = Q ⊗ₖ (1:Mat B) + (1:Mat (Space I)) ⊗ₖ Diagonal.realDiag bth.energy := by
    change (∑ c, (TensorDynamics.system B) (Diagonal.realDiag (D.e c))) + _ = _
    rw [← map_sum,sum]
    rfl
  have letters (l : A ⊕ F) : P.perturbation l = D.bareSite l ⊗ₖ
      shortBath bth l := rfl
  change frame (P.free+∑ l,P.perturbation l)=_
  rw [map_add,map_sum,free,map_add,bathFrame_tensor,bathFrame_tensor]
  rw [show U₀ᴴ*Q*U₀=E from spin,Matrix.mul_one,left₀,Matrix.one_kronecker_one,
    diagonal_tensor,spectator_tensor,Matrix.kronecker_add]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [letters,bathFrame_tensor]
  have move : U₀ᴴ*D.bareSite l*U₀=Uᴴ*D.site l*U := by
    change (D.Vᴴ*U)ᴴ*(D.Vᴴ*D.site l*D.V)*(D.Vᴴ*U)=_
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.V D.Vᴴ,inv,Matrix.one_mul,
      ← Matrix.mul_assoc D.V D.Vᴴ,inv,Matrix.one_mul]
  rw [move]

end Terms

section Wait
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy
variable {I A F C J L X Z : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [Fintype C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype X] [Fintype Z]

/-- Static waits use the same finite bounded-bath Hamiltonian and the same
decoded carrier on both sides of the physical pulse. -/
theorem hold_defect (D : Hardware I A F C J) (bth : Bath F Y Λ mB)
    (u : Params) (T₀ : Mat (Space I × Y)) (ctrl : Controlled D bth u T₀)
    (H : Bits (Bool × I) →+ Bits X) (Kz : Bits (Bool × I) →+ Bits Z)
    [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
    {κ R : ℝ} (κ₀ : 0 < κ) (hx : Sound H κ) (hzSound : Sound Kz κ)
    (margin : u.b*u.M/κ+2*(D.width:ℝ)<R)
    (U : Matrix (Space I) (Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli) (rangeColumn H) (rangeColumn Kz) R)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c,D.e c i)=penaltyEnergy H Kz l.2)
    (G : Mat L) (g : gramUnit G) (gi : gramUnit Gᴴ)
    (afterPulse : Bool) (t₁ t₂ : ℝ) (h₂ : 0 ≤ t₂) (base : L) :
    let P := device D bth u.τ
    let Ujoint := jointFrame (B := Y) (D.Vᴴ*U)
    let χ := carrier Ujoint ((if afterPulse then P.U u.τ else 1)*(evolution P.H t₁*T₀))
    let E := bathFrame D bth U left right (evolution P.H t₂)
    let rate := ∑ l : A ⊕ F, 2*‖D.site l‖*(BoundedClean.amplitudes mB l * decay D u Λ mB)
    ‖(lift L E*twist G-twist G*lift L E)*prep L χ‖ ≤ rate*t₂ := by
  dsimp only
  let P := device D bth u.τ
  let B := Y
  let Ref := Space I × B
  let frame := bathFrame D bth U left right
  let Ujoint := jointFrame (B := B) (D.Vᴴ*U)
  let W := (if afterPulse then P.U u.τ else 1)*(evolution P.H t₁*T₀)
  let χ := carrier Ujoint W
  let path := mapPath frame (bathFrame_adjoint D bth U left right)
    (hold P.H (hermitian D bth u.τ).eq)
  let good := fun v => penaltyEnergy H Kz v < u.b*u.M
  let Ecut := (1:Mat L) ⊗ₖ Diagonal.realDiag
    (fun i : Gauge H.range Kz.range (B × Ref) => if u.b*u.M≤penaltyEnergy H Kz i.1 then 1 else 0)
  let Fld := fun l : A ⊕ F => shortBath bth l
  let Field := fun l => bathAction (L := L) (S := H.range × Kz.range) Ref (Fld l)
  let negI := DrivenContour.Chip.negI
  let Spin := fun l : A ⊕ F => Uᴴ*(negI • D.site l)*U
  let O := fun l => lift L (siteTensor (Spin l) (1:Mat (B × Ref)))
  let bg := Diagonal.realDiag (penaltyEnergy H Kz) ⊗ₖ (1:Mat (B × Ref)) +
    (1:Mat (H.range × Kz.range)) ⊗ₖ (Diagonal.realDiag bth.energy ⊗ₖ (1:Mat Ref))
  let back := lift L ((1:Mat L) ⊗ₖ (negI • bg))
  have complement : 1-lift L Ecut=lift L ((1:Mat L) ⊗ₖ safeGauge (B := B × Ref) good) := by
    have collar : 1-((1:Mat L) ⊗ₖ safeGauge (B := B × Ref) good)=Ecut := by
      rw [safe_input_diagonal]
      ext ⟨i,s,b⟩ ⟨j,t,c⟩
      by_cases same : i=j <;> by_cases gauge : (s,b)=(t,c) <;>
        by_cases en : u.b*u.M≤penaltyEnergy H Kz t <;>
        simp [Ecut,good,Matrix.one_apply,Matrix.diagonal_apply,Diagonal.realDiag,
          Matrix.kronecker_apply,same,gauge,en,not_lt.mpr,lt_of_not_ge]
    change 1-(TensorDynamics.reservoir L) Ecut=_
    rw [← collar,map_sub,map_one,sub_sub_cancel]
    rfl
  have safe (l : A ⊕ F) : (O l*twist G-twist G*O l)*(1-lift L Ecut)=0 := by
    rw [complement]
    have small : u.b*u.M/κ+2*((D.sitePatch l).card:ℝ)<R := by
      have size : ((D.sitePatch l).card:ℝ) ≤ D.width := by exact_mod_cast D.siteWidth l
      linarith
    have h := LocalPauliExpansion.moving_letter_safe (D.sitePatch l) (D.site l) u.τ 0
      (D.siteSupport l) U left right (rangeColumn H) (rangeColumn Kz) small dec base G
      good (fun v hv => low_energy_safe H Kz κ₀ hx hzSound hv) (1:Mat (B × Ref))
    simpa [O,Spin,negI,WorkSamples.spinAt,BranchExpansion.heat] using h
  have terms (s : ℝ) : lift L (path.gen s)=back+∑ l, O l*lift L (Field l) := by
    change (TensorDynamics.reservoir L) (frame (negI • P.H))=_
    have representation := static_terms D bth u.τ U left right (penaltyEnergy H Kz) energy
    dsimp only at representation
    rw [map_smul,representation,smul_add,Finset.smul_sum,map_add,map_sum]
    apply congrArg₂ (·+·)
    · simp only [back,← Matrix.kronecker_smul]
      rfl
    · apply sum_congr rfl
      intro l _
      change lift L (negI • siteTensor (Uᴴ*D.site l*U) (Fld l ⊗ₖ (1:Mat Ref))) =
        lift L (siteTensor (Spin l) 1)*lift L (Field l)
      rw [← lift_product]
      change _ = lift L (siteTensor (Spin l) 1*((1:Mat L) ⊗ₖ
        ((1:Mat (H.range × Kz.range)) ⊗ₖ (Fld l ⊗ₖ (1:Mat Ref)))))
      rw [spin_bath_product]
      simp only [Spin,Matrix.mul_smul,Matrix.smul_mul,siteTensor,Matrix.smul_kronecker,map_smul]
      rfl
  apply ProtocolSwapBound.segment path (twist G) χ h₂
  intro s _
  have h := AnalyticProtocol.local_rate path (twist G) χ s Ecut back O Field
    (opnorm_of_gram _ (twist_unit G g gi)) (spectator_twist_comm G (negI • bg)).symm
    (terms s) safe (fun l => (spectator_twist_comm G ((1:Mat (H.range × Kz.range)) ⊗ₖ
      (Fld l ⊗ₖ (1:Mat Ref)))).symm)
  refine h.trans (sum_le_sum fun l _ => ?_)
  have moving : path.u s *ᵥ χ = carrier Ujoint (evolution P.H s*W) :=
    bathFrame_carrier D bth U left right _ _
  rw [moving]
  have sm : small D (Λ := Λ) (m := mB) u (evolution P.H s * W) := by
    unfold W
    cases afterPulse
    · simp only [Bool.false_eq_true,if_false,Matrix.one_mul]
      have comp : evolution P.H s*evolution P.H t₁=evolution P.H (s+t₁) := by
        simp only [DrivenContour.Chip.evolution_as_heat,BathFrames.heat_add,Complex.ofReal_add,add_mul]
      rw [← Matrix.mul_assoc,comp]
      exact ctrl.1 _
    · exact ctrl.2.2 t₁ s
  have pinned := carrier_pin D u U right (penaltyEnergy H Kz) energy _ sm (Fld l)
    (bareHerm bth l) (BoundedClean.field_sizes bth l)
  have strength : ‖O l‖ ≤ ‖D.site l‖ := by
    refine (spinRateNorm_le U left (negI • D.site l) (B × Ref)).trans_eq ?_
    simp [negI,DrivenContour.Chip.negI,norm_smul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left strength (by norm_num)) pinned
    (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))

end Wait


section Soundness
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy MemoryProofs.NativeCNOTSupport
open MemoryProofs.CNOT (Bit)
variable {I A F C J L X Z : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [Fintype C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype X] [Fintype Z]

/-- The actual interacting moving pulse after the first static wait
satisfies the integrated swap bound. The rate uses the zero-pin collar
for checks and disorder and the one-pin estimate for each field label. -/
theorem moving_defect (D : Hardware I A F C J) (bth : Bath F Y Λ mB)
    (u : Params) (hτ : 0 < u.τ) (T₀ : Mat (Space I × Y)) (ctrl : Controlled D bth u T₀)
    (H : Bits (Bool × I) →+ Bits X) (Kz : Bits (Bool × I) →+ Bits Z)
    [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
    {κ R : ℝ} (κ₀ : 0 < κ) (hx : Sound H κ) (hzSound : Sound Kz κ)
    (margin : u.b*u.M/κ+2*(D.width:ℝ)<R)
    (U : Matrix (Space I) (Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli) (rangeColumn H) (rangeColumn Kz) R)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy H Kz l.2)
    (t₁ : ℝ) (base : L) :
    let P := device D bth u.τ
    let Ujoint := jointFrame (B := Y) (D.Vᴴ*U)
    let χ := carrier Ujoint (evolution P.H t₁*T₀)
    let path := bathPath D bth u.τ U left right
    let pins : C ⊕ (A ⊕ F) → ℝ := Sum.elim (fun _ => 1) (BoundedClean.amplitudes mB)
    ‖(lift L (path.u u.τ)*CarrierSwap.swap-CarrierSwap.swap*lift L (path.u u.τ))*prep L χ‖ ≤
      (∑ l, 2*‖Sum.elim D.ops D.site l‖*(pins l * decay D u Λ mB))*u.τ := by
  classical
  dsimp only
  let P := device D bth u.τ
  let B := Y
  let Ref := Space I × B
  let Ujoint := jointFrame (B := B) (D.Vᴴ*U)
  let χ := carrier Ujoint (evolution P.H t₁*T₀)
  let path := bathPath D bth u.τ U left right
  let good := fun v => penaltyEnergy H Kz v < u.b*u.M
  let Ls := fun s l => Uᴴ*spinLetter D u.τ s l*U
  let Lb := fun (s : ℝ) (l : C ⊕ (A ⊕ F)) =>
    rotated bth s l ⊗ₖ (1:Mat Ref)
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
    exact bathPath_generator D bth u.τ U left right s
  · intro s _
    choose w c sx sz eq using short s
    exact ⟨w,c,sx,sz,eq⟩
  · intro s hs
    dsimp only
    rw [collar,bathPath_carrier]
    apply sum_le_sum
    intro l _
    have vr := rotated_bound bth s l
    have pinned := carrier_pin D u U right (penaltyEnergy H Kz) energy _
      (ctrl.2.1 t₁ s hs.1 hs.2.le) _ vr.1 vr.2
    have stronger : ‖lift L (siteTensor (Ls s l) (1:Mat (B × Ref)))‖ ≤ ‖Sum.elim D.ops D.site l‖ :=
      (spinRateNorm_le U left (spinLetter D u.τ s l) (B × Ref)).trans (spinLetter_norm_le D u.τ s l)
    exact mul_le_mul (mul_le_mul_of_nonneg_left stronger (by norm_num)) pinned
      (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))

end Soundness

section NativeDisplacement
variable {I A F C J L X Z : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [Fintype C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype X] [Fintype Z]
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy MemoryProofs.DecodedCNOT

set_option synthInstance.maxSize 512 in
/-- The endpoint displacement on the unmodified moving-pulse
carrier is controlled by exactly the same finite-bath collar moment. -/
theorem endpoint_defect (D : Hardware I A F C J) (bth : Bath F Y Λ mB)
    (u : Params) (hτ : 0 < u.τ) (T₀ : Mat (Space I × Y)) (ctrl : Controlled D bth u T₀)
    (H : Bits (Bool × I) →+ Bits X) (Kz : Bits (Bool × I) →+ Bits Z)
    [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
    {κ R : ℝ} (κ₀ : 0 < κ) (hx : Sound H κ) (hzSound : Sound Kz κ)
    (margin : 2*(u.b*u.M/κ)<R)
    (U : Matrix (Space I) (SafeSwap.Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : SafeSwap.Corrects (CSSFrame.decoded U pauli) (rangeColumn H) (rangeColumn Kz) R)
    (Glogic : Mat L) (g : gramUnit Glogic) (encoded : spinGate U*CSSFrame.selectCol 0=CSSFrame.selectCol 0*Glogic)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy H Kz l.2)
    (t₁ : ℝ) :
    let P := device D bth u.τ
    let W := P.R u.τ*(evolution P.H t₁*T₀)
    let Ujoint := jointFrame (B := Y) (D.Vᴴ*U)
    let χ := carrier Ujoint W
    let Vbath := Diagonal.realDiag bth.energy
    let E := siteTensor (Uᴴ*evolution (NativeDrive.control I u.τ) u.τ*U)
      (evolution (TensorDynamics.system (Space I × Y) Vbath) u.τ)
    ‖(lift L E*CarrierSwap.swap-twist Glogic*lift L E)*prep L χ‖ ≤
      2*decay D u Λ mB := by
  dsimp only
  let P := device D bth u.τ
  let W := P.R u.τ*(evolution P.H t₁*T₀)
  let U₀ := D.Vᴴ*U
  let Ujoint := jointFrame (B := Y) U₀
  let Vbath := Diagonal.realDiag bth.energy
  let V := TensorDynamics.system (Space I × Y) Vbath
  let χ := carrier Ujoint W
  have vHerm : Vᴴ=V := by
    have h : Vbathᴴ=Vbath := (BoundedBathWork.diag_adj _).eq
    change (Vbath ⊗ₖ (1:Mat (Space I × Y)))ᴴ=_
    rw [CarrierSwap.adj_tensor,h,Matrix.conjTranspose_one]
    rfl
  have right₀ : U₀*U₀ᴴ=1 := by
    simp only [U₀,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,right,Matrix.one_mul,D.unit]
  have rightJ : Ujoint*Ujointᴴ=1 := jointFrame_right U₀ right₀
  let Q := collar (T := Y) D u
  have eq : Q = Diagonal.realDiag (fun i : Space I × Y =>
      if u.b*u.M ≤ ∑ c, D.e c i.1 then 1 else 0) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i=j <;> by_cases g : a=b <;>
      simp [Q,collar,projector,Diagonal.realDiag,Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply,Matrix.one_apply,h,g]
  have proj := jointFrame_collar (B := Y) U₀ (fun i => ∑ c, D.e c i) _ (u.b*u.M) energy
  rw [← eq] at proj
  have projected := collar_carrier Ujoint Q W
    (fun s => if u.b*u.M≤penaltyEnergy H Kz s then 1 else 0)
    (collar_projection D u).1 proj
  have tail : Real.sqrt (hs (Q*W)) ≤ decay D u Λ mB :=
    (ctrl.2.1 t₁ u.τ hτ.le le_rfl 1 Matrix.conjTranspose_one).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le (Diagonal.norm_unitary_le (by simp)))
  have h := sound_endpoint_transport H Kz κ₀ hx hzSound margin U left right dec Glogic g
    encoded V vHerm u.τ hτ χ
  dsimp only at h
  apply h.trans
  rw [projected,carrier_mass Ujoint rightJ]
  exact mul_le_mul_of_nonneg_left tail (by norm_num)

end NativeDisplacement

end
end MemoryProofs.BoundedStore

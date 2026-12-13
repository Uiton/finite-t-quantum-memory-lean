import MemoryProofs.DecodedMovingPath

namespace MemoryProofs.NativeStaticWait
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalCNOT MemoryProofs.PhysicalMoments MemoryProofs.NativeCNOTWork
open MemoryProofs.PhysicalBank MemoryProofs.CarrierSwap MemoryProofs.GaussianEndpoint
open MemoryProofs.GaussianPinnedPulse MemoryProofs.DecodedHold MemoryProofs.SafeSwap
open MemoryProofs.SwapTransport MemoryProofs.DecodedMovingPath MemoryProofs.NativeCNOTSupport
open scoped BigOperators Kronecker Matrix.L2OpNorm ComplexOrder
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false

section Terms
variable {I A F C J L S T W : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J] [Fintype L] [DecidableEq L]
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

omit [DecidableEq C] in
private theorem native_static_terms (D : Hardware I A F C J) (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ)
    (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (e : S × T → ℝ) (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c,D.e c i)=e l.2) :
    let P := D.finiteChip μ β τ m k
    let B := Config F m (k+1)
    let Ref := Space I × B
    let Hb := PhysicalBank.free F m (k+1)
    let bg := Diagonal.realDiag e ⊗ₖ (1:Mat (B × Ref)) +
      (1:Mat (S × T)) ⊗ₖ (Hb ⊗ₖ (1:Mat Ref))
    nativeFrame D m k U left right P.H = (1:Mat L) ⊗ₖ bg +
      ∑ l : A ⊕ F, siteTensor (Uᴴ*D.site l*U)
        (WorkSamples.fieldAt μ β m k 0 (NativeGaussianWork.heatLabel l) ⊗ₖ (1:Mat Ref)) := by
  dsimp only
  let B := Config F m (k+1)
  let Ref := Space I × B
  let P := D.finiteChip μ β τ m k
  let frame := nativeFrame D m k U left right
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
  have free : P.free = Q ⊗ₖ (1:Mat B) + (1:Mat (Space I)) ⊗ₖ PhysicalBank.free F m (k+1) := by
    change (∑ c, (TensorDynamics.system B) (Diagonal.realDiag (D.e c))) + _ = _
    rw [← map_sum,sum]
    rfl
  have letters (l : A ⊕ F) : P.perturbation l = D.bareSite l ⊗ₖ
      WorkSamples.fieldAt μ β m k 0 (NativeGaussianWork.heatLabel l) := rfl
  change frame (P.free+∑ l,P.perturbation l)=_
  rw [map_add,map_sum,free,map_add,nativeFrame_tensor,nativeFrame_tensor]
  rw [show U₀ᴴ*Q*U₀=E from spin,Matrix.mul_one,left₀,Matrix.one_kronecker_one,
    diagonal_tensor,spectator_tensor,Matrix.kronecker_add]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [letters,nativeFrame_tensor]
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
  [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype X] [Fintype Z]

/-- Static waits use the same finite Gaussian Hamiltonian and the same
decoded carrier on both sides of the physical pulse. -/
theorem native_wait_displacement (D : Hardware I A F C J) (μ : F → Measure ℝ)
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
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c,D.e c i)=penaltyEnergy H Kz l.2)
    (G : Mat L) (g : gramUnit G) (gi : gramUnit Gᴴ)
    (afterPulse : Bool) (t₁ t₂ : ℝ) (h₂ : 0 ≤ t₂) (anchor : F) (base : L) :
    let P := D.finiteChip μ u.β u.τ m k
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    let χ := carrier Ujoint ((if afterPulse then P.U u.τ else 1)*(evolution P.H t₁*T₀))
    let E := nativeFrame D m k U left right (evolution P.H t₂)
    let rate := ∑ l : A ⊕ F, 2*‖D.site l‖*NativeCollarTransport.pinBound u
      ((NativeGaussianWork.heatLabel l).elim 0 (fun _ => 1))
    ‖(lift L E*twist G-twist G*lift L E)*prep L χ‖ ≤ rate*t₂ := by
  dsimp only
  let P := D.finiteChip μ u.β u.τ m k
  let B := Config F m (k+1)
  let Ref := Space I × B
  let frame := nativeFrame D m k U left right
  let Ujoint := jointFrame (B := B) (D.Vᴴ*U)
  let W := (if afterPulse then P.U u.τ else 1)*(evolution P.H t₁*T₀)
  let χ := carrier Ujoint W
  let path := mapPath frame (nativeFrame_adjoint D m k U left right)
    (hold P.H (D.finiteChip_hermitian μ u.β u.τ m k).eq)
  let good := fun v => penaltyEnergy H Kz v < u.b*u.M
  let Ecut := (1:Mat L) ⊗ₖ Diagonal.realDiag
    (fun i : Gauge H.range Kz.range (B × Ref) => if u.b*u.M≤penaltyEnergy H Kz i.1 then 1 else 0)
  let Fld := fun l : A ⊕ F => WorkSamples.fieldAt μ u.β m k 0 (NativeGaussianWork.heatLabel l)
  let Field := fun l => bathAction (L := L) (S := H.range × Kz.range) Ref (Fld l)
  let negI := DrivenContour.Chip.negI
  let Spin := fun l : A ⊕ F => Uᴴ*(negI • D.site l)*U
  let O := fun l => lift L (siteTensor (Spin l) (1:Mat (B × Ref)))
  let bg := Diagonal.realDiag (penaltyEnergy H Kz) ⊗ₖ (1:Mat (B × Ref)) +
    (1:Mat (H.range × Kz.range)) ⊗ₖ (PhysicalBank.free F m (k+1) ⊗ₖ (1:Mat Ref))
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
    have representation := native_static_terms D μ u.β u.τ m k U left right (penaltyEnergy H Kz) energy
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
    nativeFrame_carrier D m k U left right _ _
  rw [moving]
  have pinned := native_wait_label_mass D μ u m k spec bath hv mass aCode code size siteCount fieldCount
    degree spread singleSite ep gp disorder field gamma hT hTβ hz lb hτ η pos one clean T₀ prepared
    U right (penaltyEnergy H Kz) energy afterPulse t₁ s anchor (NativeGaussianWork.heatLabel l)
  have strength : ‖O l‖ ≤ ‖D.site l‖ := by
    refine (spinRateNorm_le U left (negI • D.site l) (B × Ref)).trans_eq ?_
    simp [negI,DrivenContour.Chip.negI,norm_smul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left strength (by norm_num)) pinned
    (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))

end Wait

end
end MemoryProofs.NativeStaticWait

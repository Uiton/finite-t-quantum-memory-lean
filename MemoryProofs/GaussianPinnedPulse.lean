import MemoryProofs.GaussianEndpoint

namespace MemoryProofs.GaussianPinnedPulse
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalCNOT MemoryProofs.PhysicalMoments MemoryProofs.NativeCNOTWork
open MemoryProofs.PhysicalBank MemoryProofs.CarrierSwap MemoryProofs.GaussianEndpoint
open scoped BigOperators Kronecker Matrix.L2OpNorm ComplexOrder
noncomputable section
set_option maxHeartbeats 4400000

section Coordinates
variable {P L S B A : Type*} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
  [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]

/-- The real-time field acts on the untraced bath coordinate, leaving
the decoder's logical and syndrome coordinates and the purifier fixed. -/
def bathAction (A : Type*) [Fintype A] [DecidableEq A] (F : Mat B) :
    Mat (L × (S × (B × A))) :=
  (1:Mat L) ⊗ₖ ((1:Mat S) ⊗ₖ (F ⊗ₖ (1:Mat A)))

omit [DecidableEq B] in
private theorem bathAction_apply (F : Mat B) (x : L × (S × (B × A)) → ℂ)
    (l : L) (s : S) (b : B) (a : A) :
    (bathAction A F *ᵥ x) (l,s,b,a) = ∑ c, F b c*x (l,s,c,a) := by
  simp [bathAction, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, mul_ite, mul_assoc, eq_comm]

omit [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype B] in
private theorem frame_adjoint (U : Matrix P (L × S) ℂ) :
    (jointFrame (B := B) U)ᴴ =
      (Uᴴ ⊗ₖ (1:Mat B)).submatrix (Equiv.prodAssoc L S B).symm id := by
  ext ⟨l,s,b⟩ ⟨p,c⟩
  by_cases h : b=c <;> simp [jointFrame, Matrix.kronecker_apply, Matrix.one_apply, h, eq_comm]

omit [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] in
private theorem frame_adjoint_field (U : Matrix P (L × S) ℂ) (F : Mat B) :
    (jointFrame U)ᴴ * TensorDynamics.reservoir P F =
      (Uᴴ ⊗ₖ F).submatrix (Equiv.prodAssoc L S B).symm id := by
  rw [frame_adjoint]
  change (Uᴴ ⊗ₖ (1:Mat B)).submatrix (Equiv.prodAssoc L S B).symm id *
    ((1:Mat P) ⊗ₖ F) = _
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul] using
    (Matrix.submatrix_mul_equiv (Uᴴ ⊗ₖ (1:Mat B)) ((1:Mat P) ⊗ₖ F)
      (Equiv.prodAssoc L S B).symm (Equiv.refl _) id)

/-- Transporting a reservoir field through the joint decoder frame keeps
its action on the same finite Gaussian bath on both sides of the equality. -/
theorem reservoir_carrier (U : Matrix P (L × S) ℂ) (F : Mat B) (W : Mat (P × B)) :
    bathAction (P × B) F *ᵥ carrier (jointFrame U) W =
      carrier (jointFrame U) (TensorDynamics.reservoir P F * W) := by
  funext ⟨l,s,b,a⟩
  rw [bathAction_apply]
  change (∑ c, F b c*((jointFrame (B := B) U)ᴴ*W : Matrix (L × (S × B)) (P × B) ℂ) (l,s,c) a) =
    ((jointFrame (B := B) U)ᴴ*(TensorDynamics.reservoir P F*W) :
      Matrix (L × (S × B)) (P × B) ℂ) (l,s,b) a
  rw [← Matrix.mul_assoc, frame_adjoint_field]
  simp only [frame_adjoint, Matrix.mul_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id_eq, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univ, if_true, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  ring

end Coordinates

section Hardware
variable {I A F C J L S : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J] [Fintype L] [DecidableEq L]
  [Fintype S] [DecidableEq S]
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy

/-- Free-bath conjugation in the native moving generator gives precisely
the real-time insertion whose Gaussian Wick bound is available. -/
theorem rotated_insertion (μ : F → Measure ℝ) (β : ℝ) (m k : ℕ) (j : F) (s : ℝ) :
    (evolution (PhysicalBank.free F m (k+1)) s)ᴴ * insertion μ β m (k+1) j 0 *
      evolution (PhysicalBank.free F m (k+1)) s =
      insertion μ β m (k+1) j (Complex.I*s) := by
  rw [DrivenContour.Chip.inverse_time _ (ThermalHistories.free_herm (m,k)),
    DrivenContour.Chip.evolution_as_heat]
  simpa only [DrivenContour.Chip.negI, neg_neg, mul_neg, mul_comm (s:ℂ) Complex.I] using
    PhysicalBank.rotate μ β m (k+1) j (Complex.I*s)

set_option synthInstance.maxSize 512 in
/-- The one-pin estimate in the decoded rate uses the actual finite-cutoff
Gaussian purification after the first static wait and at time s of the
moving pulse. The collar and field are applied to that same column. -/
theorem native_moving_field_mass (D : Hardware I A F C J) (μ : F → Measure ℝ)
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
    (U : Matrix (Space I) (L × S) ℂ) (right : U*Uᴴ=1) (eDec : S → ℝ)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=eDec l.2)
    (t₁ s : ℝ) (hs : 0 ≤ s) (hsτ : s ≤ u.τ) (j : F) :
    let P := D.finiteChip μ u.β u.τ m k
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    let χ := carrier Ujoint (P.R s*(evolution P.H t₁*T))
    let Hbath := PhysicalBank.free F m (k+1)
    let V := (evolution Hbath s)ᴴ * insertion μ u.β m (k+1) j 0 * evolution Hbath s
    let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag
      (fun i : S × (Config F m (k+1) × (Space I × Config F m (k+1))) =>
        if u.b*u.M≤eDec i.1 then 1 else 0)
    Real.sqrt (CarrierSwap.mass (Q *ᵥ (bathAction (Space I × Config F m (k+1)) V *ᵥ χ))) ≤
      NativeCollarTransport.pinBound u 1 := by
  dsimp only
  let P := D.finiteChip μ u.β u.τ m k
  let U₀ := D.Vᴴ*U
  let Ujoint := jointFrame (B := Config F m (k+1)) U₀
  let W := P.R s*(evolution P.H t₁*T)
  let V := insertion μ u.β m (k+1) j (Complex.I*s)
  have right₀ : U₀*U₀ᴴ=1 := by
    simp only [U₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, right, Matrix.one_mul, D.unit]
  have rightJ : Ujoint*Ujointᴴ=1 := jointFrame_right U₀ right₀
  rw [rotated_insertion, reservoir_carrier]
  rw [collar_carrier Ujoint (D.energyCollar u m k) (TensorDynamics.reservoir (Space I) V*W)
    (fun i => if u.b*u.M≤eDec i then 1 else 0) (D.energyCollar_projector u m k).1
    (jointFrame_collar U₀ (fun i => ∑ c, D.e c i) eDec _ energy), carrier_mass Ujoint rightJ]
  have tail := NativeCollarTransport.native_carrier_mass_orbit D μ u m k spec bath hv mass
    aCode code size siteCount fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ
    hz lb hτ η pos one clean T prepared false s hs hsτ t₁ 0 j s 1
  have e0 : evolution P.H 0=1 := by simp [evolution]
  dsimp only at tail
  rw [if_neg (by decide : ¬false=true), e0, Matrix.one_mul, PurifiedCollar.mass_vector] at tail
  simpa only [Hardware.pinnedEnergyCollar, pow_one, Matrix.mul_assoc] using tail

set_option synthInstance.maxSize 512 in
/-- Every native pulse label has its own pinned bound. Check and scalar
disorder labels contribute the unpinned collar, while a field label
contributes the corresponding real-time Gaussian insertion. -/
theorem native_moving_label_mass (D : Hardware I A F C J) (μ : F → Measure ℝ)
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
    (U : Matrix (Space I) (L × S) ℂ) (right : U*Uᴴ=1) (eDec : S → ℝ)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=eDec l.2)
    (t₁ s : ℝ) (hs : 0 ≤ s) (hsτ : s ≤ u.τ) (anchor : F) (label : Option F) :
    let P := D.finiteChip μ u.β u.τ m k
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    let χ := carrier Ujoint (P.R s*(evolution P.H t₁*T))
    let V := WorkSamples.fieldAt μ u.β m k (Complex.I*s) label
    let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag
      (fun i : S × (Config F m (k+1) × (Space I × Config F m (k+1))) =>
        if u.b*u.M≤eDec i.1 then 1 else 0)
    Real.sqrt (CarrierSwap.mass (Q *ᵥ (bathAction (Space I × Config F m (k+1)) V *ᵥ χ))) ≤
      NativeCollarTransport.pinBound u (label.elim 0 (fun _ => 1)) := by
  cases label with
  | some j =>
    have h := native_moving_field_mass D μ u m k spec bath hv mass
      aCode code size siteCount fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ
      hz lb hτ η pos one clean T prepared U right eDec energy t₁ s hs hsτ j
    dsimp only at h
    rw [rotated_insertion] at h
    exact h
  | none =>
    dsimp only [WorkSamples.fieldAt,Option.elim]
    let P := D.finiteChip μ u.β u.τ m k
    let U₀ := D.Vᴴ*U
    let Ujoint := jointFrame (B := Config F m (k+1)) U₀
    let W := P.R s*(evolution P.H t₁*T)
    have right₀ : U₀*U₀ᴴ=1 := by
      simp only [U₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, right, Matrix.one_mul, D.unit]
    have rightJ : Ujoint*Ujointᴴ=1 := jointFrame_right U₀ right₀
    rw [reservoir_carrier, map_one, Matrix.one_mul]
    rw [collar_carrier Ujoint (D.energyCollar u m k) W
      (fun i => if u.b*u.M≤eDec i then 1 else 0) (D.energyCollar_projector u m k).1
      (jointFrame_collar U₀ (fun i => ∑ c, D.e c i) eDec _ energy), carrier_mass Ujoint rightJ]
    have tail := NativeCollarTransport.native_carrier_mass_orbit D μ u m k spec bath hv mass
      aCode code size siteCount fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ
      hz lb hτ η pos one clean T prepared false s hs hsτ t₁ 0 anchor s 0
    have e0 : evolution P.H 0=1 := by simp [evolution]
    dsimp only at tail
    rw [if_neg (by decide : ¬false=true),e0,Matrix.one_mul,NativeOrbitCollar.pinned_zero,
      PurifiedCollar.mass_vector] at tail
    exact tail

set_option synthInstance.maxSize 512 in
/-- Static ready fields have the matching collar bound during each wait.
The second wait starts after the actual full pulse on the original
purification, with the physical bath and reference retained. -/
theorem native_wait_label_mass (D : Hardware I A F C J) (μ : F → Measure ℝ)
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
    (U : Matrix (Space I) (L × S) ℂ) (right : U*Uᴴ=1) (eDec : S → ℝ)
    (energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=eDec l.2)
    (afterPulse : Bool) (t₁ t₂ : ℝ) (anchor : F) (label : Option F) :
    let P := D.finiteChip μ u.β u.τ m k
    let Ujoint := jointFrame (B := Config F m (k+1)) (D.Vᴴ*U)
    let before := (if afterPulse then P.U u.τ else 1)*(evolution P.H t₁*T)
    let χ := carrier Ujoint (evolution P.H t₂*before)
    let V := WorkSamples.fieldAt μ u.β m k 0 label
    let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag
      (fun i : S × (Config F m (k+1) × (Space I × Config F m (k+1))) =>
        if u.b*u.M≤eDec i.1 then 1 else 0)
    Real.sqrt (CarrierSwap.mass (Q *ᵥ (bathAction (Space I × Config F m (k+1)) V *ᵥ χ))) ≤
      NativeCollarTransport.pinBound u (label.elim 0 (fun _ => 1)) := by
  dsimp only
  let P := D.finiteChip μ u.β u.τ m k
  let U₀ := D.Vᴴ*U
  let Ujoint := jointFrame (B := Config F m (k+1)) U₀
  let W := evolution P.H t₂*((if afterPulse then P.U u.τ else 1)*(evolution P.H t₁*T))
  let V := TensorDynamics.reservoir (Space I) (WorkSamples.fieldAt μ u.β m k 0 label)
  have right₀ : U₀*U₀ᴴ=1 := by
    simp only [U₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, right, Matrix.one_mul, D.unit]
  have rightJ : Ujoint*Ujointᴴ=1 := jointFrame_right U₀ right₀
  rw [reservoir_carrier]
  rw [collar_carrier Ujoint (D.energyCollar u m k) (V*W)
    (fun i => if u.b*u.M≤eDec i then 1 else 0) (D.energyCollar_projector u m k).1
    (jointFrame_collar U₀ (fun i => ∑ c, D.e c i) eDec _ energy), carrier_mass Ujoint rightJ]
  let j := label.getD anchor
  let p := label.elim 0 (fun _ => 1)
  have tail := NativeCollarTransport.native_carrier_mass_orbit D μ u m k spec bath hv mass
    aCode code size siteCount fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ
    hz lb hτ η pos one clean T prepared afterPulse 0 le_rfl hτ.le t₁ t₂ j 0 p
  have ev (K : Mat (Space I × Config F m (k+1))) : evolution K 0=1 := by simp [evolution]
  have zero : P.R 0=1 := by
    rw [DrivenContour.Chip.R,DrivenContour.Chip.D,DrivenContour.Chip.U,ev,ev,
      Matrix.conjTranspose_one,Matrix.one_mul]
  dsimp only at tail
  change Real.sqrt (CarrierSwap.mass (PurifiedCollar.vector
    (D.pinnedEnergyCollar μ u m k j 0 p*
      (evolution P.H t₂*((if afterPulse then P.U u.τ else P.R 0)*(evolution P.H t₁*T)))))) ≤ _ at tail
  rw [zero,PurifiedCollar.mass_vector] at tail
  have eq : D.pinnedEnergyCollar μ u m k j 0 p=D.energyCollar u m k*V := by
    cases label <;> simp [j,p,V,Hardware.pinnedEnergyCollar,WorkSamples.fieldAt]
  rw [eq,Matrix.mul_assoc] at tail
  exact tail

end Hardware

end
end MemoryProofs.GaussianPinnedPulse

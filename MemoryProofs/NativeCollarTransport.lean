import MemoryProofs.NativeOrbitCollar
import MemoryProofs.DecodedProtocol

namespace MemoryProofs.NativeCollarTransport
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalMoments MemoryProofs.PhysicalCNOT MemoryProofs.NativeCNOTWork
open MemoryProofs.PhysicalBank MemoryProofs.NativeDrive
open scoped BigOperators Matrix.L2OpNorm Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 3600000

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The matrix norm used by the swap transport is bounded by the
Hilbert--Schmidt norm furnished by the trace estimate. -/
theorem opnorm_le_sqrt_hs (A : Mat K) : ‖A‖ ≤ Real.sqrt (hs A) := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (hs_nonneg _)]
  rw [PiLp.norm_sq_eq_of_L2]
  unfold hs
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : K => ℂ) x]
  change ‖∑ j, A i j*x j‖^2 ≤ _
  have row : ‖∑ j, A i j*x j‖ ≤ ∑ j, ‖A i j‖*‖x j‖ := by
    simpa only [norm_mul] using (norm_sum_le (s := (univ : Finset K)) (fun j => A i j*x j))
  exact (pow_le_pow_left₀ (norm_nonneg _) row 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => ‖A i j‖) (fun j => ‖x j‖))

variable {I A F C J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J]

def pinBound (u : Params) (p : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt
    (2*PinnedWick.shifted u.v (u.z*u.β*u.g*u.v) ((p*2)*4)))) *
      Real.exp (-(u.h-2*u.c-u.w)*u.M/8)

/-- The mass of the bath-weighted column is measured on the original
Gaussian joint orbit, with the purification coordinate retained. -/
theorem native_carrier_mass_orbit (D : Hardware I A F C J) (μ : F → Measure ℝ)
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
    (physical : Bool) (s : ℝ) (hs₀ : 0 ≤ s) (hsτ : s ≤ u.τ)
    (t₁ t₂ : ℝ) (j : F) (r : ℝ) (p : ℕ) :
    let P := D.finiteChip μ u.β u.τ m k
    let X := if physical then P.U u.τ else P.R s
    let carrier := evolution P.H t₂ * (X * (evolution P.H t₁ * T))
    Real.sqrt (CarrierSwap.mass (PurifiedCollar.vector
      (D.pinnedEnergyCollar μ u m k j r p * carrier))) ≤ pinBound u p := by
  dsimp only
  rw [PurifiedCollar.mass_vector, NativeOrbitCollar.pinned_carrier_mass, PurifiedCollar.density_move,
    PurifiedCollar.density_move, PurifiedCollar.density_move, prepared]
  have orbit := NativeOrbitCollar.native_observable_orbit D μ u m k spec bath hv mass aCode code
    size siteCount fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ hz lb hτ
    η pos one clean physical s hs₀ hsτ t₁ t₂ j r (p*2)
  dsimp only at orbit
  refine (Real.sqrt_le_sqrt ((le_abs_self _).trans orbit)).trans_eq ?_
  rw [pinBound, Real.sqrt_mul (Real.sqrt_nonneg _)]
  congr 1
  rw [show -(u.h-2*u.c-u.w)*u.M/4 =
    (-(u.h-2*u.c-u.w)*u.M/8)+(-(u.h-2*u.c-u.w)*u.M/8) by ring,
    Real.exp_add, ← pow_two, Real.sqrt_sq (Real.exp_pos _).le]

/-- From the native joint Gaussian orbit to the norm of the actual pinned
purification column. At zero pins this is the collar column, and at one
pin it is the field-weighted column. -/
theorem native_carrier_orbit (D : Hardware I A F C J) (μ : F → Measure ℝ)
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
    (physical : Bool) (s : ℝ) (hs₀ : 0 ≤ s) (hsτ : s ≤ u.τ)
    (t₁ t₂ : ℝ) (j : F) (r : ℝ) (p : ℕ) :
    let P := D.finiteChip μ u.β u.τ m k
    let X := if physical then P.U u.τ else P.R s
    let carrier := evolution P.H t₂ * (X * (evolution P.H t₁ * T))
    ‖D.pinnedEnergyCollar μ u m k j r p * carrier‖ ≤ pinBound u p := by
  dsimp only
  refine (opnorm_le_sqrt_hs _).trans ?_
  rw [← PurifiedCollar.mass_vector]
  exact native_carrier_mass_orbit D μ u m k spec bath hv mass aCode code
    size siteCount fieldCount degree spread singleSite ep gp disorder field gamma hT hTβ
    hz lb hτ η pos one clean T prepared physical s hs₀ hsτ t₁ t₂ j r p

/-- Static hold on the joint carrier before the pulse or after the entire
physical CNOT pulse. Both cases use the same prepared chip and bath. -/
theorem native_static_hold_swap (D : Hardware I A F C J) (μ : F → Measure ℝ)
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
    (anchor : F) (afterPulse : Bool) (t₁ t₂ : ℝ) (wait : 0 ≤ t₂) (S : Mat (Space I))
    (contract : ‖TensorDynamics.system (Config F m (k+1)) S‖ ≤ 1)
    (steady : Commute (D.finiteChip μ u.β u.τ m k).free
      (TensorDynamics.system (Config F m (k+1)) S))
    (safe : ∀ l : A ⊕ F,
      TensorDynamics.system (Config F m (k+1)) (D.bareSite l*S-S*D.bareSite l) *
        (1-D.energyCollar u m k)=0) :
    let P := D.finiteChip μ u.β u.τ m k
    let lift := TensorDynamics.system (Config F m (k+1))
    let X := (if afterPulse then P.U u.τ else 1) * (evolution P.H t₁*T)
    let pins : A ⊕ F → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
    let weighted := ∑ l : A ⊕ F, 2*‖lift (D.bareSite l)‖*pinBound u (pins l)
    ‖(evolution P.H t₂*lift S-lift S*evolution P.H t₂)*X‖ ≤ weighted*t₂ := by
  dsimp only
  let P := D.finiteChip μ u.β u.τ m k
  let lift := TensorDynamics.system (S := Space I) (Config F m (k+1))
  let O := fun l => lift (D.bareSite l)
  let B := fun l : A ⊕ F => TensorDynamics.reservoir (Space I)
    (WorkSamples.fieldAt μ u.β m k 0 (NativeGaussianWork.heatLabel l))
  let X := (if afterPulse then P.U u.τ else 1) * (evolution P.H t₁*T)
  let p : A ⊕ F → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  let Q := D.energyCollar u m k
  have actual : P.H=P.free+∑ l, O l*B l := by
    simp only [O, B, lift, TensorDynamics.separated]
    rfl
  have orbit (s : ℝ) (j : F) (r : ℕ) :
      ‖D.pinnedEnergyCollar μ u m k j 0 r*(evolution P.H s*X)‖ ≤ pinBound u r := by
    have ev (H : Mat (Space I × Config F m (k+1))) : evolution H 0=1 := by simp [evolution]
    have zero : P.R 0=1 := by
      rw [DrivenContour.Chip.R,DrivenContour.Chip.D,DrivenContour.Chip.U,ev,ev,
        Matrix.conjTranspose_one,Matrix.one_mul]
    have h := native_carrier_orbit D μ u m k spec bath hv mass aCode code size siteCount fieldCount
      degree spread singleSite ep gp disorder field gamma hT hTβ hz lb hτ η pos one clean
      T prepared afterPulse 0 le_rfl hτ.le t₁ s j 0 r
    change ‖D.pinnedEnergyCollar μ u m k j 0 r *
      (evolution P.H s*((if afterPulse then P.U u.τ else P.R 0)*(evolution P.H t₁*T)))‖ ≤ _ at h
    rw [zero] at h
    exact h
  have eq (l : A ⊕ F) : Q*B l=D.pinnedEnergyCollar μ u m k
      (Sum.elim (fun _ => anchor) id l) 0 (p l) := by
    cases l with
    | inl a => simp [Q,B,p,NativeGaussianWork.heatLabel,WorkSamples.fieldAt,NativeOrbitCollar.pinned_zero]
    | inr j => simp [Q,B,p,NativeGaussianWork.heatLabel,WorkSamples.fieldAt,Hardware.pinnedEnergyCollar]
  change ‖(evolution P.H t₂*lift S-lift S*evolution P.H t₂)*X‖ ≤
    (∑ l, 2*‖O l‖*pinBound u (p l))*t₂
  apply (SwapTransport.hold P.H (D.finiteChip_hermitian μ u.β u.τ m k).eq).move (lift S) X wait
  intro s _
  let Y := evolution P.H s*X
  change ‖(lift S*(DrivenContour.Chip.negI • P.H)-(DrivenContour.Chip.negI • P.H)*lift S)*Y‖ ≤ _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.smul_mul, norm_smul]
  simp only [DrivenContour.Chip.negI, norm_neg, Complex.norm_I, one_mul]
  have loc := DecodedProtocol.local_sum P.free (lift S) Q O B Y contract steady
    (fun l => by simpa only [map_sub, map_mul] using safe l)
    (fun l => (TensorDynamics.independent S _).symm)
  dsimp only at loc
  rw [← actual] at loc
  refine loc.trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← Matrix.mul_assoc, eq]
  exact mul_le_mul_of_nonneg_left (orbit s _ (p l)) (by positivity)

end
end MemoryProofs.NativeCollarTransport

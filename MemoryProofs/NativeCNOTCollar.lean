import MemoryProofs.NativeCNOTWork
import MemoryProofs.JointPetz

namespace MemoryProofs.NativeCNOTWork.Hardware
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.PhysicalMoments
open MemoryProofs.PhysicalCNOT MemoryProofs.CNOT MemoryProofs.NativeCNOTSupport
open MemoryProofs.PhysicalBank MemoryProofs.MomentEstimates
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000

variable {I A F C J : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J]
variable (D : Hardware I A F C J)

omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C] in
private theorem bareSite_norm (l : A ⊕ F) : ‖D.bareSite l‖ = ‖D.site l‖ := by
  change ‖D.Vᴴ*D.site l*D.V‖ = _
  have u := mul_eq_one_comm.mp D.unit
  rw [Sylvester.right_norm u,Sylvester.left_norm (by simpa using u)]

omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C] in
private theorem bareSite_adj (l : A ⊕ F) : (D.bareSite l)ᴴ=D.bareSite l := by
  change (D.Vᴴ*D.site l*D.V)ᴴ=D.Vᴴ*D.site l*D.V
  simp [Matrix.conjTranspose_mul,Matrix.mul_assoc,D.siteHerm]

omit [Fintype A] [Fintype F] [DecidableEq F] in
private theorem check_remote (l : A ⊕ F) (j : C)
    (far : j ∉ NativeSpinRates.incidentChecks D.checkPatch (D.sitePatch l)) :
    Commute (Diagonal.realDiag (D.e j)) (D.bareSite l) := by
  have dis : Disjoint (D.checkPatch j) (D.sitePatch l) := by
    rw [Finset.disjoint_left]
    intro x hj hx
    exact far (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  have co := PacketSupport.disjoint_comm dis (D.checkSupport j) (D.siteSupport l)
  have h : Commute (D.ops j) (D.site l) := by
    apply (chart I).injective
    simpa only [map_mul] using co.eq
  rw [← D.basis]
  exact h.map (pullAlg D.V D.unit)

/-- Restrict the clean moment to the very same physical spin letters used by
the native CNOT chip. A single-site letter touches at most q checks. -/
def cleanModel {ε g : ℝ} (singleSite : ∀ l, (D.sitePatch l).card ≤ 1)
    (drift : ∀ a, ‖D.site (.inl a)‖ ≤ ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ g) :
    CleanHardware.Model (Space I) A F C D.q ε g where
  check j := Diagonal.realDiag (D.e j)
  positive j := Matrix.PosSemidef.diagonal (fun i => by
    change (0:ℂ) ≤ (D.e j i : ℂ)
    exact_mod_cast D.checkLow j i)
  unit j := Diagonal.diag_norm_le _ zero_le_one (fun i => by
    rw [Complex.norm_real,Real.norm_of_nonneg (D.checkLow j i)]
    exact D.checkHigh j i)
  commute j k := by
    unfold Diagonal.realDiag
    show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm (D.e j i : ℂ) (D.e k i : ℂ))
  drift a := D.bareSite (.inl a)
  interaction j := D.bareSite (.inr j)
  driftHerm a := D.bareSite_adj (.inl a)
  fieldHerm j := D.bareSite_adj (.inr j)
  driftSize a := (D.bareSite_norm (.inl a)).trans_le (drift a)
  fieldSize j := (D.bareSite_norm (.inr j)).trans_le (field j)
  driftChecks a := NativeSpinRates.incidentChecks D.checkPatch (D.sitePatch (.inl a))
  fieldChecks j := NativeSpinRates.incidentChecks D.checkPatch (D.sitePatch (.inr j))
  driftWidth a := by
    exact_mod_cast (NativeSpinRates.incident_count D.checkPatch _ D.q D.incidence).trans
      (by simpa using Nat.mul_le_mul_right D.q (singleSite (.inl a)))
  fieldWidth j := by
    exact_mod_cast (NativeSpinRates.incident_count D.checkPatch _ D.q D.incidence).trans
      (by simpa using Nat.mul_le_mul_right D.q (singleSite (.inr j)))
  driftOff a := D.check_remote (.inl a)
  fieldOff j := D.check_remote (.inr j)

omit [DecidableEq C] in
theorem finiteChip_exhaustion (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ) :
    (D.finiteChip μ β τ m k).H =
      GibbsExhaustion.joint D.spinHamiltonian (fun j : F => D.bareSite (.inr j)) μ β m (k+1) := by
  rw [D.finiteChip_joint]
  rfl

/-- Exact clean-input Petz moment for a prepared spin density on the native
joint chip, with the same finite free reservoir in both factors. -/
theorem native_clean_moment (μ : F → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] (u : Params)
    (bath : ReverseWords.Bath μ u.β u.vβ) (hv : 0 ≤ u.v)
    (mass : ∀ j, (μ j).real Set.univ ≤ u.v) (gp : 0 ≤ u.g) (anchor : F) (m k : ℕ)
    (size : u.M=2*Fintype.card I) (disorderCount : Fintype.card A=u.M)
    (fieldCount : Fintype.card F=3*u.M) (degree : u.q=D.q)
    (singleSite : ∀ l, (D.sitePatch l).card ≤ 1)
    (disorder : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g)
    (η : Mat (Space I)) (pos : η.PosSemidef) (one : η.trace.re=1)
    (clean : η*(∑ j, Diagonal.realDiag (D.e j))=0) :
    let P := D.finiteChip μ u.β u.τ m k
    let σ := Gibbs.equilibrium P.H u.β (ProtocolMoments.partition P u.β)
    Thermal.expect ((CleanPetz.prepared (J := F) η u.β m (k+1))^2) σ⁻¹ ≤
      Real.exp (u.M*u.c) := by
  let Q := D.cleanModel singleSite disorder field
  have h := (JointPetz.any_density Q μ bath hv mass gp anchor
    ((spin_dimension (I := I)).trans (congrArg (fun n : ℕ => 2^n) (size.symm.trans disorderCount.symm)))
    (fieldCount.trans (congrArg (fun n : ℕ => 3*n) disorderCount.symm)) η pos one clean).finite m k
  change CleanPetz.moment D.spinHamiltonian η (fun j : F => D.bareSite (.inr j)) μ u.β m (k+1) ≤ _ at h
  unfold CleanPetz.moment at h
  dsimp only [ProtocolMoments.partition]
  rw [D.finiteChip_exhaustion]
  rw [disorderCount] at h
  simpa only [Params.c,Params.A₀,degree,mul_comm u.β (D.q:ℝ)] using h


omit [Fintype F] [DecidableEq F] [DecidableEq C] in
theorem spinHamiltonian_hermitian : D.spinHamiltonian.IsHermitian := by
  have h (j : C) : (Diagonal.realDiag (D.e j)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => by
      change (0:ℂ) ≤ (D.e j i : ℂ)
      exact_mod_cast D.checkLow j i)
  classical
  have e := (ReverseLocality.sum_positive _ h univ).isHermitian
  unfold spinHamiltonian
  change (_ + _)ᴴ = _
  rw [Matrix.conjTranspose_add,e.eq,Matrix.conjTranspose_sum]
  simp only [D.bareSite_adj]

/-- Reference bath partition in the shifted spin energy convention. Choosing
a ground eigenvector gives exactly the shift of the long Gibbs strip. -/
def shiftedBathZ (β : ℝ) (m k : ℕ) (a : Space I) :=
  WorkNormalization.freeZ (PhysicalBank.energy (J := F) m (k+1)) β /
    Real.exp (β*D.spinHamiltonian_hermitian.eigenvalues a)

omit [DecidableEq C] in
theorem shiftedBathZ_pos (β : ℝ) (m k : ℕ) (a : Space I) :
    0 < D.shiftedBathZ β m k a :=
  div_pos (WorkNormalization.free_pos _ _) (Real.exp_pos _)

omit [DecidableEq C] in
/-- The centered finite-cutoff fields have no diagonal thermal trial cost,
including after diagonalizing the disordered spin. -/
theorem native_shifted_partition (μ : F → Measure ℝ) {β τ : ℝ} (m k : ℕ)
    (a : Space I) (hb : 0 ≤ β) :
    1 ≤ ProtocolMoments.partition (D.finiteChip μ β τ m k) β / D.shiftedBathZ β m k a := by
  let E := PhysicalBank.energy (J := F) m (k+1)
  let A₀ (j : F) := D.bareSite (.inr j)
  let F₀ (j : F) := PhysicalBank.insertion μ β m (k+1) j 0
  have hh := D.finiteChip_hermitian μ β τ m k
  rw [D.finiteChip_joint] at hh
  have h := WorkNormalization.shifted_lower D.spinHamiltonian D.spinHamiltonian_hermitian
    E A₀ F₀ hh a (l := 0) hb (by
      dsimp only
      exact (WorkNormalization.centered_row _ _ _ _ a
        (fun j b => PhysicalBank.centered μ β m (k+1) j 0 b)).le)
  unfold ProtocolMoments.partition shiftedBathZ
  rw [D.finiteChip_joint]
  rw [div_div_eq_mul_div,mul_comm]
  simpa only [neg_mul,mul_zero,neg_zero,Real.exp_zero,mul_div_assoc,E,A₀,F₀] using h

omit [Fintype A] [DecidableEq C] in
/-- The physical collar measures the bare check energy on the chip and
acts as the identity on the reservoir. -/
def energyCollar (u : Params) (m k : ℕ) : Mat (Space I × Config F m (k+1)) :=
  Diagonal.realDiag fun x => if u.b*u.M ≤ (∑ j, D.e j x.1) then 1 else 0

omit [Fintype A] [DecidableEq C] in
theorem energyCollar_projector (u : Params) (m k : ℕ) :
    (D.energyCollar u m k)ᴴ=D.energyCollar u m k ∧
      (D.energyCollar u m k)^2=D.energyCollar u m k := by
  let f (x : Space I × Config F m (k+1)) := if u.b*u.M ≤ (∑ j, D.e j x.1) then (1:ℝ) else 0
  have hp : (Diagonal.realDiag f).PosSemidef := Matrix.PosSemidef.diagonal (fun i => by
    change (0:ℂ) ≤ (f i:ℂ)
    unfold f
    split <;> simp)
  refine ⟨hp.isHermitian.eq,?_⟩
  change (Diagonal.realDiag f)^2=Diagonal.realDiag f
  rw [pow_two,Diagonal.realDiag,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  unfold f
  split <;> simp

section Collar
variable (μ : F → Measure ℝ) (u : Params) (m k : ℕ) (a₀ : Space I)

/-- Short and long coefficients of one physical strip with p pinned fields,
normalized by the shifted free partition. -/
structure StripBounds (O : Mat (Space I × Config F m (k+1))) (p : ℕ)
    (ht : 0 ≤ u.T) (hb : u.T ≤ u.β) : Prop where
  short : ∀ i n, ‖ProtocolMoments.lowOrders (D.finiteChip μ u.β u.τ m k) u
    O ht hb (D.shiftedBathZ u.β m k a₀) i n‖ ≤
      ((2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε)*Real.exp (-u.M*(u.T*u.b/2)))*
        envelope u.M u.v (u.M*u.T*u.ε) (u.β*u.g) p i n
  long : ∀ i n, ‖ProtocolMoments.highOrders (D.finiteChip μ u.β u.τ m k) u
    O ht hb (D.shiftedBathZ u.β m k a₀) i n‖ ≤
      ((2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε))*
        envelope u.M u.v (u.M*u.T*u.ε) (u.β*u.g) p i n

omit [DecidableEq C] in
private theorem native_strip_expect (O : Mat (Space I × Config F m (k+1))) (p : ℕ)
    (ht : 0 ≤ u.T) (hb : u.T ≤ u.β) (hz : 1 ≤ u.z) (hv : 0 ≤ u.v)
    (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g) (lb : 0 ≤ u.Lb)
    (strip : D.StripBounds μ u m k a₀ O p ht hb) :
    let P := D.finiteChip μ u.β u.τ m k
    Thermal.expect (Gibbs.equilibrium P.H u.β (ProtocolMoments.partition P u.β)) O ≤
      2*PinnedWick.shifted u.v (u.z*u.β*u.g*u.v) p*Real.exp (-u.h*u.M) := by
  have β₀ := ht.trans hb
  have lower : Real.exp (-u.M*u.Lb) ≤ _ :=
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) lb)).trans
      (D.native_shifted_partition μ (τ := u.τ) m k a₀ β₀)
  exact ProtocolMoments.pinned (D.finiteChip μ u.β u.τ m k) u O p
    (D.shiftedBathZ_pos u.β m k a₀) (D.finite_partition_pos μ u.β u.τ m k a₀)
    ht hb hz hv (by positivity) (mul_nonneg β₀ gp) lower strip.short strip.long

omit [Fintype A] [DecidableEq C] in
def pinnedEnergyCollar (j : F) (r : ℝ) (p : ℕ) : Mat (Space I × Config F m (k+1)) :=
  D.energyCollar u m k *
    TensorDynamics.reservoir (Space I) (PhysicalBank.insertion μ u.β m (k+1) j (Complex.I*r))^p

omit [DecidableEq C] in
/-- The pinned estimate uses the actual real-time field on the original
reservoir. In particular the same statement takes four or eight pins. -/
theorem native_pinned_collar (j : F) (r : ℝ) (p : ℕ)
    (ht : 0 ≤ u.T) (hb : u.T ≤ u.β) (hz : 1 ≤ u.z) (hv : 0 ≤ u.v)
    (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g) (lb : 0 ≤ u.Lb)
    (strip : D.StripBounds μ u m k a₀ (D.pinnedEnergyCollar μ u m k j r p) p ht hb) :
    let P := D.finiteChip μ u.β u.τ m k
    Thermal.expect (Gibbs.equilibrium P.H u.β (ProtocolMoments.partition P u.β))
      (D.pinnedEnergyCollar μ u m k j r p) ≤
      2*PinnedWick.shifted u.v (u.z*u.β*u.g*u.v) p*Real.exp (-u.h*u.M) :=
  D.native_strip_expect μ u m k a₀ _ p ht hb hz hv ep gp lb strip

omit [DecidableEq C] in
theorem native_equilibrium_collar (ht : 0 ≤ u.T) (hb : u.T ≤ u.β) (hz : 1 ≤ u.z) (hv : 0 ≤ u.v)
    (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g) (lb : 0 ≤ u.Lb)
    (strip : D.StripBounds μ u m k a₀ (D.energyCollar u m k) 0 ht hb) :
    let P := D.finiteChip μ u.β u.τ m k
    Thermal.expect (Gibbs.equilibrium P.H u.β (ProtocolMoments.partition P u.β))
      (D.energyCollar u m k) ≤ 2*Real.exp (-u.h*u.M) := by
  simpa only [PinnedWick.shifted,mul_one] using
    D.native_strip_expect μ u m k a₀ _ 0 ht hb hz hv ep gp lb strip

end Collar

/-- The clean preparation, native CNOT work cost and equilibrium collar
are taken on one joint Hamiltonian through both holds. The two strip
coefficient bounds remain the analytic input to the equilibrium estimate. -/
theorem native_prepared_two_hold (μ : F → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] (u : Params)
    (spec : PulseBath.Spectrum μ u.β u.v₂) (bath : ReverseWords.Bath μ u.β u.vβ)
    (hv : 0 ≤ u.v) (mass : ∀ j, (μ j).real Set.univ ≤ u.v) (anchor : F) (m k : ℕ)
    (size : u.M=2*Fintype.card I) (disorderCount : Fintype.card A=u.M)
    (fieldCount : Fintype.card F=3*u.M) (degree : u.q=D.q) (spread : u.d₀=2*D.width)
    (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g) (lb : 0 ≤ u.Lb)
    (singleSite : ∀ l, (D.sitePatch l).card ≤ 1)
    (disorder : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g)
    (hτ : 0 < u.τ) (phys : Bool) {t : ℝ} (ht : 0 ≤ t) (hEnd : t ≤ u.τ)
    (finish : phys=true → t=u.τ) (a : Space I) (ground : (∑ j, D.e j a)=0)
    (η : Mat (Space I)) (pos : η.PosSemidef) (one : η.trace.re=1)
    (clean : η*(∑ j, Diagonal.realDiag (D.e j))=0)
    (a₀ : Space I) (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β) (hz : 1 ≤ u.z)
    (strip : D.StripBounds μ u m k a₀ (D.energyCollar u m k) 0 hT hTβ) {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) :
    let P := D.finiteChip μ u.β u.τ m k
    let K := CleanPetz.prepared (J := F) η u.β m (k+1)
    Thermal.expect (Thermal.push (Gibbs.evolution P.H t₂)
      (Thermal.push (P.X phys t) (Thermal.push (Gibbs.evolution P.H t₁) K)))
      (D.energyCollar u m k) ≤ Real.sqrt (Real.sqrt 2)*Real.exp (-2*((u.h-2*u.c-u.w)/8)*u.M) := by
  obtain ⟨hq,hp⟩ := D.energyCollar_projector u m k
  exact D.native_two_hold_collar μ u spec anchor m k size disorderCount fieldCount degree spread ep gp lb
    disorder field hτ phys ht hEnd finish a ground _ _
    (CleanPetz.prepared_hermitian η pos.isHermitian u.β m (k+1)).eq hq hp
    (D.native_clean_moment μ u bath hv mass gp anchor m k size disorderCount fieldCount degree singleSite
      disorder field η pos one clean)
    (D.native_equilibrium_collar μ u m k a₀ hT hTβ hz hv ep gp lb strip) h₁ h₂

end
end MemoryProofs.NativeCNOTWork.Hardware

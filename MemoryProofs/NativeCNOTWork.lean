import MemoryProofs.NativeCNOTSupport
import MemoryProofs.WorkNormalization

namespace MemoryProofs.NativeCNOTWork
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.CNOT
open MemoryProofs.PhysicalCNOT MemoryProofs.NativeCNOTSupport MemoryProofs.PhysicalBank
open MemoryProofs.DrivenContour MemoryProofs.NativeGaussianWork MemoryProofs.NativeWorkSum
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option maxHeartbeats 1800000

variable {I A F C J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J]

/-- Matching CSS checks and physical site operators, specified in both
the computational basis and a joint check eigenbasis. -/
structure Hardware (I A F C J : Type*) [Fintype I] [DecidableEq I] [Fintype C] [Fintype J] where
  rows : J → Seed I
  css : ∀ i j, Orth (rows i) (rows j)
  V : Mat (Space I)
  unit : Vᴴ*V=1
  ops : C → Mat (Space I)
  e : C → Space I → ℝ
  basis : ∀ j, pullAlg V unit (ops j) = Diagonal.realDiag (e j)
  total : pullAlg V unit (energyMatrix rows) = Diagonal.realDiag (∑ j, e j)
  checkLow : ∀ j i, 0 ≤ e j i
  checkHigh : ∀ j i, e j i ≤ 1
  site : A ⊕ F → Mat (Space I)
  siteHerm : ∀ l, (site l)ᴴ=site l
  checkPatch : C → Finset (Bool × I)
  sitePatch : A ⊕ F → Finset (Bool × I)
  checkSupport : ∀ j, chart I (ops j) ∈ PacketSupport.algebra Bit (checkPatch j)
  siteSupport : ∀ l, chart I (site l) ∈ PacketSupport.algebra Bit (sitePatch l)
  checkNonempty : ∀ j, (checkPatch j).Nonempty
  q : ℕ
  width : ℕ
  incidence : ∀ i, (NativeSpinRates.siteChecks checkPatch i).card ≤ q
  checkWidth : ∀ j, (checkPatch j).card ≤ width
  siteWidth : ∀ l, (sitePatch l).card ≤ width

namespace Hardware
variable (D : Hardware I A F C J)

def drive (τ : ℝ) := pullAlg D.V D.unit (NativeDrive.control I τ)

def bareSite (l : A ⊕ F) := pullAlg D.V D.unit (D.site l)

def finiteChip (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ) :=
  chip μ β m k (D.drive τ) (fun j => Diagonal.realDiag (D.e j)) D.bareSite

theorem spin_dimension : Fintype.card (Space I) = 2^(2*Fintype.card I) := by
  simp [Space,Bits,Fintype.card_prod,Fintype.card_fun,ZMod.card,two_mul,pow_add]

omit [Fintype A] [Fintype F] [DecidableEq F] in
theorem check_count : Fintype.card C ≤ (2*Fintype.card I)*D.q := by
  simpa [Fintype.card_prod,Fintype.card_bool] using
    NativeSpinRates.nonempty_check_count D.checkPatch D.q D.incidence D.checkNonempty

private theorem free_trace (β : ℝ) (m k : ℕ) :
    (BranchExpansion.heat (PhysicalBank.free F m (k+1)) (-(β:ℂ))).trace =
      (WorkNormalization.freeZ (PhysicalBank.energy (J := F) m (k+1)) β : ℂ) := by
  unfold PhysicalBank.free
  rw [BoxOscillator.diagonal_heat,Matrix.trace_diagonal]
  unfold WorkNormalization.freeZ
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_exp]

omit [Fintype A] [Fintype F] [Fintype C] [DecidableEq C] in
private theorem wick_nonnegative (v : ℝ) (hv : 0 ≤ v) (hist : Chip.Quad (A ⊕ F) C) :
    0 ≤ wickWeight v hist := by
  unfold wickWeight
  apply ReservoirSeries.positive_word
  intro a b
  unfold Wick.equalLabel
  split_ifs <;> simp_all

omit [Fintype A] [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C] in
private theorem weights_nonnegative (δ : A → ℝ) (q : C → ℝ) (g : ℝ)
    (dp : ∀ a, 0 ≤ δ a) (qp : ∀ j, 0 ≤ q j) (gp : 0 ≤ g) (hist : Chip.Quad (A ⊕ F) C) :
    0 ≤ wordWeight (Sum.elim δ (fun _ => g)) (Sum.elim q (Sum.elim δ (fun _ => g))) hist := by
  have h (l : A ⊕ F) : 0 ≤ Sum.elim δ (fun _ => g) l := by
    cases l with
    | inl a => exact dp a
    | inr b => exact gp
  have h' (l : C ⊕ (A ⊕ F)) : 0 ≤ Sum.elim q (Sum.elim δ (fun _ => g)) l := by
    cases l with
    | inl j => exact qp j
    | inr l => exact h l
  unfold wordWeight weights
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (prod_nonneg (fun _ _ => h _)) (prod_nonneg (fun _ _ => h' _)))
      (prod_nonneg (fun _ _ => h _)))
    (prod_nonneg (fun _ _ => h' _))

omit [Fintype A] in
/-- The actual CNOT spin sample and the exact finite-box bath share the
same history. Use its own free partition and its full Wick word. -/
theorem actual_samples
    (μ : F → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] {β v ε g τ : ℝ}
    (spec : PulseBath.Spectrum μ β v) (anchor : F) (m k : ℕ)
    (disorder : ∀ i, ‖D.site (.inl i)‖ ≤ ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ g)
    (hτ : 0 < τ) (phys : Bool) (t : ℝ) (finish : phys=true → t=τ)
    (hist : Chip.Quad (A ⊕ F) C)
    (a : Fin hist.1.1.1.1 → ℝ) (b : Fin hist.1.1.2.1 → ℝ)
    (c : Fin hist.1.2.1 → ℝ) (z : Fin hist.2.1 → ℝ)
    (ha : OrderedIntegrals.Ordered (2*β) a) (hc : OrderedIntegrals.Ordered β c) :
    let x := Real.exp (2*β*(2*D.width*D.q : ℕ))
    let B := WorkNormalization.freeZ (PhysicalBank.energy (J := F) m (k+1)) β
    ‖sample (D.finiteChip μ β τ m k) phys β t hist a b c z‖ ≤
      B*((Fintype.card (Space I):ℝ)*(wordWeight
        (Sum.elim (fun _ : A => x*ε) (fun _ : F => x*g))
        (Sum.elim (fun _ : C => x) (Sum.elim (fun _ : A => x*ε) (fun _ : F => x*g))) hist * wickWeight v hist)) := by
  dsimp only
  let x := Real.exp (2*β*(2*D.width*D.q : ℕ))
  let caps : A ⊕ F → ℝ := Sum.elim (fun _ => ε) (fun _ => g)
  have hc₀ (l : A ⊕ F) : ‖D.site l‖ ≤ caps l := by
    cases l with
    | inl i => exact disorder i
    | inr j => exact field j
  have localHeat (l : A ⊕ F) := bare_letter_local D.V D.unit D.ops D.checkPatch D.e D.basis
    D.checkSupport D.checkLow D.checkHigh (D.sitePatch l) (D.site l) (D.siteSupport l)
    D.q D.width D.incidence (D.siteWidth l)
  have spin := spin_sample_native_cnot D.rows D.css D.V D.unit D.ops D.checkPatch D.e D.basis D.total
    D.checkSupport D.checkLow D.checkHigh D.site D.sitePatch D.siteSupport D.q D.width D.incidence
    D.checkWidth D.siteWidth caps hc₀ localHeat hτ spec.beta.le phys t finish hist a b c z ha hc
  have heatRate : (fun l => x*caps l) = Sum.elim (fun _ : A => x*ε) (fun _ : F => x*g) := by
    funext l; cases l <;> rfl
  have realRate : (fun l => x*Sum.elim (fun _ : C => 1) caps l) =
      Sum.elim (fun _ : C => x) (Sum.elim (fun _ : A => x*ε) (fun _ : F => x*g)) := by
    funext l
    rcases l with j|(i|j) <;> simp [caps]
  dsimp only at spin
  rw [heatRate,realRate] at spin
  have bnd := bound_sample μ spec anchor m k (D.drive τ) (fun j => Diagonal.realDiag (D.e j))
      D.bareSite phys hist a b c z ha hc _ spin
  rw [free_trace (F := F),norm_div,Complex.norm_real,
    Real.norm_of_nonneg (WorkNormalization.free_pos _ _).le] at bnd
  have h := (div_le_iff₀ (WorkNormalization.free_pos _ _)).mp bnd
  exact h.trans_eq (by ring)

open MemoryProofs.BranchExpansion

private theorem adj_diag {B : Type*} [DecidableEq B] (e : B → ℝ) :
    (Diagonal.realDiag e)ᴴ = Diagonal.realDiag e := by
  ext i j
  by_cases h : i=j
  · subst j
    simpa only [Diagonal.realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq] using Complex.conj_ofReal (e i)
  · simp [Diagonal.realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,Ne.symm h]

omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C] in
theorem drive_hermitian (τ : ℝ) : (D.drive τ)ᴴ = D.drive τ := by
  change (D.Vᴴ*NativeDrive.control I τ*D.V)ᴴ=_
  simp [drive,pullAlg,Matrix.conjTranspose_mul,Matrix.mul_assoc,NativeDrive.control_herm]

omit [Fintype A] [Fintype F] [DecidableEq F] [DecidableEq C] in
private theorem site_hermitian (j : A ⊕ F) : (D.bareSite j)ᴴ = D.bareSite j := by
  change (D.Vᴴ*D.site j*D.V)ᴴ=_
  simp [bareSite,pullAlg,Matrix.conjTranspose_mul,Matrix.mul_assoc,D.siteHerm]

def spinHamiltonian := (∑ j, Diagonal.realDiag (D.e j))+∑ a : A, D.bareSite (.inl a)

omit [DecidableEq C] in
theorem finiteChip_joint (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ) :
    (D.finiteChip μ β τ m k).H =
      SpinPartition.joint D.spinHamiltonian (PhysicalBank.energy m (k+1))
        (fun j : F => D.bareSite (.inr j)) (fun j => PhysicalBank.insertion μ β m (k+1) j 0) := by
  unfold finiteChip NativeGaussianWork.chip SpinPartition.joint spinHamiltonian
  simp only [TensorDynamics.chip,Chip.H,Chip.free,Chip.bare,Fintype.sum_sum_type,
    WorkSamples.fieldAt,NativeGaussianWork.heatLabel,Sum.elim_inl,Sum.elim_inr,PhysicalBank.free,map_add,map_sum]
  simp only [TensorDynamics.system,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
  abel

omit [DecidableEq C] in
theorem finiteChip_hermitian (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ) :
    (D.finiteChip μ β τ m k).H.IsHermitian := by
  rw [D.finiteChip_joint]
  apply SpinPartition.joint_hermitian
  · simp [spinHamiltonian,Matrix.conjTranspose_add,Matrix.conjTranspose_sum,adj_diag,D.site_hermitian]
  · intro j; exact D.site_hermitian _
  · intro j; exact PhysicalBank.bare_hermitian μ β m (k+1) j

omit [Fintype A] [DecidableEq C] in
theorem finiteChip_drive_hermitian (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ) :
    (D.finiteChip μ β τ m k).driveFreeᴴ=(D.finiteChip μ β τ m k).driveFree := by
  unfold finiteChip NativeGaussianWork.chip TensorDynamics.chip Chip.driveFree
  simp only [TensorDynamics.system,TensorDynamics.reservoir,AlgHom.coe_mk,RingHom.coe_mk,
    MonoidHom.coe_mk,OneHom.coe_mk,Matrix.conjTranspose_add,CarrierSwap.adj_tensor,Matrix.conjTranspose_one,
    D.drive_hermitian,PhysicalBank.free,adj_diag]

omit [DecidableEq C] in
theorem finiteChip_total_hermitian (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ) :
    ((D.finiteChip μ β τ m k).H+(D.finiteChip μ β τ m k).control)ᴴ =
      (D.finiteChip μ β τ m k).H+(D.finiteChip μ β τ m k).control := by
  have hH := D.finiteChip_hermitian μ β τ m k
  have hc : (D.finiteChip μ β τ m k).controlᴴ=(D.finiteChip μ β τ m k).control := by
    change (D.drive τ ⊗ₖ (1:Mat (Config F m (k+1))))ᴴ = _
    simp only [CarrierSwap.adj_tensor,Matrix.conjTranspose_one,D.drive_hermitian]
    rfl
  rw [Matrix.conjTranspose_add,hH.eq,hc]

omit [DecidableEq C] in
/-- The product trial state is an actual code-basis vector tensored
with each free bath number vector. All linear field terms have zero
diagonal, including the highest retained occupation. -/
theorem clean_trial_cost (μ : F → Measure ℝ) {β ε τ : ℝ} (m k : ℕ)
    (hb : 0 ≤ β) (disorder : ∀ i, ‖D.site (.inl i)‖ ≤ ε)
    (a : Space I) (ground : (∑ j, D.e j a)=0) :
    β*(∑ b, WorkNormalization.prob (PhysicalBank.energy m (k+1)) β b *
      (((D.finiteChip μ β τ m k).H (a,b) (a,b)).re-PhysicalBank.energy m (k+1) b)) ≤
      β*(Fintype.card A*ε) := by
  rw [D.finiteChip_joint,WorkNormalization.joint_shift]
  rw [WorkNormalization.centered_row _ _ _ _ a (fun j b => PhysicalBank.centered μ β m (k+1) j 0 b),add_zero]
  apply mul_le_mul_of_nonneg_left _ hb
  have zero : (∑ j, Diagonal.realDiag (D.e j)) a a = 0 := by
    simp only [Matrix.sum_apply,Diagonal.realDiag,Matrix.diagonal_apply_eq,←Complex.ofReal_sum,
      ground,Complex.ofReal_zero]
  apply WorkNormalization.code_diagonal _ (fun i : A => D.bareSite (.inl i)) a zero
  intro i
  change ‖pullAlg D.V D.unit (D.site (.inl i))‖ ≤ _
  have h : ‖pullAlg D.V D.unit (D.site (.inl i))‖ = ‖D.site (.inl i)‖ := by
    change ‖D.Vᴴ*D.site (.inl i)*D.V‖=_
    have hu := mul_eq_one_comm.mp D.unit
    rw [Sylvester.right_norm hu,Sylvester.left_norm (by simpa using hu)]
  rw [h]
  exact disorder i

section Work
open MemoryProofs.PhysicalMoments MemoryProofs.MomentEstimates

/-- Product of the physical scalar and field activities, summed through
the existing Wick and ordered-volume count. -/
theorem native_orders (μ : F → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] (u : Params)
    (spec : PulseBath.Spectrum μ u.β u.v₂) (anchor : F) (m k : ℕ)
    (size : u.M=2*Fintype.card I) (disorderCount : Fintype.card A=u.M)
    (fieldCount : Fintype.card F=3*u.M) (degree : u.q=D.q) (spread : u.d₀=2*D.width)
    (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g)
    (disorder : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g)
    (hτ : 0 < u.τ) (phys : Bool) {t : ℝ} (ht : 0 ≤ t) (hEnd : t ≤ u.τ)
    (finish : phys=true → t=u.τ) :
    ∀ k' n',
      ‖((D.finiteChip μ u.β u.τ m k).workExpansion (D.finiteChip_drive_hermitian μ u.β u.τ m k)
          phys u.β t spec.beta.le ht).byOrder (Chip.workDegree ProtocolMoments.isField)
          (WorkNormalization.freeZ (PhysicalBank.energy (J := F) m (k+1)) u.β) k' n'‖ ≤
        (2:ℝ)^u.M*envelope u.M u.v₂ (u.M*u.A*(u.L*u.ε+2*u.q*u.τ)) (u.g*u.A*u.L) 0 k' n' := by
  let x := u.A
  let δ (_ : A) := x*u.ε
  let q (_ : C) := x
  let g := x*u.g
  have hp : 0 ≤ x := (Real.exp_pos _).le
  have dp : ∀ a, 0 ≤ δ a := fun _ => mul_nonneg hp ep
  have qp : ∀ i, 0 ≤ q i := fun _ => hp
  have hg : 0 ≤ g := mul_nonneg hp gp
  have hC : (Fintype.card C:ℝ) ≤ u.M*u.q := by
    rw [size,degree]
    exact_mod_cast D.check_count
  have sums : 3*u.β*(∑ a, δ a)+2*u.τ*((∑ i, q i)+∑ a, δ a) ≤ u.M*u.A*(u.L*u.ε+2*u.q*u.τ) := by
    simp only [δ,q,sum_const,card_univ,nsmul_eq_mul,disorderCount]
    calc
      _ ≤ 3*u.β*(u.M*(x*u.ε))+2*u.τ*((u.M*u.q)*x+u.M*(x*u.ε)) := by
        exact add_le_add_left
          (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hC hp) _)
            (by positivity)) _
      _ = _ := by unfold x Params.L; ring
  have fieldSum : (3*u.β+2*u.τ)*g ≤ u.g*u.A*u.L := by
    apply le_of_eq
    unfold g x Params.L
    ring
  have specRate : Real.exp (2*u.β*(2*D.width*D.q : ℕ)) = x := by
    unfold x Params.A
    rw [degree,spread,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    ring
  apply NativeContourWeight.extensive_from_samples (D.finiteChip μ u.β u.τ m k) u
    (D.finiteChip_drive_hermitian μ u.β u.τ m k) phys spec.beta.le ht (WorkNormalization.free_pos _ _) hEnd
    δ q g dp qp hg spec.variance fieldCount sums fieldSum
  · intro hist
    exact mul_nonneg (weights_nonnegative δ q g dp qp hg hist) (wick_nonnegative _ spec.variance hist)
  · intro hist a b c d ha _ hc _
    have h := D.actual_samples μ spec anchor m k disorder field hτ phys t finish hist a b c d ha hc
    dsimp only at h
    rw [specRate,spin_dimension,←size] at h
    exact_mod_cast h

/-- The S9 finite-box Gaussian work moment for the actual CNOT pulse, with
the clean Gibbs trial row supplied by the same finite chip and bath. -/
theorem native_work_moment (μ : F → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] (u : Params)
    (spec : PulseBath.Spectrum μ u.β u.v₂) (anchor : F) (m k : ℕ)
    (size : u.M=2*Fintype.card I) (disorderCount : Fintype.card A=u.M)
    (fieldCount : Fintype.card F=3*u.M) (degree : u.q=D.q) (spread : u.d₀=2*D.width)
    (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g) (lb : 0 ≤ u.Lb)
    (disorder : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g)
    (hτ : 0 < u.τ) (phys : Bool) {t : ℝ} (ht : 0 ≤ t) (hEnd : t ≤ u.τ)
    (finish : phys=true → t=u.τ) (a : Space I) (ground : (∑ j, D.e j a)=0) :
    let P := D.finiteChip μ u.β u.τ m k
    let σ := Gibbs.equilibrium P.H u.β (ProtocolMoments.partition P u.β)
    Thermal.expect ((Thermal.push (P.X phys t) σ)^2) σ⁻¹ ≤ Real.exp (u.M*u.w) := by
  let P := D.finiteChip μ u.β u.τ m k
  let E := PhysicalBank.energy (J := F) m (k+1)
  let trial : Config F m (k+1) ↪ Space I × Config F m (k+1) :=
    ⟨fun b => (a,b),fun _ _ h => congrArg Prod.snd h⟩
  apply WorkNormalization.pulse P u (D.finiteChip_hermitian μ u.β u.τ m k)
    (D.finiteChip_drive_hermitian μ u.β u.τ m k) (D.finiteChip_total_hermitian μ u.β u.τ m k)
    phys spec.beta.le ht trial E
  · have cost := D.clean_trial_cost μ (τ := u.τ) m k spec.beta.le disorder a ground
    rw [disorderCount] at cost
    refine cost.trans ?_
    rw [mul_add]
    exact (le_of_eq (by ring : u.β*((u.M:ℝ)*u.ε)=u.M*(u.β*u.ε))).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) lb))
  · exact D.native_orders μ u spec anchor m k size disorderCount fieldCount degree spread ep gp
      disorder field hτ phys ht hEnd finish

omit [DecidableEq C] in
theorem finiteChip_X_unitary (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ) (phys : Bool) (t : ℝ) :
    (D.finiteChip μ β τ m k).X phys t * ((D.finiteChip μ β τ m k).X phys t)ᴴ=1 := by
  let P := D.finiteChip μ β τ m k
  have hd := D.finiteChip_drive_hermitian μ β τ m k
  have hh := D.finiteChip_total_hermitian μ β τ m k
  have dunit : P.D t*(P.D t)ᴴ=1 := Gibbs.evolution_unitary _ hd t
  have uunit : P.U t*(P.U t)ᴴ=1 := Gibbs.evolution_unitary _ hh t
  change P.X phys t * (P.X phys t)ᴴ = _
  cases phys with
  | false =>
    rw [Chip.moving_X]
    unfold Chip.R
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (P.U t),uunit,Matrix.one_mul,Matrix.mul_eq_one_comm.mp dunit]
  | true =>
    rw [Chip.physical_X P hd]
    exact uunit

omit [DecidableEq C] in
theorem finite_partition_pos (μ : F → Measure ℝ) (β τ : ℝ) (m k : ℕ) (a : Space I) :
    0 < ProtocolMoments.partition (D.finiteChip μ β τ m k) β := by
  let E := PhysicalBank.energy (J := F) m (k+1)
  let trial : Config F m (k+1) ↪ Space I × Config F m (k+1) :=
    ⟨fun b => (a,b),fun _ _ h => congrArg Prod.snd h⟩
  have low := WorkNormalization.thermal_trial (D.finiteChip μ β τ m k).H
    (D.finiteChip_hermitian μ β τ m k) trial E β
  exact (div_pos_iff_of_pos_right (WorkNormalization.free_pos E β)).mp
    ((Real.exp_pos _).trans_le low)

/-- The physical Gaussian work estimate supplies the pulse input to the
two-hold collar on the same joint state. The clean-input and equilibrium
collar bounds retain their original meanings. -/
theorem native_two_hold_collar (μ : F → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] (u : Params)
    (spec : PulseBath.Spectrum μ u.β u.v₂) (anchor : F) (m k : ℕ)
    (size : u.M=2*Fintype.card I) (disorderCount : Fintype.card A=u.M)
    (fieldCount : Fintype.card F=3*u.M) (degree : u.q=D.q) (spread : u.d₀=2*D.width)
    (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g) (lb : 0 ≤ u.Lb)
    (disorder : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g)
    (hτ : 0 < u.τ) (phys : Bool) {t : ℝ} (ht : 0 ≤ t) (hEnd : t ≤ u.τ)
    (finish : phys=true → t=u.τ) (a : Space I) (ground : (∑ j, D.e j a)=0)
    (K Q : Mat (Space I × Config F m (k+1))) (hermK : Kᴴ=K) (hermQ : Qᴴ=Q) (proj : Q^2=Q)
    (clean : let P := D.finiteChip μ u.β u.τ m k
      let σ := Gibbs.equilibrium P.H u.β (ProtocolMoments.partition P u.β)
      Thermal.expect (K^2) σ⁻¹ ≤ Real.exp (u.M*u.c))
    (tail : let P := D.finiteChip μ u.β u.τ m k
      let σ := Gibbs.equilibrium P.H u.β (ProtocolMoments.partition P u.β)
      Thermal.expect σ Q ≤ 2*Real.exp (-u.h*u.M))
    {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) :
    let P := D.finiteChip μ u.β u.τ m k
    Thermal.expect (Thermal.push (Gibbs.evolution P.H t₂)
      (Thermal.push (P.X phys t) (Thermal.push (Gibbs.evolution P.H t₁) K))) Q ≤
      Real.sqrt (Real.sqrt 2)*Real.exp (-2*((u.h-2*u.c-u.w)/8)*u.M) := by
  let P := D.finiteChip μ u.β u.τ m k
  exact Gibbs.exact_collar P.H K (P.X phys t) Q (D.finiteChip_hermitian μ u.β u.τ m k).eq
    hermK (D.finiteChip_X_unitary μ u.β u.τ m k phys t) hermQ proj u.β
    (ProtocolMoments.partition P u.β) (D.finite_partition_pos μ u.β u.τ m k a) u.M u.c u.w u.h clean
    (D.native_work_moment μ u spec anchor m k size disorderCount fieldCount degree spread ep gp lb disorder field hτ
      phys ht hEnd finish a ground) tail t₁ t₂ h₁ h₂

end Work
end Hardware

end
end MemoryProofs.NativeCNOTWork

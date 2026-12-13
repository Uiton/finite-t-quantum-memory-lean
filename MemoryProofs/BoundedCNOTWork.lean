import MemoryProofs.BoundedBathWork

namespace MemoryProofs.BoundedCNOTWork
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.BranchExpansion
open MemoryProofs.DrivenContour MemoryProofs.NativeWorkSum MemoryProofs.BoundedBathWork
open MemoryProofs.PhysicalCNOT MemoryProofs.NativeCNOTWork MemoryProofs.NativeCNOTSupport
open MemoryProofs.Diagonal
open scoped Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {I A F C J T : Type*} [Fintype I] [DecidableEq I] [Fintype C] [Fintype J]
  [Fintype T] [DecidableEq T]

/-- A finite energy-basis bath. The incident spectrum can depend on the
field label and the diagonal of the field need not vanish. -/
structure Bath (F T : Type*) [Fintype T] [DecidableEq T] (Λ m : ℝ) where
  energy : T → ℝ
  field : F → Mat T
  herm : ∀ j, (field j)ᴴ = field j
  bound : ∀ j, ‖field j‖ ≤ m
  support : ∀ j, ContourSpinCost.Local energy Λ (field j)
  width : 0 ≤ Λ
  amplitude : 0 ≤ m

variable (D : Hardware I A F C J) {Λ m : ℝ} (B : Bath F T Λ m)

def device (τ : ℝ) :=
  TensorDynamics.chip (realDiag B.energy) (D.drive τ) (fun j => realDiag (D.e j))
    D.bareSite (Sum.elim (fun _ : A => 1) B.field)

def spinRate (β : ℝ) := Real.exp (2*β*(2*D.width*D.q : ℕ))

def heatRate (β ε g : ℝ) (Λ m : ℝ) : A ⊕ F → ℝ :=
  Sum.elim (fun _ => spinRate D β * ε)
    (fun _ => spinRate D β * g * (Real.exp (2*β*Λ)*m))

def driveRate (β ε g : ℝ) (Λ m : ℝ) : C ⊕ (A ⊕ F) → ℝ :=
  Sum.elim (fun _ => spinRate D β) (heatRate D β ε g Λ m)

variable [DecidableEq C]

/-- For either endpoint the full product estimate follows from the support
and norm data of the physical device. No per-sample bound is assumed. -/
theorem actual_samples [Nonempty T] {β ε g τ : ℝ}
    (hb : 0 ≤ β) (disorder : ∀ i, ‖D.site (.inl i)‖ ≤ ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ g)
    (hτ : 0 < τ) (phys : Bool) (t : ℝ) (finish : phys=true → t=τ)
    (hist : Chip.Quad (A ⊕ F) C)
    (a : Fin hist.1.1.1.1 → ℝ) (b : Fin hist.1.1.2.1 → ℝ)
    (c : Fin hist.1.2.1 → ℝ) (z : Fin hist.2.1 → ℝ)
    (ha : OrderedIntegrals.Ordered (2*β) a) (hc : OrderedIntegrals.Ordered β c) :
    ‖sample (device D B τ) phys β t hist a b c z‖ ≤
      WorkNormalization.freeZ B.energy β * ((Fintype.card (Space I):ℝ) *
        wordWeight (heatRate D β ε g Λ m) (driveRate D β ε g Λ m) hist) := by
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
    D.checkWidth D.siteWidth caps hc₀ localHeat hτ hb phys t finish hist a b c z ha hc
  let r : A ⊕ F → ℝ := Sum.elim (fun _ => 1) (fun _ => Real.exp (2*β*Λ)*m)
  let Y := Sum.elim (fun _ : A => (1:Mat T)) B.field
  have slots (l) : Allowed B.energy β (Y l) (r l) := by
    cases l with
    | inl => exact scalar B.energy β
    | inr j => exact allowed_field β B.width (B.support j) (B.bound j)
  have bath := bath_trace_cap hb slots phys t hist a b c z ha hc
  unfold device
  rw [split_sample,norm_mul]
  dsimp only at spin
  apply (mul_le_mul spin bath (norm_nonneg _) ((norm_nonneg _).trans spin)).trans_eq
  let x := spinRate D β
  have h : (fun l => x * caps l * r l) = heatRate D β ε g Λ m := by
    funext l; cases l <;> simp [caps,r,heatRate,x]
  have d : (fun l => x * Sum.elim (fun _ : C => 1) caps l *
      Sum.elim (fun _ : C => 1) r l) = driveRate D β ε g Λ m := by
    funext l; rcases l with j|(i|j) <;> simp [caps,r,driveRate,heatRate,x]
  rw [← h,← d,← merge_rates _ r _ _ hist]
  unfold x spinRate
  ring

omit [DecidableEq C] in
private theorem site_norm (l : A ⊕ F) : ‖D.bareSite l‖ = ‖D.site l‖ := by
  change ‖D.Vᴴ*D.site l*D.V‖ = _
  have u := mul_eq_one_comm.mp D.unit
  rw [Sylvester.right_norm u,Sylvester.left_norm (by simpa using u)]

variable [Fintype A] [Fintype F]

omit [DecidableEq C] in
theorem joint (τ : ℝ) :
    (device D B τ).H = SpinPartition.joint D.spinHamiltonian B.energy
      (fun j : F => D.bareSite (.inr j)) B.field := by
  unfold device SpinPartition.joint Hardware.spinHamiltonian
  simp only [TensorDynamics.chip,Chip.H,Chip.free,Chip.bare,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,map_add,map_sum]
  simp only [TensorDynamics.system,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
  abel

omit [DecidableEq C] in
theorem hermitian (τ : ℝ) : (device D B τ).H.IsHermitian := by
  rw [joint]
  apply SpinPartition.joint_hermitian _ _ _ _ D.spinHamiltonian_hermitian.eq _ B.herm
  intro j
  change (D.Vᴴ*D.site (.inr j)*D.V)ᴴ=D.Vᴴ*D.site (.inr j)*D.V
  simp [Matrix.conjTranspose_mul,Matrix.mul_assoc,D.siteHerm]

omit [DecidableEq C] [Fintype A] [Fintype F] in
theorem drive_adj (τ : ℝ) : (device D B τ).driveFreeᴴ = (device D B τ).driveFree := by
  unfold device TensorDynamics.chip Chip.driveFree
  simp only [TensorDynamics.system,TensorDynamics.reservoir,AlgHom.coe_mk,RingHom.coe_mk,
    MonoidHom.coe_mk,OneHom.coe_mk,Matrix.conjTranspose_add,CarrierSwap.adj_tensor,Matrix.conjTranspose_one,
    D.drive_hermitian,(diag_adj B.energy).eq]

omit [DecidableEq C] in
theorem total_adj (τ : ℝ) :
    ((device D B τ).H+(device D B τ).control)ᴴ = (device D B τ).H+(device D B τ).control := by
  rw [Matrix.conjTranspose_add,(hermitian D B τ).eq]
  change _ + (D.drive τ ⊗ₖ (1:Mat T))ᴴ = _
  rw [CarrierSwap.adj_tensor,Matrix.conjTranspose_one,D.drive_hermitian]
  rfl

omit [DecidableEq C] in
/-- Trial row for a clean code vector tensored with the thermal basis.
The full mean shift is retained for fields with nonzero diagonal. -/
theorem trial_cost [Nonempty T] {β ε g : ℝ} (τ : ℝ) (hb : 0 ≤ β) (hg : 0 ≤ g)
    (disorder : ∀ i, ‖D.site (.inl i)‖ ≤ ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ g)
    (a : Space I) (ground : (∑ j, D.e j a)=0) :
    β*(∑ b, WorkNormalization.prob B.energy β b *
      (((device D B τ).H (a,b) (a,b)).re-B.energy b)) ≤
      β*(Fintype.card A*ε+Fintype.card F*(g*m)) := by
  rw [joint,WorkNormalization.joint_shift]
  apply mul_le_mul_of_nonneg_left _ hb
  have zero : (∑ j, realDiag (D.e j)) a a = 0 := by
    simp only [Matrix.sum_apply,realDiag,Matrix.diagonal_apply_eq,←Complex.ofReal_sum,
      ground,Complex.ofReal_zero]
  apply add_le_add
  · apply WorkNormalization.code_diagonal _ (fun i : A => D.bareSite (.inl i)) a zero
    intro i; rw [site_norm]; exact disorder i
  · apply WorkNormalization.field_budget _ _ _ _ _ hg _ B.bound
    intro j; rw [site_norm]; exact field j


variable [Nonempty T]

/-- Class A work exponent per spin with the physical spread 2*width. -/
def ellP (β ε g τ Λ m : ℝ) :=
  let x := spinRate D β
  let L := 3*β+2*τ
  Real.log 2 + β*ε + 3*β*g*m + x*(L*ε+2*D.q*τ) + 3*m*Real.exp (2*β*Λ)*(g*x*L)

omit [DecidableEq C] in
theorem rate_sum (β ε g Λ m : ℝ) :
    (∑ j, heatRate D β ε g Λ m j) =
      Fintype.card A*(spinRate D β * ε) +
      Fintype.card F*(spinRate D β * g * (Real.exp (2*β*Λ)*m)) ∧
    (∑ j, driveRate D β ε g Λ m j) =
      Fintype.card C*spinRate D β + ∑ j, heatRate D β ε g Λ m j := by
  simp [driveRate,heatRate,Fintype.sum_sum_type]

theorem rate_budget {M : ℕ} {β ε g τ Λ m t : ℝ}
    (size : M=2*Fintype.card I) (disorderCount : Fintype.card A=M)
    (fieldCount : Fintype.card F=3*M) (ep : 0 ≤ ε) (gp : 0 ≤ g) (mp : 0 ≤ m)
    (ht : 0 ≤ t) (stop : t ≤ τ) :
    (Fintype.card (Space I):ℝ)*Real.exp (3*β*(∑ j, heatRate D β ε g Λ m j)+
      2*t*(∑ j, driveRate D β ε g Λ m j)+β*(Fintype.card A*ε+Fintype.card F*(g*m))) ≤
      Real.exp (M*ellP D β ε g τ Λ m) := by
  have dim : (Fintype.card (Space I):ℝ) = Real.exp ((M:ℝ)*Real.log 2) := by
    rw [Hardware.spin_dimension,← size,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_cast
  have chk : (Fintype.card C : ℝ) ≤ M*(D.q:ℝ) := by
    exact_mod_cast (show Fintype.card C ≤ M*D.q by rw [size]; exact D.check_count)
  have pos : 0 ≤ spinRate D β := (Real.exp_pos _).le
  obtain ⟨h,d⟩ := rate_sum D β ε g Λ m
  rw [dim,← Real.exp_add,Real.exp_le_exp,d,h,disorderCount,fieldCount]
  push_cast
  let R := (M:ℝ)*(spinRate D β*ε)+3*M*(spinRate D β*g*(Real.exp (2*β*Λ)*m))
  have posR : 0 ≤ R := by unfold R; positivity
  have u := mul_le_mul (mul_le_mul_of_nonneg_left stop (by norm_num : (0:ℝ) ≤ 2))
    (add_le_add_left (mul_le_mul_of_nonneg_right chk pos) R) (by positivity)
    (by linarith : 0 ≤ 2*τ)
  dsimp only [ellP,R] at *
  linarith only [u]

/-- Both the lab-frame endpoint and every moving-frame time use the joint
interacting equilibrium. The field trial shift contributes 3βgm per spin. -/
theorem work_moment {M : ℕ} {β ε g τ : ℝ}
    (size : M=2*Fintype.card I) (disorderCount : Fintype.card A=M)
    (fieldCount : Fintype.card F=3*M) (hb : 0 ≤ β) (ep : 0 ≤ ε) (gp : 0 ≤ g)
    (disorder : ∀ i, ‖D.site (.inl i)‖ ≤ ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ g)
    (hτ : 0 < τ) (phys : Bool) {t : ℝ} (ht : 0 ≤ t) (stop : t ≤ τ)
    (finish : phys=true → t=τ) (a : Space I) (ground : (∑ j, D.e j a)=0) :
    let P := device D B τ
    let σ := equilibrium P.H β (ProtocolMoments.partition P β)
    Thermal.expect ((push (P.X phys t) σ)^2) σ⁻¹ ≤ Real.exp (M*ellP D β ε g τ Λ m) := by
  let trial : T ↪ Space I × T := ⟨fun b => (a,b),fun _ _ h => congrArg Prod.snd h⟩
  have pos := B.amplitude
  have hr (j) : 0 ≤ heatRate D β ε g Λ m j := by
    cases j <;> simp only [heatRate,Sum.elim_inl,Sum.elim_inr,spinRate] <;> positivity
  have hs (j) : 0 ≤ driveRate D β ε g Λ m j := by
    cases j with
    | inl => exact (Real.exp_pos _).le
    | inr j => exact hr j
  apply le_trans _ (rate_budget D size disorderCount fieldCount ep gp pos ht stop)
  exact bounded_petz (device D B τ) (hermitian D B τ) (drive_adj D B τ) (total_adj D B τ)
    phys hb ht (Nat.cast_nonneg _) trial B.energy (trial_cost D B τ hb gp disorder field a ground)
    _ _ hr hs (fun w u v x y hu _ hx _ =>
      actual_samples D B hb disorder field hτ phys t finish w u v x y hu hx)


omit [DecidableEq C] [Nonempty T] in
theorem X_unitary (τ : ℝ) (phys : Bool) (t : ℝ) :
    (device D B τ).X phys t * ((device D B τ).X phys t)ᴴ=1 := by
  let P := device D B τ
  have hd := drive_adj D B τ
  have dunit : P.D t*(P.D t)ᴴ=1 := evolution_unitary _ hd t
  have uunit : P.U t*(P.U t)ᴴ=1 := evolution_unitary _ (total_adj D B τ) t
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
theorem partition_pos (τ β : ℝ) (a : Space I) :
    0 < ProtocolMoments.partition (device D B τ) β := by
  let trial : T ↪ Space I × T := ⟨fun b => (a,b),fun _ _ h => congrArg Prod.snd h⟩
  have low := WorkNormalization.thermal_trial _ (hermitian D B τ) trial B.energy β
  exact (div_pos_iff_of_pos_right (WorkNormalization.free_pos B.energy β)).mp
    ((Real.exp_pos _).trans_le low)

/-- Transfer on the unchanged joint carrier through both holds. The two
remaining input estimates here are the initial moment and equilibrium tail. -/
theorem two_hold_collar {M : ℕ} {β ε g τ : ℝ}
    (size : M=2*Fintype.card I) (disorderCount : Fintype.card A=M)
    (fieldCount : Fintype.card F=3*M) (hb : 0 ≤ β) (ep : 0 ≤ ε) (gp : 0 ≤ g)
    (disorder : ∀ i, ‖D.site (.inl i)‖ ≤ ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ g)
    (hτ : 0 < τ) (phys : Bool) {t : ℝ} (ht : 0 ≤ t) (stop : t ≤ τ)
    (finish : phys=true → t=τ) (a : Space I) (ground : (∑ j, D.e j a)=0)
    (K Q : Mat (Space I × T)) (hermK : Kᴴ=K) (hermQ : Qᴴ=Q) (proj : Q^2=Q)
    {c h : ℝ}
    (clean : let P := device D B τ
      Thermal.expect (K^2) (equilibrium P.H β (ProtocolMoments.partition P β))⁻¹ ≤ Real.exp (M*c))
    (tail : let P := device D B τ
      Thermal.expect (equilibrium P.H β (ProtocolMoments.partition P β)) Q ≤ 2*Real.exp (-h*M))
    {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) :
    let P := device D B τ
    Thermal.expect (push (evolution P.H t₂) (push (P.X phys t) (push (evolution P.H t₁) K))) Q ≤
      Real.sqrt (Real.sqrt 2)*Real.exp (-2*((h-2*c-ellP D β ε g τ Λ m)/8)*M) := by
  let P := device D B τ
  exact Gibbs.exact_collar P.H K (P.X phys t) Q (hermitian D B τ).eq hermK
    (X_unitary D B τ phys t) hermQ proj β _ (partition_pos D B τ β a) M c _ h clean
    (work_moment D B size disorderCount fieldCount hb ep gp disorder field hτ phys ht stop
      finish a ground) tail t₁ t₂ h₁ h₂

end
end MemoryProofs.BoundedCNOTWork

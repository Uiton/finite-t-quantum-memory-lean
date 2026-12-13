import MemoryProofs.BoundedCNOTWork

namespace MemoryProofs.BoundedStrip
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.BranchExpansion
open MemoryProofs.DrivenContour MemoryProofs.ProtocolMoments MemoryProofs.LabelledDyson
open MemoryProofs.NativeWorkSum MemoryProofs.BoundedBathWork MemoryProofs.BoundedCNOTWork
open MemoryProofs.PhysicalCNOT MemoryProofs.NativeCNOTWork MemoryProofs.PhysicalMoments
open MemoryProofs.Diagonal MemoryProofs.OrderedIntegrals MemoryProofs.NativeStripSamples
open scoped Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {I A F C J T S : Type*} [Fintype I] [DecidableEq I] [Fintype C] [Fintype J]
  [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]

/-- Minus signs are already on the spin letters. Remove the second
sign when using the signed strip convention on the bath. -/
theorem bath_sign {L : Type*} (H : Mat T) (B : L → Mat T) (w : History L) (s : Fin w.1 → ℝ) :
    BoundedBathWork.bathWord H B (-1) w s = spinWord H (fun j => -(B j)) w s := by
  simp [BoundedBathWork.bathWord,spinWord,NativeGaussianWork.timed,List.map_ofFn,
    Function.comp_def,WorkSamples.spinAt,turn]

open Chip

theorem split_weights (w : History (A ⊕ F)) (d f : ℝ) :
    weights (Sum.elim (fun _ : A => d) (fun _ : F => f)) w =
      d^(counts isField w).1 * f^(counts isField w).2 := by
  let check := fun i => isField (w.2 i)=false
  unfold weights
  rw [← prod_filter_mul_prod_filter_not univ check]
  unfold counts
  rw [← Finset.prod_const,← Finset.prod_const]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have e := (mem_filter.mp hi).2
    unfold check at e
    cases h : w.2 i <;> simp_all [isField]
  · apply prod_congr
    · ext i; simp [check]
    · intro i hi
      have e := (mem_filter.mp hi).2
      cases h : w.2 i <;> simp_all [isField]

variable [Fintype A] [Fintype F]
variable (D : Hardware I A F C J) {Λ m : ℝ} (B : Bath F T Λ m)

def shortBath : A ⊕ F → Mat T := Sum.elim (fun _ => 1) B.field

omit [Fintype F] in
theorem strip_split (τ β t : ℝ) (Q : Mat (Space I)) (R : Mat T)
    (w : Strip A F) (a : Fin w.1.1 → ℝ) (b : Fin w.2.1 → ℝ) :
    let H₀ := ∑ c, realDiag (D.e c)
    let H₁ := D.spinHamiltonian
    let H := realDiag B.energy
    NativeStripSamples.sample (device D B τ) (Q ⊗ₖ R) β t w a b =
      (heat H₁ (-(↑(β-t):ℂ))*spinWord H₁ (fun j => D.bareSite (.inr j)) w.1 a*
        (heat H₀ (-(t:ℂ))*spinWord H₀ D.bareSite w.2 b)*Q).trace *
      (heat H (-(↑(β-t):ℂ))*spinWord H (fun j => -B.field j) w.1 a*
        (heat H (-(t:ℂ))*spinWord H (fun j => -shortBath B j) w.2 b * R)).trace := by
  let P := device D B τ
  let H₀ := ∑ c, realDiag (D.e c)
  let H := realDiag B.energy
  have short : P.free=TensorDynamics.system T H₀ + TensorDynamics.reservoir (Space I) H := by
    change (∑ j, TensorDynamics.system _ (realDiag (D.e j)))+_ = _
    rw [←map_sum]
    rfl
  have long : longFree P=TensorDynamics.system T D.spinHamiltonian + TensorDynamics.reservoir (Space I) H := by
    unfold longFree
    rw [short]
    change (TensorDynamics.system _ H₀+TensorDynamics.reservoir (Space I) H)+
      (∑ a : A, TensorDynamics.system _ (D.bareSite (.inl a))) = _
    rw [←map_sum,Hardware.spinHamiltonian,map_add]
    unfold H₀
    abel
  have letter : P.perturbation = fun j => D.bareSite j ⊗ₖ shortBath B j := rfl
  dsimp only
  change NativeStripSamples.sample P _ _ _ _ _ _ = _
  unfold NativeStripSamples.sample heatLetters
  rw [short,long,letter]
  rw [split_word H₀ H D.bareSite (shortBath B)]
  simp only [show ∀ j, shortBath (A := A) B (.inr j) = B.field j from fun _ => rfl]
  rw [split_word D.spinHamiltonian H
    (fun j => D.bareSite (.inr j)) B.field]
  simp only [bath_sign,scaled_prop,mul_neg_one,TensorDynamics.free_heat,
    ← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,Matrix.mul_assoc]
  rfl

omit [Fintype A] [Fintype F] in
theorem bath_cap {β t : ℝ} (ht : 0 ≤ t) (hβ : t ≤ β) (R : Mat T)
    (w : Strip A F) (a : Fin w.1.1 → ℝ) (b : Fin w.2.1 → ℝ)
    (ha : Ordered (β-t) a) (hb : Ordered t b) :
    let H := realDiag B.energy
    ‖(heat H (-(↑(β-t):ℂ))*spinWord H (fun j => -B.field j) w.1 a*
        (heat H (-(t:ℂ))*spinWord H (fun j => -shortBath B j) w.2 b * R)).trace‖ ≤
      WorkNormalization.freeZ B.energy β * ‖R‖ * m^(stripDegree w).2 := by
  have h := BoundedThermalStrip.ordered_sample B.energy (fun j => -B.field j)
    (fun j : A ⊕ F => -shortBath B j) w.1.2 w.2.2 a b ht hβ ha hb R
  dsimp only at h
  simp only [norm_neg] at h
  have lp : (∏ i, ‖B.field (w.1.2 i)‖) ≤ m^w.1.1 := by
    simpa using prod_le_prod (s := univ) (fun _ _ => norm_nonneg _) (fun i _ => B.bound (w.1.2 i))
  have short (j : A ⊕ F) : ‖shortBath B j‖ ≤ Sum.elim (fun _ : A => (1:ℝ)) (fun _ : F => m) j := by
    cases j with
    | inl => exact norm_unitary_le (G := (1 : Mat T)) (by simp)
    | inr j => exact B.bound j
  have sp : (∏ i, ‖shortBath B (w.2.2 i)‖) ≤ weights
      (Sum.elim (fun _ : A => 1) (fun _ : F => m)) w.2 :=
    prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => short _)
  rw [split_weights,one_pow,one_mul] at sp
  refine h.trans ?_
  rw [mul_assoc (_ * ‖R‖),stripDegree,pow_add,mul_comm (m^_)]
  apply mul_le_mul_of_nonneg_left (mul_le_mul lp sp (by positivity) ((by positivity : 0 ≤ ∏ i, ‖B.field (w.1.2 i)‖).trans lp))
  exact mul_nonneg (sum_nonneg (fun _ _ => (Real.exp_pos _).le)) (norm_nonneg _)


def loss (u : Params) := min (u.T*u.b/2) (u.γ*Real.log u.z)

def cost (u : Params) :=
  (2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε)*Real.exp (-u.M*loss u)

def leftRate (u : Params) (m : ℝ) (_ : F) := u.z*(u.g*m)

def rightRate (u : Params) (m : ℝ) : A ⊕ F → ℝ :=
  Sum.elim (fun _ => u.z*u.ε) (fun _ => u.z*(u.g*m))

omit [Fintype A] [Fintype F] in
theorem tilt (u : Params) (hz : 1 ≤ u.z) (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g)
    (mp : 0 ≤ m) (w : Strip A F) (low : Bool) (choice : low = false → u.γ*u.M ≤ w.2.1) :
    ((2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε)*(if low then Real.exp (-u.M*(u.T*u.b/2)) else 1))*
      (u.ε^(stripDegree w).1*u.g^(stripDegree w).2) * m^(stripDegree w).2 ≤
    cost u * (weights (leftRate u m) w.1 * weights (rightRate u m) w.2) := by
  let n := (stripDegree w).1+(stripDegree w).2
  have z := zero_le_one.trans hz
  have plus : 0 ≤ (u.M:ℝ) := Nat.cast_nonneg _
  have tiltLoss : (if low then Real.exp (-u.M*(u.T*u.b/2)) else 1) ≤
      Real.exp (-u.M*loss u)*u.z^n := by
    cases low
    · have ch := MomentEstimates.high_order_charge hz ((choice rfl).trans
        (Nat.cast_le.mpr (short_length w)))
      apply ch.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (min_le_right (u.T*u.b/2) (u.γ*Real.log u.z)) plus
      unfold loss
      linarith
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr plus))).trans
        (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ hz))
  have iden : weights (leftRate u m) w.1 * weights (rightRate u m) w.2 =
      u.z^n*(u.ε^(stripDegree w).1*u.g^(stripDegree w).2)*m^(stripDegree w).2 := by
    unfold rightRate
    rw [split_weights]
    simp only [n,stripDegree,weights,leftRate,prod_const,card_univ,Fintype.card_fin,mul_pow,pow_add]
    ring
  rw [iden]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left tiltLoss (by positivity : 0 ≤ (2:ℝ)^u.M * Real.exp (u.M*u.T*u.ε)))
    (by positivity : 0 ≤ u.ε^(stripDegree w).1*u.g^(stripDegree w).2))
    (by positivity : 0 ≤ m^(stripDegree w).2)).trans_eq (by unfold cost; ring)

structure Conditions (u : Params) : Prop where
  size : u.M=2*Fintype.card I
  siteCount : Fintype.card A=u.M
  fieldCount : Fintype.card F=3*u.M
  degree : u.q=D.q
  single : ∀ l, (D.sitePatch l).card ≤ 1
  drift : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε
  field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g
  gamma : u.γ*u.q ≤ u.b/2
  time : 0 ≤ u.T
  strip : u.T ≤ u.β
  ep : 0 ≤ u.ε
  gp : 0 ≤ u.g
  hz : 1 ≤ u.z

def projector (u : Params) : Mat (Space I) :=
  realDiag fun i => if u.b*u.M ≤ (∑ c, D.e c i) then 1 else 0

def shiftedZ (u : Params) (a₀ : Space I) :=
  WorkNormalization.freeZ B.energy u.β / Real.exp (u.β*D.spinHamiltonian_hermitian.eigenvalues a₀)

variable [Nonempty T]

omit [Fintype F] in
theorem shifted_pos (u : Params) (a₀ : Space I) : 0 < shiftedZ D B u a₀ :=
  div_pos (WorkNormalization.free_pos _ _) (Real.exp_pos _)

variable [DecidableEq C]

theorem shifted_lower (u : Params) (h : Conditions D u) (a₀ : Space I) :
    Real.exp (-u.M*(3*u.β*u.g*m)) ≤ partition (device D B u.τ) u.β / shiftedZ D B u a₀ := by
  have hh := hermitian D B u.τ
  rw [joint] at hh
  let U : Mat (Space I) := D.spinHamiltonian_hermitian.eigenvectorUnitary
  have hu : U*Uᴴ=1 := mul_eq_one_comm.mp
    (Matrix.mem_unitaryGroup_iff'.mp D.spinHamiltonian_hermitian.eigenvectorUnitary.2)
  have field (j : F) : ‖Uᴴ*D.bareSite (.inr j)*U‖ ≤ u.g := by
    rw [Sylvester.right_norm hu,Sylvester.left_norm (by simpa using hu)]
    exact (D.cleanModel h.single h.drift h.field).fieldSize j
  have low := WorkNormalization.shifted_lower D.spinHamiltonian D.spinHamiltonian_hermitian B.energy
    (fun j => D.bareSite (.inr j)) B.field hh a₀ (h.time.trans h.strip)
    (WorkNormalization.field_budget _ _ _ _ _ h.gp field B.bound)
  rw [h.fieldCount] at low
  push_cast at low
  unfold partition shiftedZ
  rw [joint,div_div_eq_mul_div,mul_comm _ (Real.exp _),mul_div_assoc]
  exact le_trans (le_of_eq (congrArg Real.exp (by ring))) low


/-- A single tilted majorant covers both sides of the short-history
threshold. Spin and bath use the same strip lengths and field positions. -/
theorem sampled (u : Params) (h : Conditions D u)
    (a₀ aCode : Space I) (ground : ∀ i, D.spinHamiltonian_hermitian.eigenvalues a₀ ≤
      D.spinHamiltonian_hermitian.eigenvalues i) (code : (∑ c, D.e c aCode)=0)
    (R : Mat T) (w : Strip A F) (a : Fin w.1.1 → ℝ) (b : Fin w.2.1 → ℝ)
    (ha : Ordered (u.β-u.T) a) (hb : Ordered u.T b) :
    ‖NativeStripSamples.sample (device D B u.τ) (projector D u ⊗ₖ R) u.β u.T w a b‖ ≤
      shiftedZ D B u a₀ * (cost u*‖R‖*(weights (leftRate u m) w.1 * weights (rightRate u m) w.2)) := by
  let s := decide ((w.2.1:ℝ) ≤ u.γ*u.M)
  have low (e : s = true) : w ∈ ProtocolMoments.low u := by
    change (w.2.1:ℝ) ≤ u.γ*u.M
    exact of_decide_eq_true e
  have high (e : s = false) : u.γ*u.M ≤ w.2.1 := (lt_of_not_ge (of_decide_eq_false e)).le
  have spin := NativeStripSpin.hardware_shifted_spin D u a₀ aCode ground code h.siteCount h.size h.degree
    h.single h.gp h.drift h.field h.gamma h.time h.strip w s low a b ha hb
  have bath := bath_cap B h.time h.strip R w a b ha hb
  dsimp only at spin bath
  have both := mul_le_mul spin bath (norm_nonneg _) ((mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans spin)
  have lossBound := tilt u h.hz h.ep h.gp B.amplitude w s high
  rw [strip_split,norm_mul,shiftedZ,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _)]
  unfold projector
  rw [mul_comm _ (Real.exp _),← mul_assoc]
  apply both.trans
  convert mul_le_mul_of_nonneg_left lossBound
    (mul_nonneg (WorkNormalization.free_pos B.energy u.β).le (norm_nonneg R)) using 1 <;> ring


def rate (u : Params) (m : ℝ) :=
  loss u - Real.log 2 - (1+u.z)*u.T*u.ε - 3*u.β*u.g*m - 3*m*(u.z*u.β*u.g)

private theorem activity_pos {L : Type*} {r : L → ℝ} (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (ht : 0 ≤ t) (w : History L) : 0 ≤ activity r t w :=
  mul_nonneg (by unfold MomentEstimates.coeff; positivity) (prod_nonneg (fun _ _ => hr _))

omit [DecidableEq C] [Nonempty T] in
theorem series (u : Params) (h : Conditions D u) (mp : 0 ≤ m) (R : Mat T) :
    HasSum (fun w : Strip A F => stripVolume u.β u.T w *
      (cost u*‖R‖*(weights (leftRate u m) w.1 * weights (rightRate u m) w.2)))
      (Real.exp (-u.M*(3*u.β*u.g*m))*(‖R‖*Real.exp (-rate u m*u.M))) := by
  have z := zero_le_one.trans h.hz
  have l (j : F) : 0 ≤ leftRate u m j := mul_nonneg z (mul_nonneg h.gp mp)
  have r (j : A ⊕ F) : 0 ≤ rightRate u m j := by
    cases j with
    | inl => exact mul_nonneg z h.ep
    | inr j => exact l j
  have t := sub_nonneg.mpr h.strip
  have ls := activity_sum _ l t
  have rs := activity_sum _ r h.time
  have s : HasSum (fun w : Strip A F =>
      activity (leftRate u m) (u.β-u.T) w.1 * activity (rightRate u m) u.T w.2)
      (Real.exp ((u.β-u.T)*∑ j : F, leftRate u m j)*Real.exp (u.T*∑ j : A ⊕ F, rightRate u m j)) := by
    apply ls.mul rs
    apply summable_mul_of_summable_norm
    · simpa only [Real.norm_of_nonneg (activity_pos l t _)] using ls.summable
    · simpa only [Real.norm_of_nonneg (activity_pos r h.time _)] using rs.summable
  convert s.mul_left (cost u * ‖R‖) using 1
  · funext w
    dsimp only [stripVolume,activity]
    ring
  · simp only [rightRate,leftRate,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      sum_const,card_univ,nsmul_eq_mul,h.siteCount,h.fieldCount,Nat.cast_mul,Nat.cast_ofNat,
      cost,MomentEstimates.spin_dimension]
    rw [mul_left_comm _ ‖R‖,mul_comm _ ‖R‖,mul_assoc ‖R‖]
    simp only [← Real.exp_add]
    unfold rate
    congr 2
    ring

/-- Sum the two ordered simplices with the shifted free partition, then
divide by the interacting partition of the same chip. -/
theorem equilibrium_tail (u : Params) (h : Conditions D u)
    (aCode : Space I) (code : (∑ c, D.e c aCode)=0) (R : Mat T) :
    let P := device D B u.τ
    Thermal.expect (equilibrium P.H u.β (partition P u.β)) (projector D u ⊗ₖ R) ≤
      ‖R‖ * Real.exp (-rate u m*u.M) := by
  obtain ⟨a₀,_,ha⟩ := Finset.exists_min_image univ D.spinHamiltonian_hermitian.eigenvalues
    ⟨aCode,mem_univ _⟩
  let P := device D B u.τ
  let O := projector D u ⊗ₖ R
  let Z := shiftedZ D B u a₀
  let p := strip P O u.β u.T h.time h.strip
  have zp : 0 < Z := shifted_pos D B u a₀
  have sum := series D u h B.amplitude R
  have z := zero_le_one.trans h.hz
  have nz := B.amplitude
  have g := h.gp
  have d := h.ep
  have cap (w : Strip A F) : ‖(p.term w).trace/(Z:ℂ)‖ ≤ stripVolume u.β u.T w *
      (cost u*‖R‖*(weights (leftRate u m) w.1 * weights (rightRate u m) w.2)) := by
    apply integrated P O h.time h.strip zp _ w
    · exact sampled D B u h a₀ aCode (fun i => ha i (mem_univ _)) code R w
    · have hr (l : A ⊕ F) : 0 ≤ rightRate u m l := by
        cases l <;> simp only [rightRate,Sum.elim_inl,Sum.elim_inr] <;> positivity
      exact mul_nonneg (by unfold cost; positivity)
        (mul_nonneg (prod_nonneg (fun _ _ => by unfold leftRate; positivity)) (prod_nonneg (fun _ _ => hr _)))
  have major := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) cap sum.summable
  have traceSum := p.identity.map (Matrix.traceAddMonoidHom (Space I × T) ℂ)
    (by change Continuous (fun X : Mat (Space I × T) => ∑ i, X i i); fun_prop)
  have iden : (∑' w, (p.term w).trace/(Z:ℂ)) =
      (heat P.H (-(u.β:ℂ))*O).trace/(Z:ℂ) := (traceSum.div_const (Z:ℂ)).tsum_eq
  have num := (norm_tsum_le_tsum_norm major).trans ((major.tsum_le_tsum cap sum.summable).trans_eq sum.tsum_eq)
  rw [iden] at num
  have bound := (Complex.re_le_norm _).trans num
  rw [divided_re] at bound
  have low := shifted_lower D B u h a₀
  have res := bound.trans (mul_le_mul_of_nonneg_right low (by positivity))
  change _ / Z ≤ partition P u.β / Z * _ at res
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right zp] at res
  change Thermal.expect (equilibrium P.H u.β (partition P u.β)) O ≤ _
  rw [Thermal.expect,equilibrium,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul,inv_mul_le_iff₀ (partition_pos D B u.τ u.β aCode)]
  exact res


/-- Arbitrary real clock time and power, including the zero, fourth and
eighth moments, with no dimension factor from the bath. -/
theorem pinned (u : Params) (h : Conditions D u)
    (aCode : Space I) (code : (∑ c, D.e c aCode)=0) (j : F) (t : ℝ) (n : ℕ) :
    let P := device D B u.τ
    let U := evolution (realDiag B.energy) t
    Thermal.expect (equilibrium P.H u.β (partition P u.β))
      (projector D u ⊗ₖ ((Uᴴ * B.field j * U)^n)) ≤ m^n * Real.exp (-rate u m*u.M) := by
  let U := evolution (realDiag B.energy) t
  have hu : U*Uᴴ=1 := evolution_unitary _ (diag_adj B.energy) t
  have c : ‖Uᴴ*B.field j*U‖ ≤ m := by
    rw [Sylvester.right_norm hu,Sylvester.left_norm (by simpa using hu)]
    exact B.bound j
  apply (equilibrium_tail D B u h aCode code ((Uᴴ * B.field j * U)^n)).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact norm_unitary_le (by simp)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (Matrix.l2_opNorm_mul ..).trans (mul_le_mul ih c (norm_nonneg _) ((norm_nonneg _).trans ih))

def collar (u : Params) := projector D u ⊗ₖ (1:Mat T)

omit [Fintype F] [Fintype A] [DecidableEq C] [Nonempty T] in
theorem collar_projection (u : Params) :
    (collar (T := T) D u)ᴴ = collar D u ∧ (collar (T := T) D u)^2 = collar D u := by
  have sq : projector D u * projector D u = projector D u := by
    unfold projector realDiag
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    dsimp only
    split_ifs <;> simp
  unfold collar
  rw [CarrierSwap.adj_tensor,Matrix.conjTranspose_one,show (projector D u)ᴴ = _ from
    (diag_adj _).eq,pow_two,← Matrix.mul_kronecker_mul,sq,Matrix.one_mul]
  exact ⟨rfl,rfl⟩

theorem joint_tail (u : Params) (h : Conditions D u)
    (aCode : Space I) (code : (∑ c, D.e c aCode)=0) :
    let P := device D B u.τ
    Thermal.expect (equilibrium P.H u.β (partition P u.β)) (collar D u) ≤
      2*Real.exp (-rate u m*u.M) := by
  apply (equilibrium_tail D B u h aCode code (1:Mat T)).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (norm_unitary_le (by simp)).trans (by norm_num)

end
end MemoryProofs.BoundedStrip

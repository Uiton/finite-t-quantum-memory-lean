import MemoryProofs.BoundedStrip

namespace MemoryProofs.BoundedClean
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.BranchExpansion
open MemoryProofs.DrivenContour MemoryProofs.ProtocolMoments MemoryProofs.LabelledDyson
open MemoryProofs.NativeWorkSum MemoryProofs.BoundedBathWork MemoryProofs.BoundedCNOTWork
open MemoryProofs.PhysicalCNOT MemoryProofs.NativeCNOTWork MemoryProofs.PhysicalMoments
open MemoryProofs.Diagonal MemoryProofs.OrderedIntegrals MemoryProofs.NativeStripSamples
open scoped Matrix.L2OpNorm Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {I A F C J T S : Type*} [Fintype I] [DecidableEq I] [Fintype C] [Fintype J]
  [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]

open MemoryProofs.BoundedStrip MemoryProofs.WorkSamples
variable {L : Type*}

section
local instance : NormedAlgebra ℝ (Mat S) := NormedAlgebra.restrictScalars ℝ ℂ (Mat S)

/-- Sum one branch against an arbitrary fixed weight on the left. -/
theorem branch [Fintype L] (K : Mat S) (V : L → Mat S) (W : Mat S) (z : ℂ)
    {β B k : ℝ} (hb : 0 ≤ β) (bp : 0 < B) (kp : 0 ≤ k) (r : L → ℝ) (rp : ∀ l, 0 ≤ r l)
    (cap : ∀ (w : History L) (s : Fin w.1 → ℝ), Ordered β s →
      ‖(W * heat K ((β:ℂ)*z) * letters (translated (z • K) (fun j => z • V j)) w s).trace‖ ≤
        B*(k*weights r w)) :
    ‖(W * heat (K + ∑ j, V j) ((β:ℂ)*z)).trace/(B:ℂ)‖ ≤ k*Real.exp (β*∑ j, r j) := by
  let p := (heatBranch K V z β hb).left W
  let X := translated (z • K) (fun j => z • V j)
  have bound (w : History L) : ‖(p.term w).trace/(B:ℂ)‖ ≤ k * activity r β w := by
    let f : Mat S →L[ℝ] ℂ := ContourIntegrals.traceMap.comp
      (ContinuousLinearMap.mul ℝ (Mat S) (W * heat K ((β:ℂ)*z)))
    have iden : (p.term w).trace = simplex w.1 (fun s =>
        (W * heat K ((β:ℂ)*z) * letters X w s).trace) β := by
      change (W * (Dyson.prop (z • K) β * term X w.1 w.2 β)).trace = _
      rw [scaled_prop,← Matrix.mul_assoc]
      exact tested X (fun _ => translated_cont _ _ _) w.1 w.2 β f
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg bp.le,div_le_iff₀ bp,iden]
    have wp : 0 ≤ weights r w := prod_nonneg (fun _ _ => rp _)
    exact (simplex_cap _ _ hb (mul_nonneg bp.le (mul_nonneg kp wp)) (cap w)).trans_eq
      (by unfold activity; ring)
  have sum := (activity_sum r rp hb).mul_left k
  have major := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound sum.summable
  have tr := p.identity.map (Matrix.traceAddMonoidHom S ℂ)
    (by change Continuous (fun X : Mat S => ∑ i, X i i); fun_prop)
  have iden : (∑' w, (p.term w).trace/(B:ℂ)) =
      (W * heat (K + ∑ j, V j) ((β:ℂ)*z)).trace/(B:ℂ) := (tr.div_const (B:ℂ)).tsum_eq
  rw [← iden]
  exact (norm_tsum_le_tsum_norm major).trans ((major.tsum_le_tsum bound sum.summable).trans_eq sum.tsum_eq)
end

theorem forward_word (E : S → ℝ) (V : L → Mat S) {β : ℝ} (hb : 0 ≤ β)
    (w : History L) (s : Fin w.1 → ℝ) (hs : Ordered β s) :
    ‖(heat (realDiag E) (-(β:ℂ))*spinWord (realDiag E) V w s).trace‖ ≤
      WorkNormalization.freeZ E β * weights (fun l => ‖V l‖) w := by
  have empty : Ordered (β-β) (Fin.elim0 : Fin 0 → ℝ) :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have h := BoundedThermalStrip.ordered_sample E V V Fin.elim0 w.2 Fin.elim0 s hb le_rfl empty hs 1
  simp only [ForwardSamples.drift,sub_self,Complex.ofReal_zero,neg_zero,BathFrames.heat_zero,
    spinWord,NativeGaussianWork.timed,List.ofFn_zero,List.map_nil,List.prod_nil,Matrix.one_mul,
    Matrix.mul_one,Fin.prod_univ_zero,mul_one] at h
  have z : 0 ≤ ThermalHolder.partition E β := sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  apply h.trans
  apply mul_le_mul_of_nonneg_right (mul_le_of_le_one_right z (norm_unitary_le (by simp)))
  exact prod_nonneg (fun _ _ => norm_nonneg _)

theorem reverse_word {E : S → ℝ} {V : L → Mat S} {β : ℝ} {r : L → ℝ}
    (cap : ∀ l, Allowed E (β/2) (V l) (r l)) (w : History L)
    (s : Fin w.1 → ℝ) (hs : Ordered β s) :
    ‖BoundedBathWork.bathWord (realDiag E) V 1 w s‖ ≤ weights r w := by
  have h := word_cap cap 1 0 w s (by
    intro i
    simp [abs_of_nonneg (hs.2 i).1]
    linarith [(hs.2 i).2])
  rw [turn_zero] at h
  exact h

theorem cancel_code (E : S → ℝ) (η : Mat S) (clean : η * realDiag E = 0) (β : ℝ) :
    η^2 * heat (realDiag E) (β:ℂ) = η^2 := by
  have h : η * heat (realDiag E) (β:ℂ) = η := by
    rw [BoxOscillator.diagonal_heat]
    ext i j
    rw [Matrix.mul_diagonal]
    have e := congrFun (congrFun clean i) j
    simp only [realDiag,Matrix.mul_diagonal,Matrix.zero_apply,mul_eq_zero,Complex.ofReal_eq_zero] at e
    rcases e with h|h <;> simp [h]
  rw [pow_two,Matrix.mul_assoc,h]


variable [Fintype A] [Fintype F]
variable (D : Hardware I A F C J) {Λ m : ℝ} (B : Bath F T Λ m)

def energy := ∑ j, D.e j
def fields (l : A ⊕ F) := D.bareSite l ⊗ₖ shortBath B l

omit [Fintype A] [Fintype F] in
theorem energy_eq : realDiag (energy D) = ∑ c, realDiag (D.e c) := by
  ext i j
  by_cases h : i=j
  · subst j; simp [energy,realDiag,Matrix.sum_apply,Finset.sum_apply,Complex.ofReal_sum]
  · simp [realDiag,Matrix.diagonal_apply,Matrix.sum_apply,h]

theorem device_eq (τ : ℝ) :
    (device D B τ).H = (TensorDynamics.system T (realDiag (energy D)) +
      TensorDynamics.reservoir (Space I) (realDiag B.energy)) + ∑ l, fields D B l := by
  rw [energy_eq,map_sum]
  rfl

def caps (u : Params) : A ⊕ F → ℝ := Sum.elim (fun _ => u.ε) (fun _ => u.g)
def amplitudes (m : ℝ) : A ⊕ F → ℝ := Sum.elim (fun _ => 1) (fun _ => m)

omit [Fintype A] [Fintype F] in
theorem field_sizes (l : A ⊕ F) : ‖shortBath B l‖ ≤ amplitudes m l := by
  cases l with
  | inl => exact norm_unitary_le (G := (1:Mat T)) (by simp)
  | inr j => exact B.bound j

variable [DecidableEq C] [Nonempty T]

theorem bare_sizes (u : Params) (h : Conditions D u) (l : A ⊕ F) : ‖D.bareSite l‖ ≤ caps u l := by
  let P := D.cleanModel h.single h.drift h.field
  cases l with
  | inl j => exact P.driftSize j
  | inr j => exact P.fieldSize j

theorem bare_allowed (u : Params) (h : Conditions D u) (l : A ⊕ F) :
    Allowed (energy D) (u.β/2) (D.bareSite l) (u.A₀*caps u l) := by
  let P := D.cleanModel h.single h.drift h.field
  have loc : ContourSpinCost.Local (energy D) u.q (D.bareSite l) := by
    cases l with
    | inl j =>
      exact ContourSpinCost.local_of_checks D.e _ (P.driftChecks j) D.checkLow D.checkHigh
        (P.driftOff j) ((P.driftWidth j).trans_eq h.degree.symm)
    | inr j =>
      exact ContourSpinCost.local_of_checks D.e _ (P.fieldChecks j) D.checkLow D.checkHigh
        (P.fieldOff j) ((P.fieldWidth j).trans_eq h.degree.symm)
  have qp : 0 ≤ u.q := h.degree.symm ▸ Nat.cast_nonneg D.q
  simpa only [Params.A₀,show 2*(u.β/2)*u.q = u.q*u.β by ring] using
    allowed_field (u.β/2) qp loc (bare_sizes D u h l)

omit [Fintype A] [Fintype F] [Nonempty T] in
theorem bath_allowed (β : ℝ) (l : A ⊕ F) :
    Allowed B.energy (β/2) (shortBath B l) (amplitudes (Real.exp (β*Λ)*m) l) := by
  cases l with
  | inl => exact scalar B.energy _
  | inr j =>
    simpa only [show 2*(β/2)*Λ=β*Λ by ring] using
      allowed_field (β/2) B.width (B.support j) (B.bound j)

def slot (u : Params) (x m : ℝ) (l : A ⊕ F) := x * caps u l * amplitudes m l

omit [DecidableEq C] in
theorem slot_sum (u : Params) (h : Conditions D u) (x m : ℝ) :
    (∑ l : A ⊕ F, slot u x m l) = u.M*x*(u.ε+3*u.g*m) := by
  simp only [slot,caps,amplitudes,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    sum_const,card_univ,nsmul_eq_mul,h.siteCount,h.fieldCount,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem forward_bound (u : Params) (h : Conditions D u) :
    ‖(heat (device D B u.τ).H (-(u.β:ℂ))).trace/(WorkNormalization.freeZ B.energy u.β:ℂ)‖ ≤
      (2:ℝ)^u.M * Real.exp (u.β*(u.M*1*(u.ε+3*u.g*m))) := by
  have hb := h.time.trans h.strip
  let E := energy D
  have spinZ : WorkNormalization.freeZ E u.β ≤ (2:ℝ)^u.M := by
    have ep (i) : 0 ≤ E i := by
      simp only [E,energy,Finset.sum_apply]
      exact sum_nonneg (fun j _ => D.checkLow j i)
    apply (sum_le_sum (s := univ) (f := fun i => Real.exp (-u.β*E i)) (g := fun _ => 1)
      (fun i _ => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (ep i)))).trans_eq
    simp [Hardware.spin_dimension,h.size,two_mul,pow_add]
  have pos (l : A ⊕ F) : 0 ≤ slot u 1 m l := mul_nonneg
    (mul_nonneg zero_le_one ((norm_nonneg _).trans (bare_sizes D u h l)))
    ((norm_nonneg _).trans (field_sizes B l))
  rw [device_eq,← slot_sum D u h 1 m]
  have result := branch (TensorDynamics.system T (realDiag E) +
    TensorDynamics.reservoir (Space I) (realDiag B.energy)) (fields D B) 1 (-1) hb
    (WorkNormalization.free_pos B.energy u.β) (by positivity : 0 ≤ (2:ℝ)^u.M)
    _ pos
  simp only [mul_neg_one,Matrix.one_mul] at result
  apply result
  intro w s hs
  unfold fields
  rw [split_word,TensorDynamics.free_heat,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,norm_mul,bath_sign]
  have sp := forward_word E D.bareSite hb w s hs
  have ba := forward_word B.energy (fun j : A ⊕ F => -shortBath B j) hb w s hs
  simp only [norm_neg] at ba
  have sp' := sp.trans (mul_le_mul spinZ
    (prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => bare_sizes D u h _))
    (prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity))
  have ba' := ba.trans (mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => field_sizes B _))
    (WorkNormalization.free_pos _ _).le)
  apply (mul_le_mul sp' ba' (norm_nonneg _) ((norm_nonneg _).trans sp')).trans_eq
  simp only [slot,weights,one_mul,Finset.prod_mul_distrib]
  ring


def weight (u : Params) (η : Mat (Space I)) :=
  (η^2) ⊗ₖ ((heat (realDiag B.energy) (-(u.β:ℂ)))^2)

theorem reverse_bound (u : Params) (h : Conditions D u) (η : Mat (Space I))
    (pos : η.PosSemidef) (one : η.trace.re=1) (clean : η * realDiag (energy D) = 0) :
    ‖(weight B u η * heat (device D B u.τ).H (u.β:ℂ)).trace/(WorkNormalization.freeZ B.energy u.β:ℂ)‖ ≤
      Real.exp (u.β*(u.M*u.A₀*(u.ε+3*u.g*(Real.exp (u.β*Λ)*m)))) := by
  have hb := h.time.trans h.strip
  let E := energy D
  let H := realDiag B.energy
  let x := Real.exp (u.β*Λ)*m
  have xp := mul_nonneg (Real.exp_pos (u.β*Λ)).le B.amplitude
  have rp (l : A ⊕ F) : 0 ≤ slot u u.A₀ x l := by
    apply mul_nonneg (mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (bare_sizes D u h l)))
    cases l with
    | inl => exact zero_le_one
    | inr => exact xp
  rw [device_eq,← slot_sum D u h u.A₀ _]
  have result := branch (TensorDynamics.system T (realDiag E) +
    TensorDynamics.reservoir (Space I) H) (fields D B) (weight B u η) 1 hb
    (WorkNormalization.free_pos B.energy u.β) zero_le_one _ rp
  simp only [mul_one,one_mul] at result
  apply result
  intro w s hs
  unfold fields weight
  have cancel : (heat H (-(u.β:ℂ)))^2*heat H (u.β:ℂ) = heat H (-(u.β:ℂ)) := by
    rw [pow_two,Matrix.mul_assoc,BathFrames.heat_add,neg_add_cancel,BathFrames.heat_zero,Matrix.mul_one]
  rw [split_word,TensorDynamics.free_heat,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    cancel_code _ _ clean,cancel,Matrix.trace_kronecker,norm_mul]
  have sp := reverse_word (bare_allowed D u h) w s hs
  have ba := reverse_word (fun l : A ⊕ F => bath_allowed B u.β l) w s hs
  have iden : spinLetters (realDiag E) D.bareSite 1 w s =
      BoundedBathWork.bathWord (realDiag E) D.bareSite 1 w s := by
    simp [spinLetters,BoundedBathWork.bathWord,NativeGaussianWork.timed,spinAt,turn,
      List.map_ofFn,Function.comp_def]
  rw [iden,heat_real]
  have p := CodeWeights.square_psd η pos.isHermitian
  have q := CodeWeights.purity η pos one
  have sp' := (CodeWeights.weighted_trace _ _ p).trans
    ((mul_le_of_le_one_left (norm_nonneg _) q).trans sp)
  have ba' := (ThermalHolder.trace_one_gap B.energy u.β _).trans
    (mul_le_mul_of_nonneg_left ba (WorkNormalization.free_pos B.energy u.β).le)
  apply (mul_le_mul sp' ba' (norm_nonneg _) ((norm_nonneg _).trans sp')).trans_eq
  simp only [slot,weights,Finset.prod_mul_distrib,x]
  exact mul_left_comm _ _ _


def prepared (u : Params) (η : Mat (Space I)) :=
  (WorkNormalization.freeZ B.energy u.β:ℂ)⁻¹ •
    (η ⊗ₖ heat (realDiag B.energy) (-(u.β:ℂ)))

def ell₀ (u : Params) (Λ m : ℝ) :=
  Real.log 2 + u.β*(1+u.A₀)*u.ε + 3*m*(u.β*u.g) +
    3*m*Real.exp (u.β*Λ)*(u.β*u.g*u.A₀)

omit [Fintype A] [Fintype F] [DecidableEq C] [Nonempty T] in
theorem prepared_adj (u : Params) (η : Mat (Space I)) (pos : η.PosSemidef) :
    (prepared B u η)ᴴ = prepared B u η := by
  simp [prepared,Matrix.conjTranspose_smul,CarrierSwap.adj_tensor,pos.isHermitian.eq,
    ThermalHistories.heat_adj _ (diag_adj B.energy),Complex.star_def]

omit [Fintype A] [Fintype F] [DecidableEq C] in
theorem ground_column (η : Mat (Space I)) (one : η.trace.re=1) (clean : η * realDiag (energy D) = 0) :
    ∃ a, (∑ c, D.e c a)=0 := by
  by_contra! non
  have zero : η = 0 := by
    ext i j
    have e := congrFun (congrFun clean i) j
    simp only [realDiag,Matrix.mul_diagonal,energy,Finset.sum_apply,Matrix.zero_apply,
      mul_eq_zero,Complex.ofReal_eq_zero] at e
    exact e.resolve_right (non j)
  simp [zero] at one

/-- Clean encoded density on the same bath used in the joint pulse. -/
theorem clean_moment (u : Params) (h : Conditions D u) (η : Mat (Space I))
    (pos : η.PosSemidef) (one : η.trace.re=1) (clean : η * realDiag (energy D) = 0) :
    let P := device D B u.τ
    Thermal.expect ((prepared B u η)^2) (equilibrium P.H u.β (partition P u.β))⁻¹ ≤
      Real.exp (u.M*ell₀ u Λ m) := by
  obtain ⟨a,_⟩ := ground_column D η one clean
  let H := (device D B u.τ).H
  let Z := partition (device D B u.τ) u.β
  let Zb := WorkNormalization.freeZ B.energy u.β
  have eqZ : (Z:ℂ) = (heat H (-(u.β:ℂ))).trace := by
    apply Complex.conj_eq_iff_re.mp
    change star _=_
    rw [← Matrix.trace_conjTranspose,ThermalHistories.heat_adj _ (hermitian D B u.τ)]
    simp [Complex.star_def]
  have square : (prepared B u η)^2=((Zb:ℂ)⁻¹)^2 • weight B u η := by
    simp only [prepared,weight,Zb,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_kronecker_mul]
  have eq : Thermal.expect ((prepared B u η)^2) (equilibrium H u.β Z)⁻¹ =
      (((heat H (-(u.β:ℂ))).trace/(Zb:ℂ))*((weight B u η * heat H (u.β:ℂ)).trace/(Zb:ℂ))).re := by
    rw [TraceEstimates.inverse_gibbs H u.β Z (partition_pos D B u.τ u.β a).ne',square,Thermal.expect,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul,eqZ]
    apply congrArg Complex.re
    unfold heat
    ring
  dsimp only
  rw [eq]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  apply (mul_le_mul (forward_bound D B u h) (reverse_bound D B u h η pos one clean)
    (norm_nonneg _) (by positivity)).trans_eq
  rw [MomentEstimates.spin_dimension,← Real.exp_add,← Real.exp_add]
  unfold ell₀
  congr 1
  ring

/-- The three Gibbs inputs are all derived for a finite class A bath.
The input may be mixed. No product assumption is made after the first hold. -/
theorem protected_collar (u : Params) (h : Conditions D u) (η : Mat (Space I))
    (pos : η.PosSemidef) (one : η.trace.re=1) (clean : η * realDiag (energy D) = 0)
    (hτ : 0 < u.τ) (phys : Bool) {t : ℝ} (ht : 0 ≤ t) (stop : t ≤ u.τ)
    (finish : phys=true → t=u.τ) {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) :
    let P := device D B u.τ
    Thermal.expect (push (evolution P.H t₂)
      (push (P.X phys t) (push (evolution P.H t₁) (prepared B u η)))) (collar D u) ≤
      Real.sqrt (Real.sqrt 2)*Real.exp
        (-2*((rate u m-2*ell₀ u Λ m-ellP D u.β u.ε u.g u.τ Λ m)/8)*u.M) := by
  obtain ⟨a,code⟩ := ground_column D η one clean
  obtain ⟨adj,sq⟩ := collar_projection (T := T) D u
  exact two_hold_collar D B h.size h.siteCount h.fieldCount (h.time.trans h.strip) h.ep h.gp
    h.drift h.field hτ phys ht stop finish a code _ _ (prepared_adj B u η pos) adj sq
    (clean_moment D B u h η pos one clean) (joint_tail D B u h a code) h₁ h₂

end
end MemoryProofs.BoundedClean

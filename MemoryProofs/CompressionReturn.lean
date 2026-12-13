import MemoryProofs.CompressionDuhamel
import MemoryProofs.CSSComponentLeakage

namespace MemoryProofs.CompressionReturn
open Matrix MeasureTheory Thermal Gibbs CompressionDuhamel
open CSSComponentCompression CSSComponentLeakage
open scoped Classical Matrix.L2OpNorm Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {J R : Type*} [Fintype J] [Fintype R]

theorem evolution_neg (H : Mat J) (t : ℝ) : evolution (-H) t=evolution H (-t) := by
  simp [evolution,Complex.ofReal_neg,neg_mul,smul_neg,neg_smul]

/-- Backwards evolution uses positive elapsed duration with the
occupation measured along the backwards orbit. -/
theorem backwards_error (H P : Mat J) (hH : Hᴴ=H) (hP : Pᴴ=P) (pp : P*P=P)
    (Y : Matrix J R ℂ) {t : ℝ} (ht : 0≤t) :
    ‖P*evolution H (-t)*Y-evolution (P*H*P) (-t)*P*Y‖≤
      ‖P*H*(1-P)‖ * (∫ s in (0:ℝ)..t, ‖(1-P)*(evolution H (-s)*Y)‖) := by
  have hn : (-H)ᴴ= -H := by rw [Matrix.conjTranspose_neg,hH]
  have h := projected_error (-H) P hn hP pp Y ht
  simpa only [evolution_neg,Matrix.mul_neg,Matrix.neg_mul,norm_neg] using h

variable (H P : Mat J)
local notation "Q" => (1-P)

omit [Fintype R] in
private theorem high_cont (Y : Matrix J R ℂ) : Continuous (fun s : ℝ => Q*(evolution H s*Y)) := by
  simp_rw [← Matrix.mul_assoc]
  exact (SwapTransport.rightColumn Y).continuous.comp (continuous_const.mul (evolution_continuous H))

set_option maxHeartbeats 4300000 in
/-- The high component starts at zero for supported input and can
grow at most linearly with the off-diagonal block out of the band. -/
theorem high_amplitude_linear (hH : Hᴴ=H) (hP : Pᴴ=P) (pp : P*P=P)
    (Y : Matrix J R ℂ) (entry : P*Y=Y) {t : ℝ} (ht : 0≤t) :
    ‖Q*(evolution H t*Y)‖≤‖Q*H*P‖*t*‖Y‖ := by
  have hQ : Qᴴ=Q := by simp [Matrix.conjTranspose_sub,hP]
  have QY : Q*Y=0 := by rw [Matrix.sub_mul,Matrix.one_mul,entry,sub_self]
  have compl : (1-Q : Mat J)=P := by abel
  have h := projected_error H Q hH hQ (complement_idempotent P pp) Y ht
  rw [compl, Matrix.mul_assoc (evolution (Q*H*Q) t) Q, QY, Matrix.mul_zero, sub_zero] at h
  have normP := projection_norm P hP pp
  have cont : Continuous (fun s : ℝ => P*(evolution H s*Y)) := by
    simp_rw [← Matrix.mul_assoc]
    exact (SwapTransport.rightColumn Y).continuous.comp
      (continuous_const.mul (evolution_continuous H))
  have point (s : ℝ) : ‖P*(evolution H s*Y)‖≤‖Y‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) normP).trans ?_)
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((SwapTransport.hold H hH).norm_u s))
  have integrate : (∫ s in (0:ℝ)..t, ‖P*(evolution H s*Y)‖)≤t*‖Y‖ := by
    calc
      _ ≤ ∫ _ in (0:ℝ)..t, ‖Y‖ :=
        intervalIntegral.integral_mono_on ht (cont.norm.intervalIntegrable 0 t)
          (continuous_const.intervalIntegrable 0 t) (fun s _ => point s)
      _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have join := mul_le_mul_of_nonneg_left integrate (norm_nonneg (Q*H*P))
  rw [Matrix.mul_assoc] at h
  exact (h.trans join).trans_eq (mul_assoc _ _ _).symm

/-- There is a quadratic return cost for initial data supported
in the low band. The two off-diagonal blocks are retained separately. -/
theorem projected_return_quadratic (hH : Hᴴ=H) (hP : Pᴴ=P) (pp : P*P=P)
    (Y : Matrix J R ℂ) (entry : P*Y=Y) {t : ℝ} (ht : 0≤t) :
    ‖P*evolution H t*Y-evolution (P*H*P) t*Y‖ ≤
      (t^2/2)*‖P*H*Q‖*‖Q*H*P‖*‖Y‖ := by
  have h := projected_error H P hH hP pp Y ht
  rw [Matrix.mul_assoc (evolution (P*H*P) t) P,entry] at h
  have bound : (∫ s in (0:ℝ)..t, ‖Q*(evolution H s*Y)‖)≤(t^2/2)*‖Q*H*P‖*‖Y‖ := by
    have cont : Continuous (fun s : ℝ => ‖Q*H*P‖*s*‖Y‖) := by fun_prop
    calc
      _ ≤ ∫ s in (0:ℝ)..t, ‖Q*H*P‖*s*‖Y‖ :=
        intervalIntegral.integral_mono_on ht ((high_cont H P Y).norm.intervalIntegrable 0 t)
          (cont.intervalIntegrable 0 t) (fun s hs => high_amplitude_linear H P hH hP pp Y entry hs.1)
      _ = _ := by
        simp_rw [show ∀ s : ℝ, ‖Q*H*P‖*s*‖Y‖=(‖Q*H*P‖*‖Y‖)*s from fun s => by ring]
        rw [intervalIntegral.integral_const_mul,integral_id]
        ring
  exact (h.trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))).trans_eq (by ring)

section Component
open Barrier CSSSyndromePath
variable {I X Z : Type*} [Fintype I] [Fintype X] [Fintype Z]
variable (hx : Bits I →+ Bits X) (hz : Bits I →+ Bits Z)
variable (label : J → State hx hz) (wz wx : ℕ) (E : ℝ)

local notation "lo" => low hx hz label E
local notation "co" => component hx hz label wz wx E
local notation "off" => (fun i => lo i ∧ ¬ co i)
local notation "Pc" => selector co
local notation "Pl" => selector lo
local notation "Pd" => selector off
local notation "Qh" => selector (fun i => ¬ lo i)

omit [Fintype J] in
theorem selector_hermitian (p : J → Prop) : (selector p)ᴴ=selector p := by
  unfold selector
  rw [Matrix.diagonal_conjTranspose]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : p i <;> simp [h]

omit [Fintype I] in
private theorem same_high : (1-Pl : Mat J)=Qh := by
  have h : Pl + Qh = (1:Mat J) := selector_compl lo
  exact sub_eq_of_eq_add' h.symm

private theorem low_component : Pl*Pc=Pc := by
  have flip : Pl*Pc=Pc*Pl := by simp only [selector,Matrix.diagonal_mul_diagonal,mul_comm]
  exact flip.trans (selector_mul_subset co lo (fun _ h => h.1))

/-- The other low components see only the error between the full
projected orbit and the compressed one. The compressed orbit has
zero amplitude there by the matrix-element step theorem. -/
theorem disconnected_error (A : Mat J) (localA : LocalEntries hx hz label wz wx A)
    (Y : Matrix J R ℂ) (t : ℝ) :
    ‖Pd * evolution A t * (Pc*Y)‖≤
      ‖Pl*evolution A t*(Pc*Y)-evolution (Pl*A*Pl) t*Pl*(Pc*Y)‖ := by
  let U := evolution A t
  let V := evolution (Pl*A*Pl) t
  let y := Pc*Y
  have comm : Commute V Pc := by
    unfold V evolution
    exact ((compressed_commute hx hz label wz wx E localA).smul_left _).exp_left ℂ
  have dp : Pd*Pl=Pd := selector_mul_subset off lo (fun _ h => h.1)
  have dc : Pd*Pc=0 := selector_mul_disjoint off co (fun _ h => h.2)
  have inLow : Pl*y=y := by unfold y; rw [← Matrix.mul_assoc,low_component hx hz label wz wx E]
  have z : Pd*(V*Pl*y)=0 := by
    rw [Matrix.mul_assoc V, inLow]
    unfold y
    rw [← Matrix.mul_assoc V,comm.eq,← Matrix.mul_assoc Pd,← Matrix.mul_assoc Pd,dc,Matrix.zero_mul,Matrix.zero_mul]
  have eq : Pd*(Pl*U*y-V*Pl*y)=Pd*U*y := by
    rw [Matrix.mul_sub,z,sub_zero,← Matrix.mul_assoc Pd,← Matrix.mul_assoc Pd,dp]
  change ‖Pd*U*y‖≤‖Pl*U*y-V*Pl*y‖
  rw [← eq]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (selector_norm off))

theorem disconnected_integral (A : Mat J) (hA : Aᴴ=A)
    (localA : LocalEntries hx hz label wz wx A) (Y : Matrix J R ℂ) {t : ℝ} (ht : 0≤t) :
    ‖Pd*evolution A t*(Pc*Y)‖≤‖Pl*A*Qh‖*
      (∫ s in (0:ℝ)..t, ‖Qh*(evolution A s*(Pc*Y))‖) := by
  have h := projected_error A Pl hA (selector_hermitian lo) (selector_square lo) (Pc*Y) ht
  rw [same_high hx hz label E] at h
  exact (disconnected_error hx hz label wz wx E A localA Y t).trans h

theorem disconnected_integral_squared (A : Mat J) (hA : Aᴴ=A)
    (localA : LocalEntries hx hz label wz wx A) (Y : Matrix J R ℂ) {t : ℝ} (ht : 0≤t) :
    ‖Pd*evolution A t*(Pc*Y)‖^2≤t*‖Pl*A*Qh‖^2*
      (∫ s in (0:ℝ)..t, ‖Qh*(evolution A s*(Pc*Y))‖^2) := by
  have h := projected_error_squared A Pl hA (selector_hermitian lo) (selector_square lo) (Pc*Y) ht
  rw [same_high hx hz label E] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (disconnected_error hx hz label wz wx E A localA Y t) 2).trans h

/-- The two leakage estimates for the same actual orbit and the same
entrance projection. Packaging them keeps the instantiated expressions shared. -/
structure BandReturn (A : Mat J) (Y : Matrix J R ℂ) (t : ℝ) : Prop where
  amplitude :
    ‖Pd*evolution A t*(Pc*Y)‖≤‖Pl*A*Qh‖*
      (∫ s in (0:ℝ)..t, ‖Qh*(evolution A s*(Pc*Y))‖)
  squared :
    ‖Pd*evolution A t*(Pc*Y)‖^2≤t*‖Pl*A*Qh‖^2*
      (∫ s in (0:ℝ)..t, ‖Qh*(evolution A s*(Pc*Y))‖^2)

theorem band_return (A : Mat J) (hA : Aᴴ=A)
    (localA : LocalEntries hx hz label wz wx A) (Y : Matrix J R ℂ) {t : ℝ} (ht : 0≤t) :
    BandReturn hx hz label wz wx E A Y t :=
  ⟨disconnected_integral hx hz label wz wx E A hA localA Y ht,
   disconnected_integral_squared hx hz label wz wx E A hA localA Y ht⟩

end Component
end
end MemoryProofs.CompressionReturn

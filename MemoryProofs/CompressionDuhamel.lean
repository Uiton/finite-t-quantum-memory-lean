import MemoryProofs.SwapTransport
import MemoryProofs.ContourIntegrals

namespace MemoryProofs.CompressionDuhamel
open Matrix MeasureTheory Gibbs SwapTransport Thermal
open scoped Matrix.L2OpNorm Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {J R : Type*} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
local instance : NormedAlgebra ℝ (Mat J) := NormedAlgebra.restrictScalars ℝ ℂ (Mat J)
local instance : NormedSpace ℝ (Matrix J R ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix J R ℂ)

variable (H P : Mat J)
local notation "B" => P*H*P
local notation "Q" => (1-P)
local notation "g" => DrivenContour.Chip.negI

omit [DecidableEq J] in
theorem compressed_hermitian (hH : Hᴴ=H) (hP : Pᴴ=P) : Bᴴ=B := by
  simp only [Matrix.conjTranspose_mul,hH,hP,Matrix.mul_assoc]

theorem complement_idempotent (pp : P*P=P) : Q*Q=Q := by
  calc
    _ = 1-P-P+P*P := by noncomm_ring
    _ = _ := by rw [pp]; abel

theorem projection_norm (hP : Pᴴ=P) (pp : P*P=P) : ‖P‖≤1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hP,pp] at h
  by_contra! hgt
  have e := mul_lt_mul_of_pos_right hgt (zero_lt_one.trans hgt)
  rw [one_mul] at e
  exact e.ne h

theorem evolution_continuous {L : Type*} [Fintype L] [DecidableEq L]
    (A : Mat L) : Continuous (evolution A) := by
  unfold evolution
  apply (NormedSpace.exp_continuous (𝕂:=ℂ)).comp
  fun_prop

omit [DecidableEq J] in
private theorem adjoint_continuous : Continuous (fun A : Mat J => Aᴴ) :=
  ContourIntegrals.adjoint.continuous

private theorem interaction_deriv (hH : Hᴴ=H) (hP : Pᴴ=P) (pp : P*P=P) (s : ℝ) :
    HasDerivAt (fun r => (evolution B r)ᴴ * P * evolution H r)
      ((evolution B s)ᴴ * (g • (P*H*Q)) * evolution H s) s := by
  let V := hold B (compressed_hermitian H P hH hP)
  let U := hold H hH
  have h := ((V.backward s).mul_const P).mul (U.forward s)
  change HasDerivAt (fun r => (evolution B r)ᴴ * P * evolution H r)
    (((-((evolution B s)ᴴ*(g • B)))*P)*evolution H s +
      ((evolution B s)ᴴ*P)*((g • H)*evolution H s)) s at h
  convert h using 1
  have split : P*H*Q=P*H-B := by simp [Matrix.mul_sub]
  simp only [split,smul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.neg_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P P (evolution H s),pp]
  abel

/-- Real-time variation of constants for the projected orbit, with
a free rectangular input column. The time integral is oriented from
zero to the endpoint. -/
theorem interaction_identity (hH : Hᴴ=H) (hP : Pᴴ=P) (pp : P*P=P)
    (Y : Matrix J R ℂ) (t : ℝ) :
    (∫ s in (0:ℝ)..t,
      (evolution B s)ᴴ * ((g • (P*H*Q)) * (Q*(evolution H s*Y)))) =
      (evolution B t)ᴴ*P*evolution H t*Y-P*Y := by
  let f (s : ℝ) := (evolution B s)ᴴ*P*evolution H s*Y
  let rhs (s : ℝ) := (evolution B s)ᴴ * ((g • (P*H*Q)) * (Q*(evolution H s*Y)))
  have der (s : ℝ) : HasDerivAt f (rhs s) s := by
    have d := (rightColumn Y).hasFDerivAt.comp_hasDerivAt s (interaction_deriv H P hH hP pp s)
    change HasDerivAt f (((evolution B s)ᴴ * (g • (P*H*Q)) * evolution H s)*Y) s at d
    convert d using 1
    unfold rhs
    have idem : (g • (P*H*Q))*Q=g • (P*H*Q) := by
      rw [Matrix.smul_mul g (P*H*Q) Q,Matrix.mul_assoc (P*H) Q Q,complement_idempotent P pp]
    rw [← Matrix.mul_assoc (g • (P*H*Q)) Q,idem]
    simp only [Matrix.mul_assoc]
  have contAdj : Continuous (fun s : ℝ => (evolution B s)ᴴ) :=
    adjoint_continuous.comp (evolution_continuous B)
  have cont : Continuous rhs := by
    -- Associate the rectangular factor on the right before applying continuity.
    have eq : rhs = fun s => ((evolution B s)ᴴ*(g • (P*H*Q))*Q*evolution H s)*Y := by
      funext s
      simp only [rhs,Matrix.mul_assoc]
    rw [eq]
    exact (rightColumn Y).continuous.comp (((contAdj.mul continuous_const).mul continuous_const).mul
      (evolution_continuous H))
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s)
    (cont.intervalIntegrable 0 t)
  change (∫ s in (0:ℝ)..t,rhs s)=f t-f 0 at eq
  simpa only [rhs,f,evolution,Complex.ofReal_zero,neg_zero,zero_mul,zero_smul,
    NormedSpace.exp_zero,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using eq

omit [Fintype R] [DecidableEq R] in
private theorem high_continuous (Y : Matrix J R ℂ) :
    Continuous (fun s : ℝ => Q*(evolution H s*Y)) := by
  simp_rw [← Matrix.mul_assoc]
  exact (rightColumn Y).continuous.comp (continuous_const.mul (evolution_continuous H))

/-- The derivative in the compressed interaction picture sees the
actual evolving complementary component. No invariance of the
uncompressed orbit is an input. -/
theorem projected_error (hH : Hᴴ=H) (hP : Pᴴ=P) (pp : P*P=P)
    (Y : Matrix J R ℂ) {t : ℝ} (ht : 0≤t) :
    ‖P*evolution H t*Y-evolution B t*P*Y‖≤
      ‖P*H*Q‖ * (∫ s in (0:ℝ)..t, ‖Q*(evolution H s*Y)‖) := by
  let F (s : ℝ) := (evolution B s)ᴴ * ((g • (P*H*Q)) * (Q*(evolution H s*Y)))
  let V := hold B (compressed_hermitian H P hH hP)
  have inv : evolution B t*(evolution B t)ᴴ=1 := V.inverse t
  have trans : P*evolution H t*Y-evolution B t*P*Y =
      evolution B t * ((evolution B t)ᴴ*P*evolution H t*Y-P*Y) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc _ P Y]
    have eq : evolution B t*((evolution B t)ᴴ*P*evolution H t*Y)=P*evolution H t*Y := by
      calc
        _ = (evolution B t*(evolution B t)ᴴ)*P*evolution H t*Y := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [inv,Matrix.one_mul]
    rw [eq]
  have cont : Continuous F := by
    have ide : F = fun s => ((evolution B s)ᴴ*(g • (P*H*Q))*Q*evolution H s)*Y := by
      funext s; simp only [F,Matrix.mul_assoc]
    rw [ide]
    exact (rightColumn Y).continuous.comp
      (((adjoint_continuous.comp (evolution_continuous B)).mul
        continuous_const).mul continuous_const |>.mul (evolution_continuous H))
  have point (s : ℝ) : ‖F s‖ ≤ ‖P*H*Q‖*‖Q*(evolution H s*Y)‖ := by
    unfold F
    have a : ‖(evolution B s)ᴴ‖≤1 := V.norm_back s
    have b : ‖g • (P*H*Q)‖=‖P*H*Q‖ := by simp [DrivenContour.Chip.negI,norm_smul]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) a).trans (by
      rw [← b]; exact Matrix.l2_opNorm_mul _ _)
  rw [trans,← interaction_identity H P hH hP pp Y t]
  change ‖evolution B t * (∫ s in (0:ℝ)..t, F s)‖≤_
  calc
    _ ≤ ‖∫ s in (0:ℝ)..t, F s‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (V.norm_u t))
    _ ≤ ∫ s in (0:ℝ)..t, ‖F s‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0:ℝ)..t, ‖P*H*Q‖*‖Q*(evolution H s*Y)‖ :=
      intervalIntegral.integral_mono_on ht (cont.norm.intervalIntegrable 0 t)
        ((continuous_const.mul (high_continuous H P Y).norm).intervalIntegrable 0 t)
        (fun s _ => point s)
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- An elementary interval Cauchy–Schwarz bound, obtained by
integrating the square of the centered function. -/
theorem integral_square_bound (f : ℝ → ℝ) (hf : Continuous f) {t : ℝ} (ht : 0≤t) :
    (∫ s in (0:ℝ)..t, f s)^2≤t*(∫ s in (0:ℝ)..t, (f s)^2) := by
  rcases ht.eq_or_lt with h|ht
  · subst t
    simp
  let a := ∫ s in (0:ℝ)..t, f s
  let b := ∫ s in (0:ℝ)..t, (f s)^2
  have ident : (∫ s in (0:ℝ)..t, (t*f s-a)^2)=t*(t*b-a^2) := by
    have eq : (fun s : ℝ => (t*f s-a)^2) =
        fun s => t^2*(f s)^2-(2*t*a)*f s+a^2 := by funext s; ring
    rw [eq]
    have d : Continuous (fun s => t^2*(f s)^2-(2*t*a)*f s) :=
      (continuous_const.mul (hf.pow 2)).sub (continuous_const.mul hf)
    rw [intervalIntegral.integral_add (d.intervalIntegrable 0 t)
      (continuous_const.intervalIntegrable 0 t)]
    rw [intervalIntegral.integral_sub ((continuous_const.mul (hf.pow 2)).intervalIntegrable 0 t)
      ((continuous_const.mul hf).intervalIntegrable 0 t)]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,sub_zero]
    change t^2*b-(2*t*a)*a+t*a^2 = _
    ring
  have integ : 0≤∫ s in (0:ℝ)..t, (t*f s-a)^2 :=
    intervalIntegral.integral_nonneg ht.le (fun s _ => sq_nonneg _)
  rw [ident] at integ
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right integ ht)

theorem projected_error_squared (hH : Hᴴ=H) (hP : Pᴴ=P) (pp : P*P=P)
    (Y : Matrix J R ℂ) {t : ℝ} (ht : 0≤t) :
    ‖P*evolution H t*Y-evolution B t*P*Y‖^2≤
      t*‖P*H*Q‖^2*(∫ s in (0:ℝ)..t, ‖Q*(evolution H s*Y)‖^2) := by
  have bound := projected_error H P hH hP pp Y ht
  have cs := integral_square_bound _ (high_continuous H P Y).norm ht
  calc
    _ ≤ (‖P*H*Q‖*(∫ s in (0:ℝ)..t, ‖Q*(evolution H s*Y)‖))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) bound 2
    _ = ‖P*H*Q‖^2*(∫ s in (0:ℝ)..t, ‖Q*(evolution H s*Y)‖)^2 := mul_pow _ _ _
    _ ≤ ‖P*H*Q‖^2*(t*(∫ s in (0:ℝ)..t, ‖Q*(evolution H s*Y)‖^2)) :=
      mul_le_mul_of_nonneg_left cs (sq_nonneg _)
    _ = _ := by ring

end
end MemoryProofs.CompressionDuhamel

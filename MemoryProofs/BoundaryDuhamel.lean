import MemoryProofs.CompressionDuhamel

namespace MemoryProofs.BoundaryDuhamel
open Matrix MeasureTheory Thermal Gibbs SwapTransport CompressionDuhamel
open scoped Matrix.L2OpNorm Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {J R : Type*} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
local instance : NormedAlgebra ℝ (Mat J) := NormedAlgebra.restrictScalars ℝ ℂ (Mat J)
local instance : NormedSpace ℝ (Matrix J R ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix J R ℂ)

variable (A P B : Mat J)
local notation "Q" => (1-P)
local notation "V" => evolution (P*A*P)
local notation "U" => evolution A
local notation "g" => DrivenContour.Chip.negI

/-- A supported coupling permits the smaller projection inside the
forcing term itself, throughout the same full orbit. -/
theorem interaction_boundary (hA : Aᴴ=A) (hP : Pᴴ=P) (pp : P*P=P)
    (bb : B*B=B) (couple : P*A*Q=P*A*B) (Y : Matrix J R ℂ) (t : ℝ) :
    (∫ s in (0:ℝ)..t, (V s)ᴴ*((g • (P*A*B))*(B*(U s*Y)))) =
      (V t)ᴴ*P*U t*Y-P*Y := by
  have original := interaction_identity A P hA hP pp Y t
  have one (s : ℝ) :
      (V s)ᴴ*((g • (P*A*Q))*(Q*(U s*Y))) =
        (V s)ᴴ*((g • (P*A*B))*(B*(U s*Y))) := by
    have q : (g • (P*A*Q))*Q=g • (P*A*Q) := by
      rw [Matrix.smul_mul g (P*A*Q) Q, Matrix.mul_assoc (P*A) Q Q, complement_idempotent P pp]
    have b : (g • (P*A*B))*B=g • (P*A*B) := by
      rw [Matrix.smul_mul g (P*A*B) B, Matrix.mul_assoc (P*A) B B, bb]
    rw [← Matrix.mul_assoc (g • (P*A*Q)) Q, ← Matrix.mul_assoc (g • (P*A*B)) B, q,b,couple]
  simp_rw [one] at original
  exact original

omit [Fintype R] [DecidableEq R] in
theorem boundary_continuous (Y : Matrix J R ℂ) :
    Continuous (fun s : ℝ => B*(U s*Y)) := by
  simp_rw [← Matrix.mul_assoc]
  exact (rightColumn Y).continuous.comp (continuous_const.mul (evolution_continuous A))

/-- The error is controlled by the actual occupation of B. No bound
on the rest of the orthogonal complement is required. -/
theorem boundary_error (hA : Aᴴ=A) (hP : Pᴴ=P) (pp : P*P=P)
    (bb : B*B=B) (couple : P*A*Q=P*A*B) (Y : Matrix J R ℂ) {t : ℝ} (ht : 0≤t) :
    ‖P*U t*Y-V t*P*Y‖≤‖P*A*B‖*(∫ s in (0:ℝ)..t, ‖B*(U s*Y)‖) := by
  let F (s : ℝ) := (V s)ᴴ*((g • (P*A*B))*(B*(U s*Y)))
  let path := hold (P*A*P) (compressed_hermitian A P hA hP)
  have inv : V t*(V t)ᴴ=1 := path.inverse t
  have trans : P*U t*Y-V t*P*Y = V t*((V t)ᴴ*P*U t*Y-P*Y) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc _ P Y]
    have eq : V t*((V t)ᴴ*P*U t*Y)=P*U t*Y := by
      calc
        _ = (V t*(V t)ᴴ)*P*U t*Y := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [inv,Matrix.one_mul]
    rw [eq]
  have cont : Continuous F := by
    have ide : F=fun s => ((V s)ᴴ*(g • (P*A*B))*B*U s)*Y := by
      funext s
      simp only [F,Matrix.mul_assoc]
    have adj : Continuous (fun s : ℝ => (V s)ᴴ) :=
      ContourIntegrals.adjoint.continuous.comp (evolution_continuous (P*A*P))
    rw [ide]
    exact (rightColumn Y).continuous.comp
      (((adj.mul continuous_const).mul continuous_const).mul (evolution_continuous A))
  have point (s : ℝ) : ‖F s‖≤‖P*A*B‖*‖B*(U s*Y)‖ := by
    have coeff : ‖g • (P*A*B)‖=‖P*A*B‖ := by simp [DrivenContour.Chip.negI,norm_smul]
    unfold F
    refine (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (path.norm_back s)).trans ?_)
    rw [← coeff]
    exact Matrix.l2_opNorm_mul _ _
  rw [trans,← interaction_boundary A P B hA hP pp bb couple Y t]
  change ‖V t*(∫ s in (0:ℝ)..t,F s)‖≤_
  calc
    _ ≤ ‖∫ s in (0:ℝ)..t,F s‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (path.norm_u t))
    _ ≤ ∫ s in (0:ℝ)..t,‖F s‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0:ℝ)..t,‖P*A*B‖*‖B*(U s*Y)‖ :=
      intervalIntegral.integral_mono_on ht (cont.norm.intervalIntegrable 0 t)
        ((continuous_const.mul (boundary_continuous A B Y).norm).intervalIntegrable 0 t)
        (fun s _ => point s)
    _ = _ := intervalIntegral.integral_const_mul _ _

theorem boundary_growth (hA : Aᴴ=A) (hP : Pᴴ=P) (pp : P*P=P)
    (bb : B*B=B) (couple : P*A*Q=P*A*B) (Y : Matrix J R ℂ) {t : ℝ} (ht : 0≤t) :
    ‖P*(U t*Y)‖≤‖P*Y‖+‖P*A*B‖*(∫ s in (0:ℝ)..t, ‖B*(U s*Y)‖) := by
  have endpoint : ‖V t*(P*Y)‖≤‖P*Y‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((hold (P*A*P) (compressed_hermitian A P hA hP)).norm_u t))
  have err := boundary_error A P B hA hP pp bb couple Y ht
  rw [Matrix.mul_assoc P (U t) Y,Matrix.mul_assoc (V t) P Y] at err
  calc
    _ ≤ ‖V t*(P*Y)‖+‖P*(U t*Y)-V t*(P*Y)‖ := norm_le_insert' (P*(U t*Y)) (V t*(P*Y))
    _ ≤ _ := add_le_add endpoint err

end
end MemoryProofs.BoundaryDuhamel

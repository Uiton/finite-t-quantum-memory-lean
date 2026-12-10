import MemoryProofs.CleanHardware

namespace MemoryProofs.CleanRegister
open Matrix Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.CleanHardware MemoryProofs.ReverseWords
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section
variable {S I J L : Type*} [Fintype S] [DecidableEq S] [Fintype I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

theorem weaken {K η : Mat S} {A : J → Mat S} {μ : J → Measure ℝ} {β c C : ℝ}
    (h : Estimate K η A μ β c) (cap : c≤C) : Estimate K η A μ β C :=
  ⟨fun m k => (h.finite m k).trans (mul_le_mul_of_nonneg_right cap (sq_nonneg _)),
    h.occupations,h.frequencies,h.upper.trans cap⟩

/-- The same per-site exponent as the clean term in the thermal-work theorem;
the logical dimension of a mixed code register contributes k log 2. -/
theorem qubit_factor (M k : ℕ) (β q ε g vf vr : ℝ) :
    ((2:ℝ)^M/2^k)*Real.exp (exponent M (3*M) β q ε g vf vr)=
      Real.exp (M*MomentEstimates.ellClean β ε (Real.exp (β*q)) g vf vr-k*Real.log 2) := by
  have eq : M*MomentEstimates.ellClean β ε (Real.exp (β*q)) g vf vr-k*Real.log 2 =
      ((M:ℝ)*Real.log 2-(k:ℝ)*Real.log 2)+exponent M (3*M) β q ε g vf vr := by
    unfold MomentEstimates.ellClean MomentEstimates.F exponent
    push_cast; ring
  rw [eq,Real.exp_add,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]

variable [Nonempty S] {q ε g β vf vr : ℝ} (P : Model S I J L q ε g)
variable (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] (bath : Bath μ β vr)
variable (hv : 0≤vf) (forward : ∀ j, (μ j).real Set.univ≤vf) (hg : 0≤g) (j₀ : J)
variable (dimension : Fintype.card S=2^Fintype.card I) (channels : Fintype.card J=3*Fintype.card I)
include bath hv forward hg j₀ dimension channels

/-- S9 clean input for any code density, with the real finite-cutoff Petz
trace and the explicit positive-frequency continuum limit. -/
theorem any_density (η : Mat S) (pos : η.PosSemidef) (one : η.trace.re=1) (clean : η*bare P=0) :
    Estimate (CleanHardware.spin P) η P.interaction μ β
      (Real.exp (Fintype.card I*MomentEstimates.ellClean β ε (Real.exp (β*q)) g vf vr)) := by
  have hard := certify P μ bath hv forward hg j₀ η pos.isHermitian clean
  have p := CodeWeights.purity η pos one
  have h := weaken hard (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (Fintype.card S))) (Real.exp_pos _).le)
  rw [dimension,channels,Nat.cast_pow,Nat.cast_ofNat,mul_one] at h
  have factor := qubit_factor (Fintype.card I) 0 β q ε g vf vr
  simp only [pow_zero,div_one,Nat.cast_zero,zero_mul,sub_zero] at factor
  rw [factor] at h; exact h

/-- S8 mixed-code input for code dimension 2^k. The verified exponent is
M times the S9 clean exponent minus the exact entropy saving k log 2. -/
theorem mixed_register (proj : Mat S) (hp : proj.IsHermitian) (idemp : proj^2=proj) (clean : proj*bare P=0)
    (k : ℕ) (rank : proj.trace.re=(2:ℝ)^k) :
    let η := (((2:ℝ)^k:ℝ):ℂ)⁻¹ • proj
    Estimate (CleanHardware.spin P) η P.interaction μ β
      (Real.exp (Fintype.card I*MomentEstimates.ellClean β ε (Real.exp (β*q)) g vf vr-k*Real.log 2)) := by
  have b := mixed_code P μ bath hv forward hg j₀ proj hp idemp clean rank (by positivity)
  dsimp only at b ⊢
  rw [dimension,channels,Nat.cast_pow,Nat.cast_ofNat,qubit_factor] at b
  exact b

end
end MemoryProofs.CleanRegister

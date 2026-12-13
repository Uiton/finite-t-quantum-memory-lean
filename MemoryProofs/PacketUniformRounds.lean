import MemoryProofs.PacketDensityChoice
import MemoryProofs.PacketCircuitRounds

namespace MemoryProofs.PacketUniformRounds
open MemoryProofs.PacketDensityChoice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

/-- Taking the square root of a uniform exponential probability only
halves its exponent. This estimate also handles different exponents for
the motion, the post-pulse energy and the return. -/
theorem square_root_exponential (a c C : ℝ) (M : ℕ) (ha : 2*c≤a) :
    Real.sqrt (C*Real.exp (-a*M))≤Real.sqrt C*Real.exp (-c*M) := by
  rw [Real.sqrt_mul' C (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [Real.sqrt_eq_rpow,← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) M)
  linarith

/-- Fixed microscopic gate and hold rates multiply the exponentially
small amplitudes by at most a linear factor in chip volume. The initial
warm-band leakage is charged both to the hold and to the restart mask. -/
theorem uniform_rounds (M : ℕ)
    (aGate aHot aHold aReturn sGate sHot sHold sReturn Jgate Jhold : ℝ)
    (cGate : 0<aGate) (cHot : 0<aHot) (cHold : 0<aHold) (cReturn : 0<aReturn)
    (jg : 0≤Jgate) (jh : 0≤Jhold) :
    let c := min aGate (min aHot (min aHold aReturn))/2
    let E := Real.exp (-c*M)
    let g := Real.sqrt (sGate*Real.exp (-aGate*M))
    let v := Real.sqrt (sHot*Real.exp (-aHot*M))
    let h := Real.sqrt (sHold*Real.exp (-aHold*M))
    let r := Real.sqrt (sReturn*Real.exp (-aReturn*M))
    let rate := (Jgate+2)*Real.sqrt sGate+Jhold*(Real.sqrt sHold+Real.sqrt sHot)+
      Real.sqrt sReturn+Real.sqrt sHot
    0<c ∧ 0≤rate ∧
    (Jgate*M+2)*g+Jhold*M*(h+v)+(r+v)≤rate*(1+(M:ℝ))*E := by
  intro c E g v h r rate
  have cp : 0<c := div_pos (lt_min cGate (lt_min cHot (lt_min cHold cReturn))) (by norm_num)
  have m₀ : 0≤(M:ℝ) := Nat.cast_nonneg _
  have cc : 2*c=min aGate (min aHot (min aHold aReturn)) := by unfold c; ring
  have hg : g≤Real.sqrt sGate*E :=
    square_root_exponential aGate c sGate M (cc ▸ min_le_left _ _)
  have hv : v≤Real.sqrt sHot*E :=
    square_root_exponential aHot c sHot M (cc ▸ (min_le_right _ _).trans (min_le_left _ _))
  have hh : h≤Real.sqrt sHold*E :=
    square_root_exponential aHold c sHold M (cc ▸ (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hr : r≤Real.sqrt sReturn*E :=
    square_root_exponential aReturn c sReturn M (cc ▸ (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨cp,by unfold rate; positivity,?_⟩
  have E₀ : 0≤E := (Real.exp_pos _).le
  have g₀ : 0≤Real.sqrt sGate*E := mul_nonneg (Real.sqrt_nonneg _) E₀
  have h₀ : 0≤(Real.sqrt sHold+Real.sqrt sHot)*E := by positivity
  have r₀ : 0≤(Real.sqrt sReturn+Real.sqrt sHot)*E := by positivity
  have gScale : Jgate*M+2≤(Jgate+2)*(1+(M:ℝ)) := by
    nlinarith [mul_nonneg jg m₀]
  have hScale : Jhold*M≤Jhold*(1+(M:ℝ)) := by linarith
  have gOut := (mul_le_mul_of_nonneg_left hg (by positivity : 0≤Jgate*M+2)).trans
    (mul_le_mul_of_nonneg_right gScale g₀)
  have hOut : Jhold*M*(h+v)≤Jhold*(1+(M:ℝ))*((Real.sqrt sHold+Real.sqrt sHot)*E) := by
    have sum := (add_le_add hh hv).trans_eq (by ring :
      Real.sqrt sHold*E+Real.sqrt sHot*E=(Real.sqrt sHold+Real.sqrt sHot)*E)
    exact (mul_le_mul_of_nonneg_left sum (by positivity : 0≤Jhold*M)).trans
      (mul_le_mul_of_nonneg_right hScale h₀)
  have rOut : r+v≤(1+(M:ℝ))*((Real.sqrt sReturn+Real.sqrt sHot)*E) := by
    have sum := (add_le_add hr hv).trans_eq (by ring :
      Real.sqrt sReturn*E+Real.sqrt sHot*E=(Real.sqrt sReturn+Real.sqrt sHot)*E)
    exact sum.trans (le_mul_of_one_le_left r₀ (by linarith))
  exact (add_le_add (add_le_add gOut hOut) rOut).trans_eq (by unfold rate; ring)

/-- The normalization margin required at each restart holds at a fixed
large-size threshold. The proof does not depend on circuit depth. -/
theorem large_size_margin (c C : ℝ) (hc : 0<c) (hC : 0≤C) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, C*(1+(M:ℝ))*Real.exp (-c*M)<1 := by
  obtain ⟨M₀,h⟩ := reference_slack c c c 1 C 1 hc hc hc zero_lt_one
  refine ⟨M₀,fun M hM => ?_⟩
  have second := h M hM
  have add := mul_nonneg hC (Real.exp_pos (-c*M)).le
  nlinarith

section Circuit
open Matrix MemoryProofs.Thermal MemoryProofs.CarrierSwap MemoryProofs.ReducedChannel
open MemoryProofs.OperationalLimit
open scoped Matrix.L2OpNorm ComplexConjugate

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

/-- With the physical pulse, heated-band and hold probabilities supplied,
the exact multi-layer sequence has the capped extensive diamond estimate
with the same c and C for every depth. The hypotheses are required on
all normalized safe comparison columns. -/
theorem circuit_from_exponential_collars (base : L)
    (P H : ℕ → Mat (L × B)) (G : ℕ → Mat L) (D M : ℕ)
    (χ : B → ℂ) (safe : B → Bool) (mχ : mass χ=1)
    (bχ : ∀ b, safe b=false → χ b=0)
    (uP : ∀ j<D, (P j)ᴴ*P j=1) (uH : ∀ j<D, (H j)ᴴ*H j=1)
    (uG : ∀ j<D, (G j)ᴴ*G j=1)
    (aGate aHot aHold aReturn sGate sHot sHold sReturn Jgate Jhold : ℝ)
    (cGate : 0<aGate) (cHot : 0<aHot) (cHold : 0<aHold) (cReturn : 0<aReturn)
    (jg : 0≤Jgate) (jh : 0≤Jhold) :
    let c := min aGate (min aHot (min aHold aReturn))/2
    let rate := (Jgate+2)*Real.sqrt sGate+Jhold*(Real.sqrt sHold+Real.sqrt sHot)+
      Real.sqrt sReturn+Real.sqrt sHot
    let energyp := Real.exp (-c*M)
    let gateLeak := Real.sqrt (sGate*Real.exp (-aGate*M))
    let inputLeak := Real.sqrt (sHot*Real.exp (-aHot*M))
    let holdLeak := Real.sqrt (sHold*Real.exp (-aHold*M))
    let retLeak := Real.sqrt (sReturn*Real.exp (-aReturn*M))
    let eg := (Jgate*M+2)*gateLeak
    let eh := Jhold*M*(holdLeak+inputLeak)
    let er := retLeak+inputLeak
    rate*(1+(M:ℝ))*energyp<1 →
    (∀ j<D, ∀ v : B → ℂ, mass v=1 → (∀ b, safe b=false → v b=0) →
      let C := prep L (MemoryProofs.PacketSwapExtraction.fixedColumn base v)
      let T := twist (B := B) (G j)
      ‖(lift L (P j)*swap-T*lift L (P j))*C‖≤eg ∧
      ‖(lift L (H j)*T-T*lift L (H j))*(lift L (P j)*C)‖≤eh ∧
      ‖(1-Diagonal.realDiag (fun i : L × B => if safe i.2 then 1 else 0))*
        (H j*P j*prep L v)‖≤er) →
    let run : ℕ → Dilation L L B := Nat.rec (prep L χ) (fun j v => H j*P j*v)
    let gate : ℕ → Mat L := Nat.rec 1 (fun j v => G j*v)
    diamond (reduced (run D)-(fun i j a b => gate D a i*conj (gate D b j))) ≤
      min 2 (4*rate*(D:ℝ)*(1+(M:ℝ))*energyp) := by
  intro c rate energyp gateLeak inputLeak holdLeak retLeak eg eh er hm estimate run gate
  obtain ⟨_,_,bound⟩ := uniform_rounds M aGate aHot aHold aReturn sGate sHot sHold sReturn
    Jgate Jhold cGate cHot cHold cReturn jg jh
  have h : eg+eh+er≤rate*(1+(M:ℝ))*energyp := bound
  have H₀ := MemoryProofs.PacketCircuitRounds.circuit_from_swaps base P H G D χ safe mχ bχ uP uH uG
    eg eh er (h.trans_lt hm) estimate
  refine H₀.trans (min_le_min le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤4*(D:ℝ))).trans_eq (by ring)

end Circuit
end
end MemoryProofs.PacketUniformRounds

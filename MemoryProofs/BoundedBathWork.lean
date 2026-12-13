import MemoryProofs.NativeCNOTCollar
import MemoryProofs.BoundedThermalStrip

namespace MemoryProofs.BoundedBathWork
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.BranchExpansion
open MemoryProofs.DrivenContour MemoryProofs.LabelledDyson MemoryProofs.Dyson
open MemoryProofs.WorkSamples MemoryProofs.NativeWorkSum MemoryProofs.NativeGaussianWork
open MemoryProofs.Diagonal MemoryProofs.BathFrames
open scoped Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {T : Type*} [Fintype T] [DecidableEq T]

omit [Fintype T] in
theorem diag_adj (E : T → ℝ) : (realDiag E).IsHermitian := by
  change (realDiag E)ᴴ = realDiag E
  ext i j
  by_cases h : i=j
  · subst j
    simpa only [realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq] using Complex.conj_ofReal (E i)
  · simp [realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,Ne.symm h]

theorem heat_real (E : T → ℝ) (s : ℝ) :
    heat (realDiag E) (-(s:ℂ)) = SpinWords.heat E s := by
  rw [BoxOscillator.diagonal_heat]
  unfold SpinWords.heat realDiag
  apply congrArg Matrix.diagonal
  funext i
  rw [← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_exp]

def turn (H : Mat T) (z : ℂ) (A : Mat T) := heat H z * A * heat H (-z)

theorem turn_add (H : Mat T) (z w : ℂ) (A : Mat T) :
    turn H z (turn H w A) = turn H (z+w) A := by
  simp only [turn,← Matrix.mul_assoc,heat_add]
  rw [Matrix.mul_assoc _ (heat H (-w)),heat_add,show -w+-z = -(z+w) by ring]

theorem turn_mul (H : Mat T) (z : ℂ) (A B : Mat T) :
    turn H z (A*B) = turn H z A * turn H z B := by
  simp only [turn,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (heat H (-z)),heat_add,neg_add_cancel,heat_zero,Matrix.one_mul]

theorem turn_one (H : Mat T) (z : ℂ) : turn H z 1 = 1 := by
  simp [turn,heat_add,heat_zero]

theorem turn_zero (H : Mat T) (A : Mat T) : turn H 0 A = A := by
  simp [turn,heat_zero]

def Allowed (E : T → ℝ) (β : ℝ) (A : Mat T) (r : ℝ) : Prop :=
  ∀ z : ℂ, |z.re| ≤ 2*β → ‖turn (realDiag E) z A‖ ≤ r

theorem scalar (E : T → ℝ) (β : ℝ) : Allowed E β 1 1 := by
  intro z _
  rw [turn_one]
  exact norm_unitary_le (by simp)

/-- Each field may have a different commuting remote energy. Only the
width of its incident part enters the cost, even for complex times. -/
theorem allowed_field {E : T → ℝ} {Λ m : ℝ} (β : ℝ) {A : Mat T}
    (hl : 0 ≤ Λ) (loc : ContourSpinCost.Local E Λ A) (ha : ‖A‖ ≤ m) :
    Allowed E β A (Real.exp (2*β*Λ)*m) := by
  intro z hz
  let H := realDiag E
  let w : ℂ := ⟨0,z.im⟩
  have sw : star w = -w := by apply Complex.ext <;> simp [w,Complex.star_def]
  have adj : (heat H w)ᴴ = heat H (-w) := by rw [ThermalHistories.heat_adj _ (diag_adj E),sw]
  have un : (heat H w)ᴴ * heat H w = 1 := by rw [adj,heat_add,neg_add_cancel,heat_zero]
  have iso (X : Mat T) : ‖turn H w X‖ = ‖X‖ := by
    rw [turn,← adj,Sylvester.right_norm (by simpa using un),Sylvester.left_norm un]
  have re : turn H (z.re:ℂ) A = SpinWords.rotate E z.re A := by
    unfold turn SpinWords.rotate H
    rw [← heat_real,← heat_real,Complex.ofReal_neg,neg_neg]
  have split : w + (z.re:ℂ) = z := by apply Complex.ext <;> simp [w]
  change ‖turn H z A‖ ≤ _
  rw [← split,← turn_add,iso,re]
  obtain ⟨u,v,rfl,h₁,h₂,h₃⟩ := loc
  exact (SpinWords.local_norm u v z.re Λ A h₁ h₂ h₃).trans
    (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz hl)) ha
      (norm_nonneg _) (Real.exp_pos _).le)

variable {L : Type*}

def bathWord (H : Mat T) (B : L → Mat T) (z : ℂ) (w : History L) (s : Fin w.1 → ℝ) :=
  (List.ofFn fun i => turn H (-((s i:ℂ)*z)) (B (w.2 i))).prod

private theorem prod_bound (H : Mat T) (y : ℂ) {n : ℕ} (f : Fin n → Mat T) (r : Fin n → ℝ)
    (cap : ∀ i, ‖turn H y (f i)‖ ≤ r i) :
    ‖turn H y (List.ofFn f).prod‖ ≤ ∏ i, r i := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil,turn_one,Fin.prod_univ_zero]
    exact norm_unitary_le (by simp)
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,turn_mul,Fin.prod_univ_succ]
    exact (Matrix.l2_opNorm_mul ..).trans (mul_le_mul (cap 0)
      (ih _ _ (fun i => cap i.succ)) (norm_nonneg _) ((norm_nonneg _).trans (cap 0)))

theorem word_cap {E : T → ℝ} {B : L → Mat T} {r : L → ℝ} {β : ℝ}
    (cap : ∀ l, Allowed E β (B l) (r l)) (z y : ℂ) (w : History L) (s : Fin w.1 → ℝ)
    (strip : ∀ i, |(y + -((s i:ℂ)*z)).re| ≤ 2*β) :
    ‖turn (realDiag E) y (bathWord (realDiag E) B z w s)‖ ≤ weights r w := by
  apply prod_bound
  intro i
  rw [turn_add]
  exact cap _ _ (strip i)


/-- Slide one free heat factor through the adjointed real branch. The
positive heat at the endpoint cancels exactly, leaving one free Gibbs gap. -/
theorem slide (H : Mat T) (hh : H.IsHermitian) (β t : ℝ) (phys : Bool) (A B C D : Mat T) :
    let U := spinEndpoint H phys t
    heat H (-(2*β:ℂ))*A*Bᴴ*(Uᴴ*heat H (β:ℂ))*C*U*D =
      heat H (-(β:ℂ)) * (turn H (-(β:ℂ)) A * (turn H (β:ℂ) B)ᴴ * Uᴴ * C * U * D) := by
  dsimp only
  have comm : (spinEndpoint H phys t)ᴴ*heat H (β:ℂ) =
      heat H (β:ℂ)*(spinEndpoint H phys t)ᴴ := by
    cases phys
    · simp [spinEndpoint]
    · simp only [spinEndpoint,if_true,Chip.evolution_as_heat,ThermalHistories.heat_adj _ hh,heat_add]
      rw [add_comm]
  have adj : (turn H (β:ℂ) B)ᴴ = turn H (-(β:ℂ)) Bᴴ := by
    simp [turn,Matrix.conjTranspose_mul,ThermalHistories.heat_adj _ hh,Complex.star_def,Matrix.mul_assoc]
  rw [comm,adj,← turn_mul,turn,neg_neg]
  simp only [← Matrix.mul_assoc,heat_add,show -(β:ℂ)+ -β = -(2*β:ℂ) by ring]

variable {C : Type*}

def bathTrace (H : Mat T) (B : L → Mat T) (phys : Bool) (β t : ℝ)
    (w : Chip.Quad L C) (a : Fin w.1.1.1.1 → ℝ) (b : Fin w.1.1.2.1 → ℝ)
    (c : Fin w.1.2.1 → ℝ) (d : Fin w.2.1 → ℝ) :=
  let Y := Sum.elim (fun _ : C => (1 : Mat T)) B
  let U := spinEndpoint H phys t
  (heat H (-(2*β:ℂ))*bathWord H B (-1) w.1.1.1 a*(bathWord H Y Chip.negI w.1.1.2 b)ᴴ*
    (Uᴴ*heat H (β:ℂ))*bathWord H B 1 w.1.2 c*U*bathWord H Y Chip.negI w.2 d).trace

private theorem step {A B : Mat T} {r s : ℝ} (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ s) :
    ‖A*B‖ ≤ r*s :=
  (Matrix.l2_opNorm_mul ..).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- Bound the complete ordered trace by the free partition of this same
bath and the four products of local rates. Real times are unrestricted. -/
theorem bath_trace_cap {E : T → ℝ} {B : L → Mat T} {r : L → ℝ} {β : ℝ} [Nonempty T]
    (hb : 0 ≤ β) (cap : ∀ l, Allowed E β (B l) (r l)) (phys : Bool) (t : ℝ)
    (w : Chip.Quad L C) (a : Fin w.1.1.1.1 → ℝ) (b : Fin w.1.1.2.1 → ℝ)
    (c : Fin w.1.2.1 → ℝ) (d : Fin w.2.1 → ℝ)
    (ha : OrderedIntegrals.Ordered (2*β) a) (hc : OrderedIntegrals.Ordered β c) :
    ‖bathTrace (realDiag E) B phys β t w a b c d‖ ≤
      WorkNormalization.freeZ E β * wordWeight r (Sum.elim (fun _ : C => 1) r) w := by
  let Y := Sum.elim (fun _ : C => (1 : Mat T)) B
  let s := Sum.elim (fun _ : C => (1 : ℝ)) r
  have cp (l) : Allowed E β (Y l) (s l) := by
    cases l with
    | inl => exact scalar E β
    | inr j => exact cap j
  have aa := word_cap cap (-1) (-(β:ℂ)) w.1.1.1 a (by
    intro i; simp only [mul_neg_one,neg_neg,Complex.add_re,Complex.neg_re,Complex.ofReal_re]
    exact abs_le.mpr ⟨by linarith [(ha.2 i).1],by linarith [(ha.2 i).2]⟩)
  have bb := word_cap cp Chip.negI (β:ℂ) w.1.1.2 b (by
    intro i; simp [Chip.negI,abs_of_nonneg hb]; linarith)
  have cc := word_cap cap 1 0 w.1.2 c (by
    intro i; simp [abs_of_nonneg (hc.2 i).1]; linarith [(hc.2 i).2])
  have dd := word_cap cp Chip.negI 0 w.2 d (by intro i; simp [Chip.negI]; positivity)
  rw [turn_zero] at cc dd
  have u : spinEndpoint (realDiag E) phys t * (spinEndpoint (realDiag E) phys t)ᴴ = 1 := by
    cases phys
    · simp [spinEndpoint]
    · exact evolution_unitary _ (diag_adj E) t
  dsimp only [bathTrace,wordWeight]
  rw [slide _ (diag_adj E),heat_real]
  apply (ThermalHolder.trace_one_gap ..).trans
  apply mul_le_mul_of_nonneg_left _ (WorkNormalization.free_pos E β).le
  apply step _ dd
  rw [Sylvester.right_norm u]
  apply step _ cc
  rw [Sylvester.right_norm (by simpa using mul_eq_one_comm.mp u)]
  apply step aa
  rw [Matrix.l2_opNorm_conjTranspose]
  exact bb


variable {S A F : Type*} [Fintype S] [DecidableEq S]

def spinLetters (K : Mat S) (X : L → Mat S) (z : ℂ) (w : History L) (s : Fin w.1 → ℝ) :=
  ((timed w s).map fun p => spinAt K (X p.1) z p.2).prod

theorem split_word (K : Mat S) (H : Mat T) (X : L → Mat S) (B : L → Mat T)
    (z : ℂ) (w : History L) (s : Fin w.1 → ℝ) :
    letters (translated (z • (TensorDynamics.system T K + TensorDynamics.reservoir S H))
      (fun j => z • (X j ⊗ₖ B j))) w s =
      spinLetters K X z w s ⊗ₖ bathWord H B z w s := by
  have slot (j : L) (u : ℝ) :
      translated (z • (TensorDynamics.system T K + TensorDynamics.reservoir S H))
        (fun j => z • (X j ⊗ₖ B j)) j u =
        spinAt K (X j) z u ⊗ₖ turn H (-((u:ℂ)*z)) (B j) := by
    simp only [translated,spinAt,turn,neg_neg]
    rw [← neg_smul,scaled_prop,scaled_prop,mul_neg,TensorDynamics.free_heat,
      TensorDynamics.free_heat,← Matrix.smul_kronecker,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  have split := TensorDynamics.word (List.ofFn fun i =>
    (spinAt K (X (w.2 i)) z (s i),turn H (-((s i:ℂ)*z)) (B (w.2 i))))
  simpa only [letters,slot,spinLetters,timed,bathWord,List.map_ofFn,Function.comp_def] using split

variable [Fintype C]

/-- Exact tensor separation at fixed labels and simplex coordinates, before
taking norms. The same two real histories drive both factors. -/
theorem split_sample (K : Mat S) (H : Mat T) (checks : C → Mat S)
    (site : A ⊕ F → Mat S) (B : A ⊕ F → Mat T) (phys : Bool) (β t : ℝ)
    (w : Chip.Quad (A ⊕ F) C) (a : Fin w.1.1.1.1 → ℝ) (b : Fin w.1.1.2.1 → ℝ)
    (c : Fin w.1.2.1 → ℝ) (d : Fin w.2.1 → ℝ) :
    sample (TensorDynamics.chip H K checks site B) phys β t w a b c d =
      spinSample β t K checks site phys w a b c d * bathTrace H B phys β t w a b c d := by
  let P := TensorDynamics.chip H K checks site B
  have e : P.endpoint phys t = spinEndpoint K phys t ⊗ₖ spinEndpoint H phys t := by
    cases phys
    · exact Matrix.one_kronecker_one.symm
    · exact TensorDynamics.pulse_free ..
  have free : P.free = TensorDynamics.system T (∑ j, checks j) + TensorDynamics.reservoir S H := by
    change ((∑ j, TensorDynamics.system _ (checks j)) + _) = _
    rw [← map_sum]
    rfl
  have drive : P.driveFree = TensorDynamics.system T K + TensorDynamics.reservoir S H := rfl
  have terms (j) : P.driveTerms j =
      (Sum.elim checks site j) ⊗ₖ (Sum.elim (fun _ : C => 1) B j) := by cases j <;> rfl
  have pert (j) : P.perturbation j = site j ⊗ₖ B j := rfl
  change sample P phys β t w a b c d = _
  dsimp only [sample]
  simp only [e,free,drive,terms,pert,split_word,scaled_prop,mul_one,mul_neg_one,
    TensorDynamics.free_heat,CarrierSwap.adj_tensor,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
  push_cast
  simp only [spinSample,bathTrace,Matrix.mul_assoc]
  rfl


omit [Fintype C] in
theorem merge_rates (r p : L → ℝ) (s q : C ⊕ L → ℝ) (w : Chip.Quad L C) :
    wordWeight r s w * wordWeight p q w =
      wordWeight (fun l => r l * p l) (fun l => s l * q l) w := by
  simp only [wordWeight,weights,Finset.prod_mul_distrib]
  ring

end
end MemoryProofs.BoundedBathWork

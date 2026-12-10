import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace MemoryProofs.Thermal
open Matrix
open scoped BigOperators ComplexConjugate
variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Mat (n : Type*) := Matrix n n ℂ
noncomputable section

def hs (A : Mat n) : ℝ := ∑ i, ∑ j, ‖A i j‖^2
def expect (ρ O : Mat n) : ℝ := (ρ * O).trace.re
def push (U ρ : Mat n) := U * ρ * Uᴴ
def pull (U O : Mat n) := Uᴴ * O * U

omit [DecidableEq n] in
theorem hs_nonneg (A : Mat n) : 0 ≤ hs A := by unfold hs; positivity

omit [DecidableEq n] in
theorem hs_trace (A : Mat n) : (Aᴴ * A).trace.re = hs A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, hs]
  exact Finset.sum_comm

omit [DecidableEq n] in
theorem trace_cs (A B : Mat n) : (expect A B)^2 ≤ hs A * hs B := by
  classical
  let f := fun ij : n × n => ‖A ij.1 ij.2‖
  let g := fun ij : n × n => ‖B ij.2 ij.1‖
  have htr : (A*B).trace = ∑ ij : n × n, A ij.1 ij.2 * B ij.2 ij.1 := by
    simp [Fintype.sum_prod_type,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  have mag : |expect A B| ≤ ∑ ij, f ij * g ij := by
    calc
      _ ≤ ‖(A*B).trace‖ := Complex.abs_re_le_norm _
      _ ≤ _ := by rw [htr]; simpa [f,g] using
                    (norm_sum_le (Finset.univ : Finset (n×n)) (fun ij => A ij.1 ij.2 * B ij.2 ij.1))
  have bound := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n×n)) f g
  have flip : (∑ ij, g ij^2) = hs B := by
    simp only [g,Fintype.sum_prod_type,hs]; exact Finset.sum_comm
  rw [flip] at bound
  have left : (expect A B)^2 ≤ (∑ ij, f ij * g ij)^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) mag 2)
  exact left.trans (by simpa [f,Fintype.sum_prod_type,hs] using bound)

omit [DecidableEq n] in
theorem transport (U R O : Mat n) : expect (push U R) O = expect R (pull U O) := by
  unfold expect push pull
  apply congrArg Complex.re
  simpa only [Matrix.mul_assoc] using (Matrix.trace_mul_comm U (R*(Uᴴ*O)))

def state (S : (Mat n)ˣ) : Mat n := (S : Mat n) * (S : Mat n)ᴴ
def inverseState (S : (Mat n)ˣ) : Mat n := (↑S⁻¹ : Mat n)ᴴ * (↑S⁻¹ : Mat n)
def petz (S : (Mat n)ˣ) (K : Mat n) : ℝ := hs ((↑S⁻¹ : Mat n)*K)

theorem state_inverse (S : (Mat n)ˣ) : state S * inverseState S = 1 := by
  have h : (S : Mat n)ᴴ * (↑S⁻¹ : Mat n)ᴴ = 1 := by
    exact (Matrix.conjTranspose_mul ..).symm.trans ((congrArg Matrix.conjTranspose S.inv_mul).trans Matrix.conjTranspose_one)
  calc _ = (S : Mat n) * ((S : Mat n)ᴴ * (↑S⁻¹ : Mat n)ᴴ) * (↑S⁻¹ : Mat n) := by
           unfold state inverseState; noncomm_ring
       _ = 1 := by rw [h, Matrix.mul_one]; exact S.mul_inv

theorem petz_trace (S : (Mat n)ˣ) (K : Mat n) (hK : Kᴴ = K) :
    petz S K = expect (K^2) (inverseState S) := by
  unfold petz expect inverseState
  rw [← hs_trace,Matrix.conjTranspose_mul,hK,pow_two]
  apply congrArg Complex.re
  simpa only [Matrix.mul_assoc] using
    Matrix.trace_mul_comm (K*((↑S⁻¹ : Mat n)ᴴ*(↑S⁻¹ : Mat n))) K

theorem weighted_cs (S : (Mat n)ˣ) (K O : Mat n) (hO : Oᴴ = O) :
    (expect K O)^2 ≤ petz S K * expect (state S) (O^2) := by
  have ht : expect ((↑S⁻¹ : Mat n)*K) (O*(S : Mat n)) = expect K O := by
    unfold expect; apply congrArg Complex.re
    calc
      _ = (((K*O)*(S : Mat n))*(↑S⁻¹ : Mat n)).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (↑S⁻¹ : Mat n) ((K*O)*(S : Mat n))
      _ = _ := by simp only [Matrix.mul_assoc, S.mul_inv, Matrix.mul_one]
  have hv : hs (O*(S : Mat n)) = expect (state S) (O^2) := by
    rw [← hs_trace,Matrix.conjTranspose_mul,hO]
    unfold expect state
    apply congrArg Complex.re
    simpa only [pow_two,Matrix.mul_assoc] using
      (Matrix.trace_mul_comm (S : Mat n) ((S : Mat n)ᴴ*(O*O))).symm
  simpa only [ht,hv,petz] using trace_cs ((↑S⁻¹ : Mat n)*K) (O*(S : Mat n))

omit [DecidableEq n] in
theorem pull_herm (U O : Mat n) (h : Oᴴ = O) : (pull U O)ᴴ = pull U O := by
  simp [pull,Matrix.conjTranspose_mul,h,Matrix.mul_assoc]
theorem pull_sq (U O : Mat n) (h : U*Uᴴ = 1) : (pull U O)^2 = pull U (O^2) := by
  calc _ = Uᴴ * O * (U*Uᴴ) * O * U := by unfold pull; noncomm_ring
       _ = _ := by rw [h]; simp [pull,pow_two,Matrix.mul_assoc]

/-- Quartic form of the two square-root comparisons, for one *joint* matrix
algebra. Both holds can be arbitrary stationary unitaries for the same state. -/
theorem double_cs (S : (Mat n)ˣ) (K X W₁ W₂ O : Mat n)
    (hx : X*Xᴴ=1) (h₁ : W₁*W₁ᴴ=1) (h₂ : W₂*W₂ᴴ=1)
    (s₁ : push W₁ (state S)=state S) (s₂ : push W₂ (state S)=state S)
    (ho : Oᴴ=O) :
    (expect (push W₂ (push X (push W₁ K))) O)^4 ≤
      (petz S K)^2 * petz S (push X (state S)) * expect (state S) (O^4) := by
  let D := pull W₂ O
  have hd : Dᴴ = D := pull_herm _ _ ho
  have hds : (D^2)ᴴ = D^2 := by simp [pow_two,Matrix.conjTranspose_mul,hd]
  have a := weighted_cs S K (pull W₁ (pull X D)) (pull_herm _ _ (pull_herm _ _ hd))
  rw [pull_sq _ _ h₁, pull_sq _ _ hx, ← transport W₁ (state S) (pull X (D^2)), s₁, ← transport X (state S) (D^2)] at a
  have b := weighted_cs S (push X (state S)) (D^2) hds
  have sq : (D^2)^2 = pull W₂ (O^4) := by
    dsimp [D]; rw [pull_sq _ _ h₂, pull_sq _ _ h₂, ← pow_mul]
  rw [sq, ← transport W₂ (state S) (O^4), s₂] at b
  rw [transport,transport,transport]
  change (expect K (pull W₁ (pull X D)))^4 ≤ _
  calc _ = ((expect K (pull W₁ (pull X D)))^2)^2 := by ring
       _ ≤ (petz S K * expect (push X (state S)) (D^2))^2 :=
          pow_le_pow_left₀ (sq_nonneg _) a 2
       _ = (petz S K)^2 * (expect (push X (state S)) (D^2))^2 := by ring
       _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left b (sq_nonneg (petz S K))

theorem collar_all_times (S : (Mat n)ˣ) (K X Q : Mat n) (W : ℝ → Mat n)
    (hx : X*Xᴴ=1) (unitary : ∀ t ≥ 0, W t*(W t)ᴴ=1)
    (stationary : ∀ t ≥ 0, push (W t) (state S)=state S)
    (herm : Qᴴ=Q) (projection : Q^2=Q) (t₁ t₂ : ℝ) (h₁ : 0≤t₁) (h₂ : 0≤t₂) :
    (expect (push (W t₂) (push X (push (W t₁) K))) Q)^4 ≤
      (petz S K)^2 * petz S (push X (state S)) * expect (state S) Q := by
  have h4 : Q^4 = Q := by calc Q^4 = (Q^2)^2 := by noncomm_ring
                               _ = Q := by rw [projection,projection]
  simpa only [h4] using double_cs S K X (W t₁) (W t₂) Q hx (unitary _ h₁) (unitary _ h₂)
    (stationary _ h₁) (stationary _ h₂) herm

open scoped ComplexOrder
/-- Every faithful finite thermal state admits the factor used above. -/
theorem faithful_factor (σ : Mat n) (h : σ.PosDef) : ∃ S : (Mat n)ˣ, state S = σ := by
  let A := h.posSemidef.sqrt
  have ha : A*A=σ := h.posSemidef.sqrt_mul_self
  have hu : IsUnit (A*A) := ha.symm ▸ h.isUnit
  have unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by
    have det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [Matrix.det_mul] at det
    exact isUnit_of_mul_isUnit_left det)
  obtain ⟨S,hS⟩ := unit
  refine ⟨S, ?_⟩
  unfold state; rw [hS, show Aᴴ=A from h.posSemidef.posSemidef_sqrt.isHermitian.eq,ha]

/-- Converting the quartic event estimate into the exponent in S9.1. -/
theorem collar_exponent {p A B q M l₀ lP h : ℝ} (hA : 0≤A) (hB : 0≤B) (hq : 0≤q)
    (first : A ≤ Real.exp (M*l₀)) (work : B ≤ Real.exp (M*lP))
    (eqTail : q ≤ 2*Real.exp (-h*M)) (quartic : p^4 ≤ A^2*B*q) :
    p ≤ Real.sqrt (Real.sqrt 2) * Real.exp (-2*((h-2*l₀-lP)/8)*M) := by
  let r := Real.sqrt (Real.sqrt 2) * Real.exp (-2*((h-2*l₀-lP)/8)*M)
  have upper : p^4 ≤ (Real.exp (M*l₀))^2*Real.exp (M*lP)*(2*Real.exp (-h*M)) :=
    quartic.trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hA first 2) work hB (sq_nonneg _)) eqTail hq (by positivity))
  have root : (Real.sqrt (Real.sqrt 2))^4 = 2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]
  have rr : r^4 = (Real.exp (M*l₀))^2*Real.exp (M*lP)*(2*Real.exp (-h*M)) := by
    dsimp [r]; rw [mul_pow,root,← Real.exp_nat_mul,← Real.exp_nat_mul]
    calc _ = 2*Real.exp ((2:ℝ)*(M*l₀)+M*lP+(-h*M)) := by congr 2; ring
         _ = _ := by rw [Real.exp_add,Real.exp_add]; ring_nf
  rw [← rr] at upper
  by_contra! bad
  have rnon : 0 ≤ r := by dsimp [r]; positivity
  exact (not_lt_of_ge upper) (pow_lt_pow_left₀ bad rnon (by decide))

end
end MemoryProofs.Thermal

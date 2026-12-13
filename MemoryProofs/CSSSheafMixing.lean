import MemoryProofs.CSSDescentPacking

namespace MemoryProofs.CSSSheafMixing

open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {F : Type*} [Fintype F] [DecidableEq F]

def mass (w f : F → ℝ) : ℝ := ∑ i, w i*f i

def weightPair (w f g : F → ℝ) : ℝ := ∑ i, w i*f i*g i

/-- A stationary support walk with a centered spectral bound gives the
linear plus quadratic mixing estimate for a whole-face indicator. The
weights are the fixed profile's face weights and their total is Z. -/
theorem indicator_mixing (w : F → ℝ) (A : (F → ℝ) →ₗ[ℝ] (F → ℝ))
    (Zpos : 0<∑ i, w i)
    (constant : A (fun _ => 1)=fun _ => 1)
    (stationary : ∀ y, mass w (A y)=mass w y)
    (lam : ℝ) (hlam : 0≤lam)
    (spectral : ∀ y, mass w y=0 → weightPair w y (A y)≤lam*weightPair w y y)
    (s : Finset F) (f : F → ℝ) (indicator : ∀ i, f i=if i∈s then 1 else 0) :
    weightPair w f (A f)≤lam*mass w f+(mass w f)^2/(∑ i, w i) := by
  let Z := ∑ i, w i
  let N := mass w f
  let m := N/Z
  let z := f-(fun _ : F => m)
  have mean : m*Z=N := div_mul_cancel₀ N Zpos.ne'
  have cent : mass w z=0 := by
    unfold z mass
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,← sum_mul]
    change N-Z*m=0
    rw [mul_comm Z m,mean,sub_self]
  have conv : A (fun _ : F => m)=fun _ => m := by
    have constm : (fun _ : F => m)=m • (fun _ : F => (1:ℝ)) := by
      funext i
      simp
    rw [constm,map_smul,constant]
  have orig : f=z+(fun _ : F => m) := by unfold z; abel
  have evolved : A f=A z+(fun _ : F => m) := by rw [orig,map_add,conv]
  have remove (u v : F → ℝ) :
      weightPair w (u+(fun _ : F => m)) (v+(fun _ : F => m))=
        weightPair w u v+m*mass w u+m*mass w v+m^2*Z := by
    unfold weightPair mass
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    ring
  have diag : weightPair w f f=N := by
    unfold weightPair N mass
    apply sum_congr rfl
    intro i _
    rw [indicator]
    split <;> ring
  have variance : weightPair w z z≤N := by
    calc
      _≤weightPair w z z+m^2*Z := le_add_of_nonneg_right (by positivity)
      _=weightPair w f f := by
        conv_rhs => rw [orig]
        rw [remove,cent,mul_zero,add_zero,add_zero]
      _=N := diag
  have term : m^2*Z=N^2/Z := by
    dsimp [m]
    field_simp
    ring
  calc
    weightPair w f (A f) = weightPair w z (A z)+m^2*Z := by
      rw [evolved]
      conv_lhs => arg 2; rw [orig]
      rw [remove,stationary,cent,mul_zero,add_zero,add_zero]
    _≤lam*weightPair w z z+m^2*Z := add_le_add_right (spectral z cent) _
    _≤lam*N+N^2/Z := by rw [term]; exact add_le_add_right (mul_le_mul_of_nonneg_left variance hlam) _

/-- Instantiating the mixing estimate in the summed local recursion
gives the improving-center bound at the same dilute cutoff. -/
theorem core_count_from_walk (w : F → ℝ) (A : (F → ℝ) →ₗ[ℝ] (F → ℝ))
    (nonnegative : ∀ i, 0≤w i) (Zpos : 0<∑ i, w i)
    (constant : A (fun _ => 1)=fun _ => 1)
    (stationary : ∀ y, mass w (A y)=mass w y)
    (lam : ℝ) (hlam : 0≤lam)
    (spectral : ∀ y, mass w y=0 → weightPair w y (A y)≤lam*weightPair w y y)
    (s : Finset F) (f : F → ℝ) (indicator : ∀ i, f i=if i∈s then 1 else 0)
    (C I L η : ℝ) (lpos : 0≤L) (linear : L*lam≤1/2) (quadratic : L*η≤1/4)
    (dilute : mass w f≤η*(∑ i, w i))
    (recursion : mass w f≤C*I+L*weightPair w f (A f)) :
    mass w f/4≤C*I := by
  have bnd : 0≤mass w f := by
    apply sum_nonneg
    intro i _
    rw [indicator]
    exact mul_nonneg (nonnegative i) (by split <;> norm_num)
  apply CSSDescentPacking.core_count bnd Zpos lpos dilute linear quadratic
  calc
    _≤_ := recursion
    _≤C*I+L*(lam*mass w f+(mass w f)^2/(∑ i, w i)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left
        (indicator_mixing w A Zpos constant stationary lam hlam spectral s f indicator) lpos) _
    _=_ := by ring

/-- The four terms in the degree-three face recursion have the exact
coefficients induced by the 3, 2, and 1 immediate-coface bounds. -/
theorem degree_three_recursion (a H₀ H₁ H₂ H₃ O₀ O₁ O₂ O₃ : ℝ) (pos : 0<a)
    (first : a*H₀≤O₀) (second : a*H₁≤O₁+3*H₀)
    (third : a*H₂≤O₂+2*H₁) (fourth : a*H₃≤O₃+H₂) :
    H₃≤O₃/a+O₂/a^2+2*O₁/a^3+6*O₀/a^4 := by
  have h0 := mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ)≤6)
  have h1 := mul_le_mul_of_nonneg_left second (by positivity : 0≤2*a)
  have h2 := mul_le_mul_of_nonneg_left third (by positivity : 0≤a^2)
  have h3 := mul_le_mul_of_nonneg_left fourth (by positivity : 0≤a^3)
  have bound : H₃*a^4≤O₃*a^3+O₂*a^2+2*O₁*a+6*O₀ := by
    ring_nf at h0 h1 h2 h3 ⊢
    linarith
  have rhs : (O₃*a^3+O₂*a^2+2*O₁*a+6*O₀)/a^4=O₃/a+O₂/a^2+2*O₁/a^3+6*O₀/a^4 := by
    field_simp
    ring
  exact (le_div_iff₀ (pow_pos pos 4)).mpr bound |>.trans_eq rhs

omit [Fintype F] in
/-- The local-minimality recursion is needed only outside the faces
touching improving vertices. Returning the omitted contributions to
nonnegative walk sums is valid without assuming global local minimality. -/
theorem sum_with_exceptions (S bad : Finset F) (u : F → ℝ)
    (inside : bad⊆S) (nonnegative : ∀ i∈S, 0≤u i)
    (localBound : ∀ i∈S\bad, 1≤u i) :
    (S.card:ℝ)≤(bad.card:ℝ)+∑ i ∈ S, u i := by
  have parts := Finset.card_sdiff_add_card_eq_card inside
  have eligible : ((S\bad).card:ℝ)≤∑ i ∈ S\bad, u i := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using (sum_le_sum localBound)
  have total := sum_le_sum_of_subset_of_nonneg (s := S\bad) (t := S)
    Finset.sdiff_subset (fun i hi _ => nonnegative i hi)
  have counts : ((S\bad).card:ℝ)+(bad.card:ℝ)=(S.card:ℝ) := by exact_mod_cast parts
  linarith [eligible.trans total]

/-- The parallel-face walk mixes separately on parity components.
When every component has fixed positive relative measure, the summed
quadratic term still has the global-volume denominator. -/
theorem partition_mixing {P : Type*} [Fintype P] (massBy volumeBy : P → ℝ)
    (Z C : ℝ) (hZ : 0<Z) (hC : 0<C)
    (positive : ∀ p, 0≤massBy p) (volume : ∀ p, Z/C≤volumeBy p) :
    (∑ p, (massBy p)^2/volumeBy p)≤C*(∑ p, massBy p)^2/Z := by
  have square_sum (s : Finset P) : (∑ p ∈ s, (massBy p)^2)≤(∑ p ∈ s, massBy p)^2 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s fresh ih =>
      rw [sum_insert fresh,sum_insert fresh]
      have q := mul_nonneg (positive p) (sum_nonneg (s := s) (fun p _ => positive p))
      nlinarith
  calc
    _≤∑ p, (massBy p)^2/(Z/C) :=
      sum_le_sum (fun p _ => div_le_div_of_nonneg_left (sq_nonneg _) (div_pos hZ hC) (volume p))
    _=(∑ p, (massBy p)^2)/(Z/C) := by rw [sum_div]
    _≤(∑ p, massBy p)^2/(Z/C) := div_le_div_of_nonneg_right (square_sum _) (by positivity)
    _=_ := by field_simp; ring

end MemoryProofs.CSSSheafMixing

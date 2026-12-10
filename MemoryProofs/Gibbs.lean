import MemoryProofs.Thermal
import MemoryProofs.Diagonal

namespace MemoryProofs.Gibbs
open Matrix MemoryProofs.Thermal
open scoped Matrix.L2OpNorm
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

def evolution (H : Mat n) (t : ℝ) := NormedSpace.exp ℂ (((-t:ℂ)*Complex.I) • H)
def equilibrium (H : Mat n) (β Z : ℝ) := (Z:ℂ)⁻¹ • NormedSpace.exp ℂ ((-β:ℂ) • H)

private theorem adj_scaled (H : Mat n) (hH : Hᴴ=H) (z : ℂ) :
    (NormedSpace.exp ℂ (z • H))ᴴ = NormedSpace.exp ℂ (star z • H) := by
  rw [← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,hH]

theorem evolution_unitary (H : Mat n) (hH : Hᴴ=H) (t : ℝ) :
    evolution H t * (evolution H t)ᴴ = 1 := by
  let z := (-(t:ℂ))*Complex.I
  have hz : star z = -z := by simp [z,Complex.star_def]
  unfold evolution
  change NormedSpace.exp ℂ (z • H) * (NormedSpace.exp ℂ (z • H))ᴴ = 1
  rw [adj_scaled H hH,hz,← Matrix.exp_add_of_commute ℂ _ _ (((Commute.refl H).smul_left z).smul_right (-z)),
    ← add_smul,add_neg_cancel,zero_smul,NormedSpace.exp_zero]

theorem gibbs_stationary (H : Mat n) (hH : Hᴴ=H) (β Z t : ℝ) :
    push (evolution H t) (equilibrium H β Z) = equilibrium H β Z := by
  have scaled := ((Commute.refl H).smul_left ((-(t:ℂ))*Complex.I)).smul_right (-(β:ℂ))
  have co : Commute (evolution H t) (equilibrium H β Z) := (scaled.exp ℂ).smul_right (Z:ℂ)⁻¹
  rw [push,co.eq,Matrix.mul_assoc,evolution_unitary H hH,Matrix.mul_one]

/-- The normalization Z may be any positive real; in particular the finite Gibbs
partition function. The factor is the invertible half-temperature exponential
scaled by 1/√Z. -/
theorem gibbs_factor (H : Mat n) (hH : Hᴴ=H) (β Z : ℝ) (hZ : 0<Z) :
    ∃ S : (Mat n)ˣ, state S = equilibrium H β Z := by
  let a : ℂ := ((-β/2 : ℝ):ℂ)
  let k : ℂ := (Real.sqrt Z : ℂ)⁻¹
  let E := NormedSpace.exp ℂ (a • H)
  have hk : k≠0 := by dsimp [k]; exact inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 hZ).ne')
  have hu : IsUnit (k • E) := (Matrix.isUnit_exp ℂ (a • H)).smul (Units.mk0 k hk)
  obtain ⟨S,hs⟩ := hu
  have hE : Eᴴ=E := by simpa [E,a,Complex.star_def] using adj_scaled H hH a
  have hk' : star k=k := by simp [k,Complex.star_def]
  have kk : k*k=(Z:ℂ)⁻¹ := by
    have e : (Real.sqrt Z:ℂ)*(Real.sqrt Z:ℂ)=(Z:ℂ) := by exact_mod_cast Real.mul_self_sqrt hZ.le
    dsimp [k]; rw [← _root_.mul_inv_rev,e]
  have aa : a+a = -(β:ℂ) := by dsimp [a]; push_cast; ring
  refine ⟨S,?_⟩
  unfold state equilibrium
  rw [hs,Matrix.conjTranspose_smul,hk',hE,Matrix.smul_mul,Matrix.mul_smul,smul_smul,kk]
  change _ • (NormedSpace.exp ℂ (a • H)*NormedSpace.exp ℂ (a • H)) = _
  rw [← Matrix.exp_add_of_commute ℂ _ _ (Commute.refl _),← add_smul,aa]

private theorem projection_expect_nonneg (S : (Mat n)ˣ) (Q : Mat n) (hQ : Qᴴ=Q)
    (proj : Q^2=Q) : 0 ≤ expect (state S) Q := by
  have idemp : Q*Q = Q := pow_two Q ▸ proj
  have eq : hs (Q*(S:Mat n))=expect (state S) Q := by
    rw [← hs_trace,Matrix.conjTranspose_mul,hQ]
    unfold expect state
    apply congrArg Complex.re
    calc _ = ((S:Mat n)ᴴ*(Q*Q)*(S:Mat n)).trace := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [idemp]; simpa only [Matrix.mul_assoc] using
                       (Matrix.trace_mul_comm (S:Mat n) ((S:Mat n)ᴴ*Q)).symm
  exact eq ▸ hs_nonneg (Q*(S:Mat n))

/-- The exact joint orbit for any finite Hermitian total Hamiltonian. The three
input bounds refer to the prepared state, the pulse on equilibrium, and the
equilibrium collar. Only the left side contains the two physical hold times. -/
theorem exact_collar (H K X Q : Mat n) (hH : Hᴴ=H) (hK : Kᴴ=K) (hX : X*Xᴴ=1)
    (hQ : Qᴴ=Q) (proj : Q^2=Q) (β Z : ℝ) (hZ : 0<Z) (M l₀ lP h : ℝ)
    (first : expect (K^2) (equilibrium H β Z)⁻¹ ≤ Real.exp (M*l₀))
    (work : expect ((push X (equilibrium H β Z))^2) (equilibrium H β Z)⁻¹ ≤ Real.exp (M*lP))
    (tail : expect (equilibrium H β Z) Q ≤ 2*Real.exp (-h*M))
    (t₁ t₂ : ℝ) (t₁pos : 0≤t₁) (t₂pos : 0≤t₂) :
    expect (push (evolution H t₂) (push X (push (evolution H t₁) K))) Q ≤
      Real.sqrt (Real.sqrt 2)*Real.exp (-2*((h-2*l₀-lP)/8)*M) := by
  obtain ⟨S,hS⟩ := gibbs_factor H hH β Z hZ
  rw [← hS] at first work tail
  have inverse : (state S)⁻¹=inverseState S := Matrix.inv_eq_right_inv (state_inverse S)
  have hW : (push X (state S))ᴴ=push X (state S) := by
    simp [push,state,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [inverse,← petz_trace S _ hK] at first
  rw [inverse,← petz_trace S _ hW] at work
  apply collar_exponent (hs_nonneg _) (hs_nonneg _) (projection_expect_nonneg S Q hQ proj) first work tail
  apply collar_all_times S K X Q (evolution H) hX (fun t _ => evolution_unitary H hH t)
    (fun t _ => hS ▸ gibbs_stationary H hH β Z t) hQ proj t₁ t₂ t₁pos t₂pos

end
end MemoryProofs.Gibbs

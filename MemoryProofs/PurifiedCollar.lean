import MemoryProofs.CarrierSwap
import MemoryProofs.Gibbs
set_option maxHeartbeats 1200000
namespace MemoryProofs.PurifiedCollar
open Matrix MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.CarrierSwap
open scoped Matrix.L2OpNorm BigOperators Kronecker
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

def vector (T : Mat A) (ij : A×A) := T ij.1 ij.2
def density (T : Mat A) := T*Tᴴ

omit [DecidableEq A] in
theorem mass_vector (T : Mat A) : mass (vector T)=hs T := by simp [mass,vector,hs,Fintype.sum_prod_type]

theorem act (O T : Mat A) : (O ⊗ₖ (1:Mat A)) *ᵥ vector T=vector (O*T) := by
  funext ⟨i,j⟩; simp [Matrix.mulVec,dotProduct,vector,Fintype.sum_prod_type,Matrix.mul_apply,Matrix.one_apply,mul_ite,ite_mul]

omit [DecidableEq A] in
theorem density_move (U T : Mat A) : density (U*T)=push U (density T) := by
  simp only [density,push,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- The squared norm of the pinned purification column is precisely the
expectation of the collar times the squared field on the original carrier. -/
theorem mass_pin (Q B T : Mat A) (herm : Qᴴ=Q) (proj : Q*Q=Q) (realField : Bᴴ=B) (comm : Commute Q B) :
    mass (vector ((Q*B)*T))=Thermal.expect (density T) (Q*B^2) := by
  rw [mass_vector,← hs_trace]
  unfold Thermal.expect density
  apply congrArg Complex.re
  have eq : (Q*B)ᴴ*(Q*B)=Q*B^2 := by
    rw [Matrix.conjTranspose_mul,realField,herm,Matrix.mul_assoc,← Matrix.mul_assoc Q,proj,
      ← Matrix.mul_assoc,← comm.eq,pow_two,Matrix.mul_assoc]
  calc _ = (Tᴴ*((Q*B)ᴴ*(Q*B))*T).trace := by simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
       _ = (Tᴴ*(Q*B^2)*T).trace := congrArg (fun Z : Mat A => (Tᴴ*Z*T).trace) eq
       _ = ((T*Tᴴ)*(Q*B^2)).trace := by
         rw [Matrix.trace_mul_comm (Tᴴ*(Q*B^2)) T,Matrix.mul_assoc]

omit [DecidableEq A] in
theorem gram_observable (B T : Mat A) : 0≤Thermal.expect (density T) (Bᴴ*B) := by
  have eq : Thermal.expect (density T) (Bᴴ*B)=hs (B*T) := by
    rw [← hs_trace]; unfold Thermal.expect density
    apply congrArg Complex.re
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using Matrix.trace_mul_comm T (Tᴴ*(Bᴴ*B))
  exact eq ▸ hs_nonneg _

theorem eighth (Q B : Mat A) (proj : Q^2=Q) (comm : Commute Q B) :
    (Q*B^2)^4=Q*B^8 := by
  rw [(comm.pow_right 2).mul_pow,← pow_mul,show Q^4=(Q^2)^2 by noncomm_ring,proj,proj]

/-- Taking the square root of the physical event after two Cauchy--Schwarz
comparisons costs a factor 1/8 in the exponent, including a pinned field. -/
theorem eighth_root {a A₀ W q m M h l₀ lP : ℝ} (a0 : 0≤a) (a₀ : 0≤A₀) (w0 : 0≤W) (q0 : 0≤q)
    (first : A₀≤Real.exp (M*l₀)) (work : W≤Real.exp (M*lP)) (tail : q≤m^8*Real.exp (-h*M))
    (m0 : 0≤m) (quartic : a^4≤A₀^2*W*q) :
    Real.sqrt a ≤ m*Real.exp (-((h-2*l₀-lP)/8)*M) := by
  apply le_of_pow_le_pow_left₀ (by decide : 8≠0) (by positivity)
  have sq : (Real.sqrt a)^8=a^4 := by rw [show (8:ℕ)=2*4 by decide,pow_mul,Real.sq_sqrt a0]
  rw [sq]
  apply (quartic.trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ a₀ first 2) work w0 (sq_nonneg _)) tail q0 (by positivity))).trans_eq
  rw [mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  calc _ = m^8*Real.exp (2*(M*l₀)+M*lP+(-h*M)) := by rw [Real.exp_add,Real.exp_add]; ring_nf
       _ = _ := by congr 2; ring

/-- The eighth equilibrium field moment controls the column on the exact
post-pulse carrier for any two hold times. No factorization after the gate. -/
theorem pin_after (H X Q B T : Mat A) (hH : Hᴴ=H) (hX : X*Xᴴ=1)
    (hq : Qᴴ=Q) (proj : Q^2=Q) (hb : Bᴴ=B) (comm : Commute Q B)
    {β Z m M h l₀ lP : ℝ} (zp : 0<Z) (hm : 0≤m)
    (first : Thermal.expect ((density T)^2) (equilibrium H β Z)⁻¹≤Real.exp (M*l₀))
    (work : Thermal.expect ((push X (equilibrium H β Z))^2) (equilibrium H β Z)⁻¹≤Real.exp (M*lP))
    (tail : Thermal.expect (equilibrium H β Z) (Q*B^8)≤m^8*Real.exp (-h*M)) (t₁ t₂ : ℝ) :
    Real.sqrt (mass (vector ((Q*B)*(evolution H t₂*(X*(evolution H t₁*T)))))) ≤
      m*Real.exp (-((h-2*l₀-lP)/8)*M) := by
  obtain ⟨S,hs⟩ := gibbs_factor H hH β Z zp
  have ip : (state S)⁻¹=inverseState S := Matrix.inv_eq_right_inv (state_inverse S)
  have hk : (density T)ᴴ=density T := by simp [density,Matrix.conjTranspose_mul]
  have hw : (push X (state S))ᴴ=push X (state S) := by simp [push,state,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have ho : (Q*B^2)ᴴ=Q*B^2 := by rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_pow,hb,hq,← (comm.pow_right 2).eq]
  have hh := double_cs S (density T) X (evolution H t₁) (evolution H t₂) (Q*B^2) hX
    (evolution_unitary H hH _) (evolution_unitary H hH _)
    (hs ▸ gibbs_stationary H hH β Z _) (hs ▸ gibbs_stationary H hH β Z _) ho
  rw [eighth Q B proj comm] at hh
  rw [← hs,ip,← petz_trace S _ hk] at first
  rw [← hs,ip,← petz_trace S _ hw] at work
  rw [← hs] at tail
  have q0 : 0≤Thermal.expect (state S) (Q*B^8) := by
    have eq : (Q*B^4)ᴴ*(Q*B^4)=Q*B^8 := by
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_pow,hb,hq,Matrix.mul_assoc,← Matrix.mul_assoc Q,
        ← pow_two,proj,← Matrix.mul_assoc,← (comm.pow_right 4).eq,Matrix.mul_assoc,← pow_add]
    rw [← eq]; exact gram_observable _ (S:Mat A)
  have massEq := mass_pin Q B (evolution H t₂*(X*(evolution H t₁*T))) hq (pow_two Q ▸ proj) hb comm
  simp only [density_move] at massEq
  rw [← massEq] at hh
  exact eighth_root (mass_nonneg _) (hs_nonneg _) (hs_nonneg _) q0 first work tail hm hh

end
end MemoryProofs.PurifiedCollar

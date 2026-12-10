import MemoryProofs.MomentEstimates
import MemoryProofs.SpinWords
import MemoryProofs.Dyson
namespace MemoryProofs.PhysicalMoments
open MemoryProofs.MomentEstimates MemoryProofs.ContourLimit MemoryProofs.Gibbs MemoryProofs.Thermal
open MemoryProofs.TraceEstimates MemoryProofs.PinnedWick MeasureTheory Matrix
open scoped BigOperators Matrix.L2OpNorm
noncomputable section

/-- Convert local contour data into a scalar/field coefficient estimate. The
spin weights and ordered positions may depend on the scalar insertion count. -/
theorem contour_orders {J A : Type*} [Fintype J] [DecidableEq J]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (ν : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)] (M : ℕ) (card : Fintype.card J=3*M) (p : ℕ)
    (sites : ℕ → (n : ℕ) → Ω n → Fin n → A) (spin : ℕ → (n : ℕ) → Ω n → (Fin n → J) → ℂ)
    (C : J → A → A → ℂ) (pin : J × A) {K v s x : ℝ} (hK : 0≤K) (hs : 0≤s) (hx : 0≤x)
    (bath : ∀ j a b, ‖C j a b‖≤v) (localSpin : ∀ k n t w, ‖spin k n t w‖≤K) (k n : ℕ) :
    ‖(coeff s k:ℂ)*order ν (sites k) (spin k) C pin p x n‖≤K*envelope M v s x p k n := by
  have h := order_bound ν (sites k) (spin k) C hx hK bath (localSpin k) pin p n
  rw [card,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤coeff s k by unfold coeff; positivity)]
  unfold envelope
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by unfold coeff; positivity)

/-- Scalar exponential majorant for bounded translated fields (class A). -/
theorem bounded_fields (M : ℕ) (D Λ B x : ℝ) (p : ℕ) :
    HasSum (fun n => B^p * coeff (3*(M:ℝ)*B*Real.exp (D*Λ)*x) n)
      (B^p * Real.exp (M*(3*B*Real.exp (D*Λ)*x))) := by
  rw [show (M:ℝ)*(3*B*Real.exp (D*Λ)*x) = 3*(M:ℝ)*B*Real.exp (D*Λ)*x by ring,Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℝ _).mul_left _

structure Ray (M : ℕ) (K v s x : ℝ) (p : ℕ) where
  terms : ℕ → ℕ → ℂ
  orders : ∀ k n, ‖terms k n‖≤K*envelope M v s x p k n

structure Params where
  M : ℕ
  β : ℝ
  ε : ℝ
  g : ℝ
  τ : ℝ
  q : ℝ
  d₀ : ℝ
  v : ℝ
  vβ : ℝ
  v₂ : ℝ
  Lb : ℝ
  b : ℝ
  γ : ℝ
  z : ℝ
  T : ℝ

namespace Params
def A₀ (u : Params) := Real.exp (u.q*u.β)
def A (u : Params) := Real.exp (2*u.β*u.q*u.d₀)
def L (u : Params) := 3*u.β+2*u.τ
def c (u : Params) := ellClean u.β u.ε u.A₀ u.g u.v u.vβ
def w (u : Params) := ellPulse u.β u.ε u.Lb u.A u.L u.q u.τ u.g u.v₂
def h (u : Params) := rate u.T u.b u.γ u.z u.ε u.Lb u.v u.β u.g
end Params

abbrev Forward (u : Params) := Ray u.M ((2:ℝ)^u.M) u.v (u.M*u.β*u.ε) (u.β*u.g) 0
abbrev Backward (u : Params) := Ray u.M 1 u.vβ (u.M*u.β*u.ε*u.A₀) (u.β*u.g*u.A₀) 0
abbrev Work (u : Params) := Ray u.M ((2:ℝ)^u.M) u.v₂ (u.M*u.A*(u.L*u.ε+2*u.q*u.τ)) (u.g*u.A*u.L) 0

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem clean_matrix (u : Params) (H K : Mat I) {Z B : ℝ} (zp : 0<Z) (bp : 0<B)
    (a : Forward u) (b : Backward u)
    (partitionSeries : (value a.terms).re=Z/B)
    (codeSeries : (value b.terms).re=B*expect (K^2) (NormedSpace.exp ℂ ((u.β:ℂ) • H))) :
    expect (K^2) (equilibrium H u.β Z)⁻¹≤Real.exp (u.M*u.c) := by
  apply clean a.terms b.terms u.M u.β u.ε u.A₀ u.g u.v u.vβ _ _ a.orders (fun k n => by simpa using b.orders k n)
  rw [inverse_gibbs H u.β Z zp.ne']
  have iden : expect (K^2) ((Z:ℂ) • NormedSpace.exp ℂ ((u.β:ℂ) • H)) =
      (Z/B)*(value b.terms).re := by
    rw [codeSeries]; unfold expect
    rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]; field_simp; ring
  rw [iden]
  exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (div_nonneg zp.le bp.le)).trans
    (mul_le_mul_of_nonneg_right (partitionSeries ▸ Complex.re_le_norm _) (norm_nonneg _))

theorem pulse_matrix (u : Params) (H X : Mat I) (unit : Xᴴ*X=1) {Z B : ℝ} (zp : 0<Z) (bp : 0<B)
    (a : Work u) (partition : Real.exp (-u.M*(u.β*u.ε+u.Lb))≤Z/B)
    (series : (value a.terms).re =
      (NormedSpace.exp ℂ (((-2*u.β:ℝ):ℂ) • H)*Xᴴ*NormedSpace.exp ℂ ((u.β:ℂ) • H)*X).trace.re/B) :
    expect ((push X (equilibrium H u.β Z))^2) (equilibrium H u.β Z)⁻¹ ≤ Real.exp (u.M*u.w) := by
  apply pulse a.terms u.M u.β u.ε u.Lb u.A u.L u.q u.τ u.g u.v₂ _ (Z/B) _ partition a.orders
  rw [work_identity H X u.β Z zp.ne' unit]
  apply LE.le.trans _ (div_le_div_of_nonneg_right (Complex.re_le_norm (value a.terms)) (div_nonneg zp.le bp.le))
  rw [series]; apply le_of_eq; field_simp

/-- Inputs for a collar are individual orders of the two classes of histories.
Energies, normalization and the short-insertion threshold are visible separately. -/
structure Histories (u : Params) (p : ℕ) where
  low : ℕ → ℕ → ℂ
  high : ℕ → ℕ → ℂ
  short : ∀ k n, ‖low k n‖≤((2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε)*Real.exp (-u.M*(u.T*u.b/2)))*
    envelope u.M u.v (u.M*u.T*u.ε) (u.β*u.g) p k n
  long : ∀ k n, ‖high k n‖≤((2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε))*envelope u.M u.v (u.M*u.T*u.ε) (u.β*u.g) p k n
  support : ∀ k n, ((k+n:ℕ):ℝ)<u.γ*u.M → high k n=0

theorem pinned_gibbs (u : Params) {p : ℕ} (a : Histories u p) (hz : 1≤u.z) (hv : 0≤u.v)
    (hs : 0≤(u.M:ℝ)*u.T*u.ε) (hx : 0≤u.β*u.g) (P Zs : ℝ)
    (partition : Real.exp (-u.M*u.Lb)≤Zs)
    (series : P=((value a.low).re+(value a.high).re)/Zs) :
    P≤2*shifted u.v (u.z*u.β*u.g*u.v) p * Real.exp (-u.h*u.M) := by
  apply collar a.low a.high u.M p u.T u.b u.γ u.z u.ε u.Lb u.v u.β u.g P Zs hz hv hs hx _ partition a.short a.long a.support
  rw [series]; exact div_le_div_of_nonneg_right (add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _))
    ((Real.exp_pos _).le.trans partition)

/-- The finite S9 collar, directly from four microscopic trace expansions and
their order estimates, along the original correlated joint orbit. -/
theorem joint_collar (u : Params) (H K X Q : Mat I) (hH : Hᴴ=H) (hK : Kᴴ=K)
    (xleft : Xᴴ*X=1) (xright : X*Xᴴ=1) (hQ : Qᴴ=Q) (proj : Q^2=Q)
    {Z B Zs : ℝ} (zp : 0<Z) (bp : 0<B) (a : Forward u) (b : Backward u) (w : Work u) (e : Histories u 0)
    (hz : 1≤u.z) (hv : 0≤u.v) (hs : 0≤(u.M:ℝ)*u.T*u.ε) (hx : 0≤u.β*u.g)
    (zWork : Real.exp (-u.M*(u.β*u.ε+u.Lb))≤Z/B) (zEq : Real.exp (-u.M*u.Lb)≤Zs)
    (fa : (value a.terms).re=Z/B)
    (fb : (value b.terms).re=B*expect (K^2) (NormedSpace.exp ℂ ((u.β:ℂ) • H)))
    (fw : (value w.terms).re=(NormedSpace.exp ℂ (((-2*u.β:ℝ):ℂ) • H)*Xᴴ*NormedSpace.exp ℂ ((u.β:ℂ) • H)*X).trace.re/B)
    (fe : expect (equilibrium H u.β Z) Q=((value e.low).re+(value e.high).re)/Zs)
    (t₁ t₂ : ℝ) (ht₁ : 0≤t₁) (ht₂ : 0≤t₂) :
    expect (push (evolution H t₂) (push X (push (evolution H t₁) K))) Q ≤
      Real.sqrt (Real.sqrt 2)*Real.exp (-2*((u.h-2*u.c-u.w)/8)*u.M) := by
  apply exact_collar H K X Q hH hK xright hQ proj u.β Z zp u.M u.c u.w u.h
    (clean_matrix u H K zp bp a b fa fb) (pulse_matrix u H X xleft zp bp w zWork fw) _ t₁ t₂ ht₁ ht₂
  simpa [shifted] using pinned_gibbs u e hz hv hs hx _ Zs zEq fe

end
end MemoryProofs.PhysicalMoments

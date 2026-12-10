import MemoryProofs.GaussianMoments
import MemoryProofs.ContourLimit
import MemoryProofs.TraceEstimates

namespace MemoryProofs.MomentEstimates
open MemoryProofs.PinnedWick MemoryProofs.Wick
open scoped BigOperators
noncomputable section

def F (v x : ℝ) := 3*v*x^2/2
def ellClean (β ε A₀ g v vβ : ℝ) :=
  Real.log 2+β*(1+A₀)*ε+F v (β*g)+F vβ (β*g*A₀)
def ellPulse (β ε Lb A L q τ g v₂ : ℝ) :=
  Real.log 2+β*ε+Lb+A*(L*ε+2*q*τ)+F v₂ (g*A*L)
def rate (T b γ z ε Lb v β g : ℝ) :=
  min (T*b/2) (γ*Real.log z)-Real.log 2-(1+z)*T*ε-Lb-F v (z*β*g)

def coeff (s : ℝ) (n : ℕ) := s^n/(n.factorial:ℝ)
def envelope (M : ℕ) (v s x : ℝ) (p k n : ℕ) :=
  coeff s k * (coeff x n * mixed v v (3*(M:ℝ)*v) p n)

/-- The two ordered volumes belong to scalar and field insertions. This permits
all interleavings, with one activity per scalar insertion and one per field. -/
theorem summed (M : ℕ) (v s x : ℝ) (p : ℕ) :
    HasSum (fun k => ∑' n, envelope M v s x p k n)
      (Real.exp s*(shifted v (x*v) p*Real.exp (M*F v x))) := by
  have h (k : ℕ) : (∑' n, envelope M v s x p k n)=coeff s k*(shifted v (x*v) p*Real.exp (M*F v x)) := by
    unfold envelope; rw [tsum_mul_left]
    have eq : 3*(M:ℝ)*v*x^2/2=M*F v x := by unfold F; ring
    rw [← eq]; exact congrArg _ (pinned_sum v v (3*(M:ℝ)*v) x p).tsum_eq
  simp_rw [h]
  simpa only [coeff,Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp ℝ s).mul_right (shifted v (x*v) p*Real.exp (M*F v x))

theorem mixed_nonneg {v V : ℝ} (hv : 0≤v) (hV : 0≤V) : ∀ p n, 0≤mixed v v V p n
  | 0,0 => by simp [mixed,moment]
  | 0,1 => by simp [mixed,moment]
  | 0,n+2 => by have h := mixed_nonneg hv hV 0 n; change 0≤moment V n at h; simp only [mixed,moment]; positivity
  | 1,0 => by simp [mixed]
  | 1,n+1 => by have h := mixed_nonneg hv hV 0 n; change 0≤moment V n at h; simp only [mixed]; positivity
  | p+2,0 => by have h := mixed_nonneg hv hV p 0; rw [mixed]; positivity
  | p+2,n+1 => by
    have h := mixed_nonneg hv hV p (n+1)
    have h' := mixed_nonneg hv hV (p+1) n
    rw [mixed]; positivity

theorem envelope_nonneg (M : ℕ) {v s x : ℝ} (hv : 0≤v) (hs : 0≤s) (hx : 0≤x) (p k n : ℕ) :
    0≤envelope M v s x p k n := by
  have h := mixed_nonneg hv (show 0≤3*(M:ℝ)*v by positivity) p n
  unfold envelope coeff; positivity

def value (a : ℕ → ℕ → ℂ) := ∑' k, ∑' n, a k n

/-- Bound a matrix-trace expansion from its individual scalar/field orders. -/
theorem from_orders (a : ℕ → ℕ → ℂ) (M : ℕ) {K v s x : ℝ} (p : ℕ)
    (orders : ∀ k n, ‖a k n‖≤K*envelope M v s x p k n) :
    ‖value a‖ ≤ K*(Real.exp s*(shifted v (x*v) p*Real.exp (M*F v x))) := by
  have row (k : ℕ) := (pinned_sum v v (3*(M:ℝ)*v) x p).mul_left (coeff s k)
  have hrow (k : ℕ) : Summable (fun n => K*envelope M v s x p k n) := (row k).summable.mul_left K
  have hsum := (summed M v s x p).mul_left K
  have b (k : ℕ) : ‖∑' n, a k n‖ ≤ K*∑' n, envelope M v s x p k n := by
    have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (orders k) (hrow k)
    exact (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum (orders k) (hrow k)).trans_eq (tsum_mul_left ..))
  have sum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b hsum.summable
  exact (norm_tsum_le_tsum_norm sum).trans (hsum.tsum_eq ▸ sum.tsum_le_tsum b hsum.summable)

theorem scaled_envelope (M : ℕ) (z v s x : ℝ) (p k n : ℕ) :
    envelope M v (z*s) (z*x) p k n=z^(k+n)*envelope M v s x p k n := by
  unfold envelope coeff; rw [pow_add,mul_pow,mul_pow]; ring

theorem high_order_charge {z γ m : ℝ} (hz : 1≤z) {k : ℕ} (high : γ*m≤k) :
    1≤Real.exp (-(γ*m)*Real.log z)*z^k := by
  have zpos := lt_of_lt_of_le zero_lt_one hz
  have iden : z^k=Real.exp ((k:ℝ)*Real.log z) := by rw [Real.exp_nat_mul,Real.exp_log zpos]
  rw [iden,← Real.exp_add,Real.one_le_exp_iff]
  nlinarith [mul_nonneg (sub_nonneg.mpr high) (Real.log_nonneg hz)]

theorem spin_dimension (M : ℕ) : (2:ℝ)^M=Real.exp ((M:ℝ)*Real.log 2) := by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem ray (a : ℕ → ℕ → ℂ) (M : ℕ) {K v s x : ℝ}
    (orders : ∀ k n, ‖a k n‖≤K*envelope M v s x 0 k n) :
    ‖value a‖ ≤ K*Real.exp (s+M*F v x) := by
  simpa only [shifted,one_mul,Real.exp_add] using from_orders a M 0 orders

/-- Clean Petz comparison. The inputs are the two microscopic trace expansions
and bounds on their individual orders; no Petz bound is an input. -/
theorem clean (a b : ℕ → ℕ → ℂ) (M : ℕ) (β ε A₀ g v vβ P : ℝ)
    (identity : P ≤ ‖value a‖*‖value b‖)
    (forward : ∀ k n, ‖a k n‖≤(2:ℝ)^M*envelope M v (M*β*ε) (β*g) 0 k n)
    (reverse : ∀ k n, ‖b k n‖≤envelope M vβ (M*β*ε*A₀) (β*g*A₀) 0 k n) :
    P≤Real.exp (M*ellClean β ε A₀ g v vβ) := by
  have ha := ray a M forward
  have hb := ray b M (K := 1) (s := M*β*ε*A₀) (x := β*g*A₀) (v := vβ) (fun k n => by simpa using reverse k n)
  apply identity.trans ((mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans_eq _)
  rw [spin_dimension,one_mul,← Real.exp_add,← Real.exp_add]; unfold ellClean
  congr 1; ring

/-- Work numerator and partition lower bound combine at the stated extensive cost. -/
theorem pulse (a : ℕ → ℕ → ℂ) (M : ℕ) (β ε Lb A L q τ g v₂ P Z : ℝ)
    (identity : P≤‖value a‖/Z) (partition : Real.exp (-M*(β*ε+Lb))≤Z)
    (orders : ∀ k n, ‖a k n‖≤(2:ℝ)^M*envelope M v₂ (M*A*(L*ε+2*q*τ)) (g*A*L) 0 k n) :
    P≤Real.exp (M*ellPulse β ε Lb A L q τ g v₂) := by
  have ha := ray a M orders
  apply identity.trans ((div_le_div_of_nonneg_left (norm_nonneg _) (Real.exp_pos _) partition).trans
      ((div_le_div_of_nonneg_right ha (Real.exp_pos _).le).trans_eq _))
  rw [spin_dimension,← Real.exp_add,← Real.exp_sub]; unfold ellPulse
  congr 1; ring

/-- Collar Gibbs numerator split by the actual number of short insertions.
High histories are absent if even the total charged order is below threshold. -/
theorem collar (low high : ℕ → ℕ → ℂ) (M : ℕ) (p : ℕ) (T b γ z ε Lb v β g P Z : ℝ)
    (hz : 1≤z) (hv : 0≤v) (hs : 0≤(M:ℝ)*T*ε) (hx : 0≤β*g)
    (identity : P≤(‖value low‖+‖value high‖)/Z)
    (partition : Real.exp (-M*Lb)≤Z)
    (short : ∀ k n, ‖low k n‖≤((2:ℝ)^M*Real.exp (M*T*ε)*Real.exp (-M*(T*b/2)))*
      envelope M v ((M:ℝ)*T*ε) (β*g) p k n)
    (long : ∀ k n, ‖high k n‖≤((2:ℝ)^M*Real.exp (M*T*ε))*envelope M v ((M:ℝ)*T*ε) (β*g) p k n)
    (support : ∀ k n, (k+n:ℕ)<γ*(M:ℝ) → high k n=0) :
    P≤2*shifted v (z*β*g*v) p *Real.exp (-rate T b γ z ε Lb v β g*M) := by
  let K := (2:ℝ)^M*Real.exp (M*T*ε)
  let s := (M:ℝ)*T*ε
  let x := β*g
  let d := min (T*b/2) (γ*Real.log z)
  have km : 0≤K := by dsimp [K]; positivity
  have mm : 0≤(M:ℝ) := by positivity
  have hi : ∀ k n, ‖high k n‖≤(K*Real.exp (-M*d))*envelope M v (z*s) (z*x) p k n := by
    intro k n
    by_cases small : ((k+n:ℕ):ℝ)<γ*(M:ℝ)
    · rw [support k n small,norm_zero]
      exact mul_nonneg (mul_nonneg km (Real.exp_pos _).le) (envelope_nonneg M hv (mul_nonneg (by linarith) hs) (mul_nonneg (by linarith) hx) ..)
    · have charge := high_order_charge hz (le_of_not_gt small)
      have e : Real.exp (-(γ*(M:ℝ))*Real.log z)≤Real.exp (-M*d) := by
        apply Real.exp_le_exp.mpr; dsimp [d]; nlinarith [mul_le_mul_of_nonneg_left (min_le_right (T*b/2) (γ*Real.log z)) mm]
      have c := charge.trans (mul_le_mul_of_nonneg_right e (pow_nonneg (by linarith) _))
      rw [scaled_envelope]
      apply (long k n).trans; change K*envelope M v s x p k n ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c km) (envelope_nonneg M hv hs hx p k n)]
  have lo : ∀ k n, ‖low k n‖≤(K*Real.exp (-M*d))*envelope M v (z*s) (z*x) p k n := by
    intro k n
    have e : Real.exp (-M*(T*b/2))≤Real.exp (-M*d) := by
      apply Real.exp_le_exp.mpr; dsimp [d]; nlinarith [mul_le_mul_of_nonneg_left (min_le_left (T*b/2) (γ*Real.log z)) mm]
    have c : 1≤z^(k+n) := one_le_pow₀ hz
    rw [scaled_envelope]
    apply (short k n).trans; change (K*_)*envelope M v s x p k n≤_
    exact mul_le_mul (mul_le_mul_of_nonneg_left e km) (le_mul_of_one_le_left (envelope_nonneg M hv hs hx ..) c)
      (envelope_nonneg M hv hs hx ..) (mul_nonneg km (Real.exp_pos _).le)
  have bl := from_orders low M p lo
  have bh := from_orders high M p hi
  apply identity.trans ((div_le_div_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _) partition).trans
      ((div_le_div_of_nonneg_right (add_le_add bl bh) (Real.exp_pos _).le).trans_eq _))
  unfold K s x d rate
  rw [spin_dimension,show z*(β*g)*v=z*β*g*v by ring,show z*(β*g)=z*β*g by ring]
  simp only [← two_mul,div_eq_mul_inv,← Real.exp_neg]
  ring_nf
  simp only [← Real.exp_add]
  ring_nf
  simp only [Real.exp_add]; ring

end
end MemoryProofs.MomentEstimates

import MemoryProofs.JointBank
import MemoryProofs.CleanPetz

namespace MemoryProofs.NormalizedSeries
open Filter Finset MeasureTheory Matrix MemoryProofs.Thermal MemoryProofs.OrderedIntegrals
open MemoryProofs.MomentEstimates MemoryProofs.TensorReservoir
open scoped BigOperators Topology Matrix.L2OpNorm
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

abbrev Integrand (J : Type*) := (n : ℕ) → (Fin n → J) → (Fin n → ℝ) → ℂ

def grade (β : ℝ) (f : Integrand J) (n : ℕ) := ∑ w : Fin n → J, simplex n (f n w) β
def total (β : ℝ) (f : Integrand J) := ∑' n, grade β f n

/-- Absolute estimates on the ordered physical samples provide a summable
majorant for both signs of imaginary time. -/
def Bound (β P a v : ℝ) (f : Integrand J) := ∀ n w s, Ordered β s →
    ‖f n w s‖≤(P*a^n)*Wick.word (Wick.equalLabel v) n w

theorem grade_bound {f : Integrand J} {β P a v : ℝ} (hb : 0≤β)
    (cont : ∀ n w, Continuous (f n w)) (bound : Bound β P a v f) (n : ℕ) :
    ‖grade β f n‖≤P*(coeff (β*a) n*Wick.moment (Fintype.card J*v) n) := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun w _ => ReverseGibbs.simplex_bound n (f n w) hb (cont n w) (bound n w))).trans_eq
  simp only [← mul_assoc,← Finset.mul_sum,Wick.label_sum,coeff,mul_pow]; ring

theorem upper {f : Integrand J} {β P a v : ℝ} (hb : 0≤β) (cont : ∀ n w, Continuous (f n w))
    (bound : Bound β P a v f) : ‖total β f‖≤P*Real.exp ((Fintype.card J*v)*(β*a)^2/2) := by
  have g := (Wick.gaussian_sum (Fintype.card J*v) (β*a)).mul_left P
  have b := grade_bound hb cont bound
  have abs := Summable.of_nonneg_of_le (fun n => norm_nonneg (grade β f n)) b g.summable
  exact (norm_tsum_le_tsum_norm abs).trans ((abs.tsum_le_tsum b g.summable).trans_eq g.tsum_eq)

theorem converge (f : ℕ → Integrand J) (g : Integrand J) {β P a v : ℝ} (hb : 0≤β)
    (cont : ∀ i n w, Continuous (f i n w)) (bound : ∀ i, Bound β P a v (f i))
    (samples : ∀ n w s, Ordered β s → Tendsto (fun i => f i n w s) atTop (𝓝 (g n w s))) :
    Tendsto (fun i => total β (f i)) atTop (𝓝 (total β g)) := by
  have lim (n : ℕ) (w : Fin n → J) : Tendsto (fun i => simplex n (f i n w) β) atTop (𝓝 (simplex n (g n w) β)) := by
    have zero : Ordered β (fun _ : Fin n => (0:ℝ)) := ⟨fun _ _ _ => le_rfl,fun _ => ⟨le_rfl,hb⟩⟩
    have pos := (norm_nonneg _).trans (bound 0 n w _ zero)
    exact limit n _ _ hb pos (fun i => cont i n w) (fun i => bound i n w) (samples n w)
  have gs := ((Wick.gaussian_sum (Fintype.card J*v) (β*a)).mul_left P).summable
  exact tendsto_tsum_of_dominated_convergence gs (fun n => tendsto_finset_sum univ (fun w _ => lim n w))
    (Eventually.of_forall (fun i => grade_bound hb (cont i) (bound i)))

theorem simplex_div (c : ℂ) : ∀ n (f : (Fin n → ℝ) → ℂ) (T : ℝ),
    simplex n (fun s => f s/c) T=simplex n f T/c
  | 0,_,_ => rfl
  | n+1,f,T => by simp only [simplex,simplex_div c n,intervalIntegral.integral_div]

def freeFraction (J : Type*) [Fintype J] [DecidableEq J] (β : ℝ) (m k : ℕ) :=
  PhysicalBank.rawFactor J β m*(ReverseWords.bathHeat J β m k).trace

theorem normalized_word (μ : J → Measure ℝ) {β : ℝ} (hb : 0<β) (m k : ℕ) (w : List (J × ℂ)) :
    rawTensor μ β id m k w/freeFraction J β m k=normalizedTensor μ β id m k w := by
  rw [← PhysicalBank.raw,← PhysicalBank.normalized]
  exact mul_div_mul_left _ _ (ReverseExhaustion.normalization_ne J hb m)

def forward (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) : Integrand J := fun _ w s =>
  ForwardGibbs.spin K A β w s*normalizedTensor μ β id m k (ForwardGibbs.slots w s)

def reverse (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) : Integrand J := fun _ w s =>
  ReverseWords.spin K Q A β w s*normalizedTensor μ β id m k (ReverseWords.slots w s)

theorem divide_forward (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) {β : ℝ} (hb : 0<β)
    (m k n : ℕ) (w : Fin n → J) (s : Fin n → ℝ) :
    ForwardGibbs.sample K A μ β m k w s/freeFraction J β m k=forward K A μ β m k n w s := by
  rw [ForwardGibbs.sample,mul_div_assoc,normalized_word μ hb]; rfl

theorem divide_reverse (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) {β : ℝ} (hb : 0<β)
    (m k n : ℕ) (w : Fin n → J) (s : Fin n → ℝ) :
    ReverseWords.sample K Q A μ β m k w s/freeFraction J β m k=reverse K Q A μ β m k n w s := by
  rw [ReverseWords.sample,mul_div_assoc,normalized_word μ hb]; rfl

theorem relative_forward (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) {β : ℝ} (hb : 0<β) (m k : ℕ) :
    GibbsExhaustion.relative K A μ β m k=total β (forward K A μ β m k) := by
  rw [show GibbsExhaustion.relative K A μ β m k=GibbsExhaustion.raw K A μ β m k/freeFraction J β m k from
    (mul_div_mul_left _ _ (ReverseExhaustion.normalization_ne J hb m)).symm,
    GibbsExhaustion.raw_series K A μ β hb.le m k,← tsum_div_const]
  apply tsum_congr; intro n
  rw [sum_div]; apply sum_congr rfl; intro w _
  rw [GibbsQuadrature.scalar_integral,← simplex_div]
  exact congrArg (fun z => simplex n z β) (funext (divide_forward K A μ hb m k n w))

theorem relative_reverse (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) {β : ℝ} (hb : 0<β) (m k : ℕ) :
    ReverseExhaustion.relative K Q A μ β m k=total β (reverse K Q A μ β m k) := by
  rw [show ReverseExhaustion.relative K Q A μ β m k=ReverseGibbs.raw K Q A μ β m k/freeFraction J β m k from
    (mul_div_mul_left _ _ (ReverseExhaustion.normalization_ne J hb m)).symm,
    ReverseGibbs.raw_series K Q A μ β hb.le m k,← tsum_div_const]
  apply tsum_congr; intro n
  rw [sum_div]; apply sum_congr rfl; intro w _
  rw [ReverseGibbs.scalar_integral,← simplex_div]
  exact congrArg (fun z => simplex n z β) (funext (divide_reverse K Q A μ hb m k n w))

end
end MemoryProofs.NormalizedSeries

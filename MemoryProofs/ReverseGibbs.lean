import MemoryProofs.ReverseWords
import MemoryProofs.OrderedIntegrals

namespace MemoryProofs.ReverseGibbs
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.BranchExpansion MemoryProofs.LabelledDyson
open MemoryProofs.ContourIntegrals MemoryProofs.ForwardSamples MemoryProofs.MomentEstimates MemoryProofs.ReverseWords
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

def testedWeight (Q : Mat S) (β : ℝ) (m k : ℕ) : Mat (S × PhysicalBank.Config J m k) →L[ℝ] ℂ :=
  (PhysicalBank.rawFactor J β m • traceMap).comp (ContinuousLinearMap.mul ℝ _ (weight Q β m k))

def coefficient (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ)
    (β : ℝ) (hp : 0≤β) (m k n : ℕ) (w : Fin n → J) :=
  testedWeight Q β m k ((expansion K A μ β hp m k).term ⟨n,w⟩)

def raw (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) :=
  PhysicalBank.rawFactor J β m*
    (weight Q β m k*heat (GibbsExhaustion.joint K A μ β m k) (β:ℂ)).trace

theorem raw_series (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (hp : 0≤β) (m k : ℕ) :
    raw K Q A μ β m k=∑' n, ∑ w : Fin n → J, coefficient K Q A μ β hp m k n w := by
  let E := expansion K A μ β hp m k
  let f := testedWeight (J := J) Q β m k
  have h : HasSum (fun q : History J => f (E.term q)) (raw K Q A μ β m k) := by
    simpa only [raw,GibbsExhaustion.joint,mul_one] using E.identity.mapL f
  rw [← h.tsum_eq,h.summable.tsum_sigma]; simp only [tsum_fintype,E,f,coefficient]

theorem scalar_integral (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ)
    (β : ℝ) (hp : 0≤β) (m k n : ℕ) (w : Fin n → J) :
    coefficient K Q A μ β hp m k n w=OrderedIntegrals.simplex n (sample K Q A μ β m k w) β := by
  let U := ForwardGibbs.base (J := J) K m k
  let V := translated ((1:ℂ) • U) (fun j => (1:ℂ) • ForwardGibbs.coupling A μ β m k j)
  let test := (testedWeight (J := J) Q β m k).comp (ContinuousLinearMap.mul ℝ _ (Dyson.prop ((1:ℂ) • U) β))
  exact (OrderedIntegrals.tested V (translated_cont _ _) n w β test).trans
    (congrArg (fun f => OrderedIntegrals.simplex n f β) (funext (sample_eq K Q A μ β m k n w)))

theorem finite_product {X E : Type*} [TopologicalSpace X] [NormedRing E] : ∀ n (f : Fin n → X → E),
    (∀ i, Continuous (f i)) → Continuous (fun x => (List.ofFn (fun i => f i x)).prod)
  | 0,_,_ => by simp only [List.ofFn_zero,List.prod_nil]; exact continuous_const
  | n+1,f,h => by
    simp only [List.ofFn_succ,List.prod_cons]
    exact (h 0).mul (finite_product n (fun i => f i.succ) (fun i => h i.succ))

theorem sample_continuous (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k n : ℕ) (w : Fin n → J) :
    Continuous (sample K Q A μ β m k w) := by
  let U := ForwardGibbs.base (J := J) K m k
  let F := translated ((1:ℂ) • U) (fun j => (1:ℂ) • ForwardGibbs.coupling A μ β m k j)
  let test := (testedWeight (J := J) Q β m k).comp (ContinuousLinearMap.mul ℝ _ (Dyson.prop ((1:ℂ) • U) β))
  rw [← show (fun s => test (List.ofFn (fun i => F (w i) (s i))).prod)=sample K Q A μ β m k w from
    funext (sample_eq K Q A μ β m k n w)]
  exact test.continuous.comp (finite_product n _ (fun i => (translated_cont _ _ (w i)).comp (continuous_apply i)))

/-- Exact factorial volume of the ordered simplex, including coincidences. -/
theorem simplex_bound : ∀ n (f : (Fin n → ℝ) → ℂ) {T C : ℝ}, 0≤T → Continuous f →
    (∀ s, OrderedIntegrals.Ordered T s → ‖f s‖≤C) → ‖OrderedIntegrals.simplex n f T‖≤coeff T n*C
  | 0,f,T,C,hT,hf,cap => by
    simpa only [OrderedIntegrals.simplex,coeff,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
      using cap Fin.elim0 ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | n+1,f,T,C,hT,hf,cap => by
    have append : Continuous (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ : Fin (n+1) => ℝ) p.1 p.2) :=
      continuous_fst.finCons (π := fun _ : Fin (n+1) => ℝ) continuous_snd
    have cont := OrderedIntegrals.cont n (fun u s => f (Fin.cons u s)) id (hf.comp append) continuous_id
    unfold OrderedIntegrals.simplex
    apply (intervalIntegral.norm_integral_le_integral_norm hT).trans
    calc _ ≤ ∫ u in (0:ℝ)..T, coeff u n*C := by
              apply intervalIntegral.integral_mono_on hT (cont.norm.intervalIntegrable ..)
                ((by unfold coeff; fun_prop : Continuous (fun u : ℝ => coeff u n*C)).intervalIntegrable ..)
              intro u hu
              exact simplex_bound n _ hu.1 (hf.comp (continuous_const.finCons (π := fun _ : Fin (n+1) => ℝ) continuous_id))
                (fun s hs => cap _ (OrderedIntegrals.cons hu hs))
         _ = _ := by
              unfold coeff; rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,integral_pow]
              simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
                Nat.cast_succ,div_eq_mul_inv,_root_.mul_inv_rev]; ring

theorem history {H V Q : Mat S} {A : J → Mat S} (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β d a v : ℝ} (bath : Bath μ β v) (ctrl : Control H V Q A β d a) (j₀ : J)
    (m k n : ℕ) (w : Fin n → J) :
    ‖coefficient (H+V) Q A μ β bath.beta.le m k n w‖≤
      coeff β n*((prefactor Q d β*a^n)*Wick.word (Wick.equalLabel v) n w) := by
  rw [scalar_integral]
  exact simplex_bound n _ bath.beta.le (sample_continuous (H+V) Q A μ β m k n w)
    (fun s hs => sample_bound μ bath ctrl j₀ m k n w s hs.1 hs.2)

theorem order {H V Q : Mat S} {A : J → Mat S} (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β d a v : ℝ} (bath : Bath μ β v) (ctrl : Control H V Q A β d a) (j₀ : J) (m k n : ℕ) :
    ‖∑ w : Fin n → J, coefficient (H+V) Q A μ β bath.beta.le m k n w‖≤
      prefactor Q d β*(coeff (β*a) n*Wick.moment (Fintype.card J*v) n) := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun w _ => history μ bath ctrl j₀ m k n w)).trans_eq
  simp only [← mul_assoc,← Finset.mul_sum,Wick.label_sum,coeff,mul_pow]; ring

/-- A bound on the actual weighted trace with positive imaginary-time sign.
The prefactor contains the trace of the clean spin weight exactly once. -/
theorem upper {H V Q : Mat S} {A : J → Mat S} (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β d a v : ℝ} (bath : Bath μ β v) (ctrl : Control H V Q A β d a) (j₀ : J) (m k : ℕ) :
    ‖raw (H+V) Q A μ β m k‖≤prefactor Q d β*Real.exp ((Fintype.card J*v)*(β*a)^2/2) := by
  let b := fun n => ∑ w : Fin n → J, coefficient (H+V) Q A μ β bath.beta.le m k n w
  have gsum := (Wick.gaussian_sum (Fintype.card J*v) (β*a)).mul_left (prefactor Q d β)
  have est (n : ℕ) := order μ bath ctrl j₀ m k n
  have absum := Summable.of_nonneg_of_le (fun n => norm_nonneg (b n)) est gsum.summable
  rw [raw_series (H+V) Q A μ β bath.beta.le]
  exact (norm_tsum_le_tsum_norm absum).trans ((absum.tsum_le_tsum est gsum.summable).trans_eq gsum.tsum_eq)

end
end MemoryProofs.ReverseGibbs

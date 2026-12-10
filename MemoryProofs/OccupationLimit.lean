import MemoryProofs.FiniteModes
import Mathlib.Analysis.Normed.Group.Tannery
set_option maxHeartbeats 1200000
namespace MemoryProofs.OccupationLimit
open MeasureTheory Filter Finset MemoryProofs.OccupationSpace MemoryProofs.FockHamiltonian MemoryProofs.FiniteModes
open ContinuousLinearMap
open scoped Topology BigOperators
noncomputable section
variable {E Ω J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Keep exactly the occupations in the chosen rectangle. -/
def clip (S : Set Ω) : Op Ω E := by
  classical
  exact diagonal E ⟨fun n => if n∈S then 1 else 0,1,zero_le_one,fun n => by by_cases h : n∈S <;> simp [h]⟩

omit [CompleteSpace E] in
theorem clip_norm (S : Set Ω) : ‖clip (E := E) S‖≤1 := diag_norm _
omit [CompleteSpace E] in
theorem clip_apply (S : Set Ω) (x : Fock Ω E) (n : Ω) [Decidable (n∈S)] :
    clip S x n=if n∈S then x n else 0 := by
  classical
  unfold clip; rw [diag_apply]; by_cases h : n∈S <;> simp [h]

omit [CompleteSpace E] in
theorem clip_limit (S : ℕ → Set Ω) (cover : ∀ n, ∀ᶠ k in atTop, n∈S k) (x : Fock Ω E) :
    Tendsto (fun k => clip (S k) x) atTop (𝓝 x) := by
  classical
  let f := fun k n => ‖clip (S k) x n-x n‖^2
  have sm : Summable (fun n => ‖x n‖^2) := by simpa using (lp.hasSum_norm (p := 2) (by norm_num) x).summable
  have limit : Tendsto (fun k => ∑' n, f k n) atTop (𝓝 (∑' _ : Ω, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence sm
    · intro n; apply tendsto_const_nhds.congr'; filter_upwards [cover n] with k hk; simp [f,clip_apply,hk]
    · apply Eventually.of_forall; intro k n; by_cases h : n∈S k <;> simp [f,clip_apply,h]
  rw [tsum_zero] at limit
  have norm (k : ℕ) : (∑' n, f k n)=‖clip (S k) x-x‖^2 := by
    simpa [f,lp.coeFn_sub,Pi.sub_apply] using (lp.hasSum_norm (p := 2) (by norm_num) (clip (S k) x-x)).tsum_eq
  have small := Real.continuous_sqrt.continuousAt.tendsto.comp limit
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Function.comp_def,norm,Real.sqrt_sq (norm_nonneg _)] using small

def rectangle [Fintype J] (k : ℕ) : Set (Config J) := {n | ∀ j, n j<k}
theorem rectangle_exhausts [Fintype J] (n : Config J) : ∀ᶠ k : ℕ in atTop, n∈rectangle k :=
  Filter.eventually_all.mpr fun j => eventually_gt_atTop (n j)

def solve (K : E →L[ℂ] E) (small : ‖K‖<1) : E →L[ℂ] E :=
  ↑(Units.oneSub (-K) (by simpa using small))⁻¹
theorem solves (K : E →L[ℂ] E) (small : ‖K‖<1) (x : E) : solve K small x+K (solve K small x)=x := by
  let u := Units.oneSub (-K) (by simpa using small)
  have e := congrArg (fun T : E →L[ℂ] E => T x) u.mul_inv
  change (u:E →L[ℂ] E) (solve K small x)=x at e
  have h : (u:E →L[ℂ] E)=1+K := by simp [u,Units.val_oneSub]
  rwa [h] at e

/-- Stability of the inverse at a real resolvent point, with strong convergence
of the relative perturbations. The factor 1/(1-q) is independent of the cutoff. -/
theorem strong_solve (K : E →L[ℂ] E) (U : ℕ → E →L[ℂ] E) {q : ℝ} (q1 : q<1)
    (lim : ∀ x, Tendsto (fun k => U k x) atTop (𝓝 (K x))) (uv : ∀ k, ‖U k‖≤q) (kv : ‖K‖≤q) (x : E) :
    Tendsto (fun k => solve (U k) ((uv k).trans_lt q1) x) atTop (𝓝 (solve K (kv.trans_lt q1) x)) := by
  let v := solve K (kv.trans_lt q1) x
  let w := fun k => solve (U k) ((uv k).trans_lt q1) x
  have vE := solves K (kv.trans_lt q1) x
  have z : Tendsto (fun k => ‖K v-U k v‖/(1-q)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := K v)).sub (lim v)).norm.div_const (1-q)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ z
  intro k
  have wE := solves (U k) ((uv k).trans_lt q1) x
  change w k+U k (w k)=x at wE
  change v+K v=x at vE
  have eq : w k-v=(K v-U k v)-U k (w k-v) := by rw [map_sub]; abel_nf at wE vE ⊢; linear_combination (norm := abel) wE-vE
  have n := norm_sub_le (K v-U k v) (U k (w k-v))
  rw [← eq] at n
  have uk := ((U k).le_opNorm (w k-v)).trans (mul_le_mul_of_nonneg_right (uv k) (norm_nonneg _))
  apply (le_div_iff₀ (sub_pos.mpr q1)).mpr; change ‖w k-v‖*(1-q)≤_; nlinarith

def compressed (S : Set Ω) (K : Op Ω E) : Op Ω E := clip S*K*clip S

omit [CompleteSpace E] in
theorem compressed_bound (S : Set Ω) (K : Op Ω E) : ‖compressed S K‖≤‖K‖ := by
  let P : Op Ω E := clip S
  have h := clip_norm (E := E) S
  change ‖P*K*P‖≤‖K‖
  exact ((norm_mul_le (P*K) P).trans (mul_le_of_le_one_right (norm_nonneg (P*K)) h)).trans
    ((norm_mul_le P K).trans (mul_le_of_le_one_left (norm_nonneg K) h))

omit [CompleteSpace E] in
theorem compressed_strong (S : ℕ → Set Ω) (cover : ∀ n, ∀ᶠ k in atTop, n∈S k) (K : Op Ω E) (x : Fock Ω E) :
    Tendsto (fun k => compressed (S k) K x) atTop (𝓝 (K x)) := by
  let P := fun k => clip (E := E) (S k)
  have d := K.continuous.continuousAt.tendsto.comp (clip_limit S cover x)
  have a : Tendsto (fun k => ‖K (P k x)-K x‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp d
  have b := tendsto_iff_norm_sub_tendsto_zero.mp (clip_limit S cover (K x))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using a.add b)
  intro k
  change ‖P k (K (P k x))-K x‖≤_
  have split : P k (K (P k x))-K x=P k (K (P k x)-K x)+(P k (K x)-K x) := by rw [map_sub]; abel
  rw [split]; apply (norm_add_le ..).trans
  apply add_le_add_right
  exact ((P k).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (clip_norm _))

omit [CompleteSpace E] in
theorem clip_idempotent (S : Set Ω) (x : Fock Ω E) : clip S (clip S x)=clip S x := by
  classical
  apply lp.ext; funext n; by_cases h : n∈S <;> simp [clip_apply,h]

omit [CompleteSpace E] in
theorem clip_diag (S : Set Ω) (w : Weight Ω) (x : Fock Ω E) : clip S (diagonal E w x)=diagonal E w (clip S x) := by
  classical
  apply lp.ext; funext n; by_cases h : n∈S <;> simp [clip_apply,diag_apply,h]

/-- For sources inside any occupation box, the bounded inverse used below
actually solves the compressed Hamiltonian equation on that box. -/
theorem box_equation [Fintype J] (P : Ladders Ω J) (A : J → E →L[ℂ] E) (S : Set Ω) (x : Fock Ω E)
    (inside : clip S x=x) :
    let K := P.relative (P.reg_ge A) A
    let k := compressed S K
    let y := solve k ((compressed_bound S K).trans_lt (P.reg_small A)) x
    let z := (LinearEquiv.ofInjective (P.R A).toLinearMap (P.injective_R A)) y
    clip S (z:Fock Ω E)=z ∧ clip S (P.H A z)+((P.reg A^2:ℝ):ℂ) • (z:Fock Ω E)=x := by
  let K := P.relative (P.reg_ge A) A
  let k := compressed S K
  let y := solve k ((compressed_bound S K).trans_lt (P.reg_small A)) x
  have eq : y+k y=x := solves _ _ _
  have ky : clip S (k y)=k y := clip_idempotent S _
  have cut := congrArg (clip S) eq
  rw [map_add,inside,ky,← eq] at cut
  have cy : clip S y=y := add_right_cancel cut
  have cz : clip S (P.R A y)=P.R A y := (clip_diag S _ y).trans (congrArg (P.R A) cy)
  have rhs : k y=clip S (K y) := by change clip S (K (clip S y))=_; rw [cy]
  refine ⟨cz,?_⟩
  change clip S (ReservoirDomain.graph (P.R A) K (P.injective_R A) ((P.reg A)^2)
    ((LinearEquiv.ofInjective (P.R A).toLinearMap (P.injective_R A)) y))+((P.reg A^2:ℝ):ℂ) • P.R A y=x
  rw [ReservoirDomain.graph_action]
  change clip S (y+K y-((P.reg A^2:ℝ):ℂ) • P.R A y)+((P.reg A^2:ℝ):ℂ) • P.R A y=x
  rw [map_sub,map_add,map_smul,cz,cy,sub_add_cancel,← rhs,eq]

/-- Rectangle compression converges to the actual free-domain interacting
resolvent at the chosen shift, on every vector of the full occupation space. -/
theorem finite_mode_resolvent [Fintype J] [DecidableEq J] (ω : J → ℝ) (pos : ∀ j, 0<ω j)
    (spin : E →L[ℂ] E) (A : J → E →L[ℂ] E) (x : Fock (Config J) E) :
    let P := lattice ω pos
    let T := letters spin A
    let K := P.relative (P.reg_ge T) T
    let ksmall := P.reg_small T
    let y := solve K ksmall x
    let z := (LinearEquiv.ofInjective (P.R T).toLinearMap (P.injective_R T)) y
    ReservoirDomain.shifted (P.H T) ((P.reg T)^2) z=x ∧
    Tendsto (fun k => P.R T (solve (compressed (rectangle k) K) ((compressed_bound _ K).trans_lt ksmall) x)) atTop (𝓝 (z:Fock (Config J) E)) := by
  let P := lattice ω pos
  let T := letters spin A
  let K := P.relative (P.reg_ge T) T
  let y := solve K (P.reg_small T) x
  constructor
  · unfold ReservoirDomain.shifted Ladders.H; rw [ReservoirDomain.graph_action]
    change y+K y-((P.reg T^2:ℝ):ℂ) • P.R T y+((P.reg T^2:ℝ):ℂ) • P.R T y=x
    rw [sub_add_cancel]; exact solves K (P.reg_small T) x
  · have s : ∀ v, Tendsto (fun k => compressed (rectangle (J := J) k) K v) atTop (𝓝 (K v)) :=
      compressed_strong (rectangle (J := J)) rectangle_exhausts K
    have h := strong_solve K (fun k => compressed (rectangle k) K) (P.reg_small T) s (fun k => compressed_bound _ K) le_rfl x
    exact (P.R T).continuous.continuousAt.tendsto.comp h

end
end MemoryProofs.OccupationLimit

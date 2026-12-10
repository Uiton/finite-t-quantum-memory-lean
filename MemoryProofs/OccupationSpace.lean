import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic
namespace MemoryProofs.OccupationSpace
open Filter Finset ContinuousLinearMap
open scoped Topology InnerProductSpace BigOperators
noncomputable section
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
abbrev Fock (Ω E : Type*) [NormedAddCommGroup E] := lp (fun _ : Ω => E) 2
abbrev Op (Ω E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := Fock Ω E →L[ℂ] Fock Ω E

omit [InnerProductSpace ℂ E] in
private theorem sum_sq (x : Fock Ω E) (s : Finset Ω) : ∑ i∈s, ‖x i‖^2≤‖x‖^2 := by
  simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s

private theorem sq_bound (e : Ω ↪ Ω) (A : Ω → E →ₗ[ℂ] E) (c : ℝ)
    (size : ∀ i x, ‖A i x‖≤c*‖x‖) (x : Fock Ω E) (s : Finset Ω) :
    ∑ i∈s, ‖A i (x (e i))‖^2≤(c*‖x‖)^2 := by
  calc _ ≤ ∑ i∈s, c^2*‖x (e i)‖^2 := sum_le_sum (fun i _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (size i _) 2)
       _ = c^2*(∑ j∈s.map e, ‖x j‖^2) := by rw [sum_map,mul_sum]
       _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (sum_sq x _) (sq_nonneg c)

def coordinate (e : Ω ↪ Ω) (A : Ω → E →ₗ[ℂ] E) (c : ℝ) (hc : 0≤c)
    (size : ∀ i x, ‖A i x‖≤c*‖x‖) : Op Ω E := by
  let F : Fock Ω E → Fock Ω E := fun x => ⟨fun i => A i (x (e i)),by
    apply memℓp_gen' (C := (c*‖x‖)^2); intro s
    simpa using sq_bound e A c size x s⟩
  let lin : Fock Ω E →ₗ[ℂ] Fock Ω E := {
    toFun := F
    map_add' := fun x y => lp.ext (by funext n; exact (A n).map_add _ _)
    map_smul' := fun a x => lp.ext (by funext n; exact (A n).map_smul _ _) }
  exact lin.mkContinuous c (fun x => lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hc (norm_nonneg _))
    (fun s => by simpa using sq_bound e A c size x s))

theorem coordinate_norm (e : Ω ↪ Ω) (A : Ω → E →ₗ[ℂ] E) (c : ℝ) (hc : 0≤c)
    (size : ∀ i x, ‖A i x‖≤c*‖x‖) : ‖coordinate e A c hc size‖≤c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc; intro x
  apply lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
  intro s; simpa using sq_bound e A c size x s

structure Weight (Ω : Type*) where
  val : Ω → ℝ
  bound : ℝ
  nonneg : 0≤bound
  size : ∀ i, |val i|≤bound

def diagonal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (w : Weight Ω) : Op Ω E :=
  coordinate (Function.Embedding.refl Ω) (fun i => (w.val i:ℂ) • (LinearMap.id:E →ₗ[ℂ] E)) w.bound w.nonneg
    (fun i x => by change ‖(w.val i:ℂ) • x‖≤_; rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]; gcongr; exact w.size i)

theorem diag_apply (w : Weight Ω) (x : Fock Ω E) (n : Ω) : diagonal E w x n=(w.val n:ℂ) • x n := rfl

theorem diag_norm (w : Weight Ω) : ‖diagonal E w‖≤w.bound := coordinate_norm .. 

def shift (e : Ω ↪ Ω) (A : E →L[ℂ] E) : Op Ω E :=
  coordinate e (fun _ => A.toLinearMap) ‖A‖ (norm_nonneg _) (fun _ => A.le_opNorm)
theorem shift_apply (e : Ω ↪ Ω) (A : E →L[ℂ] E) (x : Fock Ω E) (n : Ω) : shift e A x n=A (x (e n)) := rfl
theorem shift_norm (e : Ω ↪ Ω) (A : E →L[ℂ] E) : ‖shift e A‖≤‖A‖ := coordinate_norm ..

variable [CompleteSpace E]
theorem diag_star (w : Weight Ω) : star (diagonal E w)=diagonal E w := by
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_right ℂ; intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr; intro n
  rw [diag_apply,diag_apply,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

omit [CompleteSpace E] in
theorem diag_injective (w : Weight Ω) (nz : ∀ n, w.val n≠0) : Function.Injective (diagonal E w) := by
  intro x y h; apply lp.ext; funext n
  have eq := congrArg (fun v : Fock Ω E => v n) h
  change (w.val n:ℂ) • x n=(w.val n:ℂ) • y n at eq
  exact (smul_right_injective E (by exact_mod_cast nz n : (w.val n:ℂ)≠0)) eq

omit [CompleteSpace E] in
theorem diag_dense (w : Weight Ω) (nz : ∀ n, w.val n≠0) : DenseRange (diagonal E w) := by
  classical
  intro x; apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
  apply Eventually.of_forall; intro s
  change (∑ i∈s, lp.single 2 i (x i))∈LinearMap.range (diagonal E w).toLinearMap
  apply Submodule.sum_mem; intro n _
  refine ⟨lp.single 2 n ((w.val n:ℂ)⁻¹ • x n),?_⟩
  apply lp.ext; funext i
  change (w.val i:ℂ) • (lp.single 2 n ((w.val n:ℂ)⁻¹ • x n) : Fock Ω E) i=_
  by_cases e : i=n
  · subst i; simp [lp.single_apply,smul_smul,nz]
  · simp [lp.single_apply,e]

omit [CompleteSpace E] in
theorem shift_single (e : Ω ↪ Ω) (A : E →L[ℂ] E) [DecidableEq Ω] (n : Ω) (y : E) :
    shift e A (lp.single 2 (e n) y)=lp.single 2 n (A y) := by
  apply lp.ext; funext j; rw [shift_apply]
  by_cases hj : j=n
  · subst j; simp [lp.single_apply]
  · simp [lp.single_apply,hj,e.injective.ne hj]

/-- Creation on an occupied destination uses the adjoint spin coefficient. -/
theorem adj_at (e : Ω ↪ Ω) (A : E →L[ℂ] E) (x : Fock Ω E) (n : Ω) :
    star (shift e A) x (e n)=star A (x n) := by
  classical
  apply ext_inner_right ℂ; intro y
  rw [← lp.inner_single_right (e n) y (star (shift e A) x),ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,shift_single,lp.inner_single_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

theorem adj_outside (e : Ω ↪ Ω) (A : E →L[ℂ] E) (x : Fock Ω E) (n : Ω) (absent : n∉Set.range e) :
    star (shift e A) x n=0 := by
  classical
  apply ext_inner_right ℂ; intro y
  have z : shift e A (lp.single 2 n y)=0 := by
    apply lp.ext; funext j; rw [shift_apply]; simp [lp.single_apply,show e j≠n from fun h => absent ⟨j,h⟩]
  rw [← lp.inner_single_right n y (star (shift e A) x),ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,z,inner_zero_right,inner_zero_left]

end
end MemoryProofs.OccupationSpace

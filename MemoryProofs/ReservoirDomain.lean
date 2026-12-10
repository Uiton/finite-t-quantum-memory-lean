import MemoryProofs.ResolventLimit
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.SpecificLimits.Normed
namespace MemoryProofs.ReservoirDomain
open Filter LinearPMap
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "⟪" x ", " y "⟫" => @inner ℂ E _ x y

def shifted (H : E →ₗ.[ℂ] E) (a : ℝ) (x : H.domain) := H x + (a:ℂ) • (x:E)

omit [CompleteSpace E] in
private theorem formal_shift {H T : E →ₗ.[ℂ] E} (f : H.IsFormalAdjoint T) (a : ℝ)
    (x : H.domain) (y : T.domain) :
    ⟪shifted H a x,(y:E)⟫=⟪(x:E),shifted T a y⟫ := by
  simp only [shifted,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,f x y,
    RCLike.conj_ofReal,Complex.conj_ofReal]

/-- A real regular point is sufficient. Surjectivity at that shift, together
with symmetry, identifies the entire adjoint domain of the unbounded operator. -/
theorem selfAdjoint_of_onto (H : E →ₗ.[ℂ] E) (hD : Dense (H.domain:Set E)) (symm : H.IsFormalAdjoint H)
    (a : ℝ) (onto : Function.Surjective (shifted H a)) : IsSelfAdjoint H := by
  have inc : H≤H.adjoint := symm.le_adjoint hD
  apply LinearPMap.isSelfAdjoint_def.2
  apply Eq.symm; apply LinearPMap.eq_of_le_of_domain_eq inc
  apply le_antisymm inc.1; intro x hx
  let v : H.adjoint.domain := ⟨x,hx⟩
  obtain ⟨y,hy⟩ := onto (shifted H.adjoint a v)
  have e (w : E) : ⟪x,w⟫=⟪(y:E),w⟫ := by
    obtain ⟨z,rfl⟩ := onto w
    exact (formal_shift (H.adjoint_isFormalAdjoint hD) a v z).symm.trans
      ((congrArg (fun u : E => ⟪u,(z:E)⟫) hy.symm).trans (formal_shift symm a y z))
  have eq : x=(y:E) := ext_inner_right ℂ e
  exact eq ▸ y.property

omit [CompleteSpace E] in
/-- A symmetric operator that is onto at a real shift also has trivial kernel
at that shift, so its right inverse is the unique resolvent there. -/
theorem injective_of_onto (H : E →ₗ.[ℂ] E) (symm : H.IsFormalAdjoint H) (a : ℝ)
    (onto : Function.Surjective (shifted H a)) : Function.Injective (shifted H a) := by
  intro x y h; apply Subtype.ext; apply ext_inner_right ℂ
  intro w; obtain ⟨v,rfl⟩ := onto w
  exact (formal_shift symm a x v).symm.trans ((congrArg (fun u : E => ⟪u,(v:E)⟫) h).trans (formal_shift symm a y v))

/-- A bounded relative perturbation times the free shifted inverse has
operator norm below one. The inverse is constructed by a Neumann series. -/
theorem neumann_onto (H : E →ₗ.[ℂ] E) (a : ℝ) (R : E → H.domain) (K : E →L[ℂ] E)
    (relative : ∀ x, shifted H a (R x)=x+K x) (small : ‖K‖<1) :
    Function.Surjective (shifted H a) := by
  let u := Units.oneSub (-K) (by simpa using small)
  have val : (u:E →L[ℂ] E)=1+K := by simp [u,Units.val_oneSub]
  intro y
  let x := (↑u⁻¹:E →L[ℂ] E) y
  refine ⟨R x,(relative x).trans ?_⟩
  have h := congrArg (fun T : E →L[ℂ] E => T y) u.mul_inv
  change (u:E →L[ℂ] E) x=y at h
  rwa [val] at h

theorem relative_selfAdjoint (H : E →ₗ.[ℂ] E) (hD : Dense (H.domain:Set E)) (symm : H.IsFormalAdjoint H)
    (a : ℝ) (R : E → H.domain) (K : E →L[ℂ] E) (relative : ∀ x, shifted H a (R x)=x+K x)
    (small : ‖K‖<1) : IsSelfAdjoint H :=
  selfAdjoint_of_onto H hD symm a (neumann_onto H a R K relative small)

/-- A dense free core stays dense in the shifted range after a bounded
relative perturbation. This is the density input for graph-core convergence. -/
theorem core_image {C : Type*} (H : E →ₗ.[ℂ] E) (a : ℝ) (core : C → H.domain) (free : C → E)
    (dense : DenseRange free) (K : E →L[ℂ] E)
    (onCore : ∀ c, shifted H a (core c)=free c+K (free c)) (small : ‖K‖<1) :
    DenseRange (fun c => shifted H a (core c)) := by
  let u := Units.oneSub (-K) (by simpa using small)
  have val : (u:E →L[ℂ] E)=1+K := by simp [u,Units.val_oneSub]
  have surj : Function.Surjective (u:E →L[ℂ] E) := by
    intro w; exact ⟨(↑u⁻¹:E →L[ℂ] E) w,congrArg (fun T : E →L[ℂ] E => T w) u.mul_inv⟩
  have d := surj.denseRange.comp dense (u:E →L[ℂ] E).continuous
  convert d using 1; funext c; rw [onCore]; simp [Function.comp_apply,val]

/-- Define the interacting operator on the exact range of the free inverse.
The inverse need only be bounded as a map into the ambient Hilbert space. -/
def graph (R K : E →L[ℂ] E) (inj : Function.Injective R) (a : ℝ) : E →ₗ.[ℂ] E where
  domain := (LinearMap.range R.toLinearMap)
  toFun := (1+K.toLinearMap).comp (LinearEquiv.ofInjective R.toLinearMap inj).symm.toLinearMap -
    (a:ℂ) • (LinearMap.range R.toLinearMap).subtype

omit [CompleteSpace E] in
theorem graph_action (R K : E →L[ℂ] E) (inj : Function.Injective R) (a : ℝ) (x : E) :
    graph R K inj a ((LinearEquiv.ofInjective R.toLinearMap inj) x)=x+K x-(a:ℂ) • R x := by
  change ((LinearEquiv.ofInjective R.toLinearMap inj).symm ((LinearEquiv.ofInjective R.toLinearMap inj) x)+
    K ((LinearEquiv.ofInjective R.toLinearMap inj).symm ((LinearEquiv.ofInjective R.toLinearMap inj) x)))-_= _
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- The dense range and a bounded symmetry identity on the ambient space
suffice to construct a self-adjoint Hamiltonian with this concrete graph. -/
theorem graph_selfAdjoint (R K : E →L[ℂ] E) (inj : Function.Injective R) (dense : DenseRange R) (a : ℝ)
    (form : ∀ x y, ⟪x+K x,R y⟫=⟪R x,y+K y⟫) (small : ‖K‖<1) : IsSelfAdjoint (graph R K inj a) := by
  let e := LinearEquiv.ofInjective R.toLinearMap inj
  apply relative_selfAdjoint (graph R K inj a) dense _ a e K _ small
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u; obtain ⟨y,rfl⟩ := e.surjective v
    change ⟪graph R K inj a (e x),R y⟫=⟪R x,graph R K inj a (e y)⟫
    rw [graph_action,graph_action,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,form]
    simp
  · intro x; unfold shifted; rw [graph_action]; exact sub_add_cancel _ _

/-- Energy and field estimates that decay as 1/sqrt(a) and 1/a can be
made Neumann-small at fixed coupling, independently of the cutoffs. -/
theorem large_shift {c d : ℝ} (hc : 0≤c) (hd : 0≤d) :
    ∃ a : ℝ, 0<a ∧ c/Real.sqrt a+d/a<1 := by
  let r := 2*(c+d+1)
  have hr : 1<r := by dsimp [r]; linarith
  refine ⟨r^2,by positivity,?_⟩
  rw [Real.sqrt_sq (by linarith : 0≤r)]
  have le : d/r^2≤d/r := div_le_div_of_nonneg_left hd (by linarith) (by nlinarith)
  have s : c/r+d/r<1 := by rw [← add_div,div_lt_one (by linarith)]; dsimp [r]; linarith
  linarith

end
end MemoryProofs.ReservoirDomain

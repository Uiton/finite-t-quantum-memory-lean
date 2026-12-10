import MemoryProofs.ReservoirDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace MemoryProofs.UnitaryGenerator
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
structure Group (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  op : ℝ → E →L[ℂ] E
  zero : ∀ x, op 0 x=x
  mul : ∀ s t x, op s (op t x)=op (s+t) x
  norm : ∀ t x, ‖op t x‖=‖x‖
  continuous : ∀ x, Continuous (fun t => op t x)

namespace Group
variable (G : Group E)
def domain : Submodule ℂ E where
  carrier := {x | DifferentiableAt ℝ (fun t => G.op t x) 0}
  zero_mem' := by simp only [Set.mem_setOf_eq,map_zero]; exact differentiableAt_const _
  add_mem' h k := by simp only [Set.mem_setOf_eq,map_add] at *; exact h.add k
  smul_mem' c x h := by simp only [Set.mem_setOf_eq,map_smul] at *; exact h.const_smul c

def velocity (x : G.domain) := deriv (fun t => G.op t (x:E)) 0
theorem derivative (x : G.domain) : HasDerivAt (fun t => G.op t (x:E)) (G.velocity x) 0 := x.property.hasDerivAt

def generator : E →ₗ.[ℂ] E where
  domain := G.domain
  toFun :=
    { toFun := fun x => Complex.I • G.velocity x
      map_add' := fun x y => by
        have e := ((G.derivative x).add (G.derivative y)).deriv
        change Complex.I • deriv (fun t => G.op t ((x:E)+(y:E))) 0=_
        simp only [map_add]; rw [e,smul_add]
      map_smul' := fun c x => by
        have e := ((G.derivative x).const_smul c).deriv
        change Complex.I • deriv (fun t => G.op t (c • (x:E))) 0=c • (Complex.I • G.velocity x)
        simp only [map_smul]; rw [e,smul_comm] }

theorem generator_apply (x : G.domain) : G.generator x=Complex.I • G.velocity x := rfl

theorem preserves (t : ℝ) (x y : E) : inner (𝕜 := ℂ) (G.op t x) (G.op t y)=inner (𝕜 := ℂ) x y :=
  (show E →ₗᵢ[ℂ] E from ⟨(G.op t).toLinearMap,G.norm t⟩).inner_map_map x y

theorem symmetric : G.generator.IsFormalAdjoint G.generator := by
  intro x y
  have e := ((G.derivative x).inner ℂ (G.derivative y)).unique
    (show HasDerivAt (fun t => inner (𝕜 := ℂ) (G.op t (x:E)) (G.op t (y:E))) 0 0 by
      simp only [G.preserves]; exact hasDerivAt_const _ _)
  simp only [G.zero] at e
  rw [generator_apply,generator_apply,inner_smul_left,inner_smul_right,Complex.conj_I]
  linear_combination -Complex.I * e

def weighted (a : ℝ) (x : E) (s : ℝ) := Real.exp (-a*s) • G.op s x
theorem weighted_cont (a : ℝ) (x : E) : Continuous (G.weighted a x) := by
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (G.continuous x)

def segment (a T : ℝ) (x : E) := ∫ s in (0:ℝ)..T, G.weighted a x s

variable [CompleteSpace E]

theorem translated (a T t : ℝ) (x : E) :
    G.op t (G.segment a T x)=Real.exp (a*t) •
      ((∫ s in (0:ℝ)..(T+t), G.weighted a x s)-(∫ s in (0:ℝ)..t, G.weighted a x s)) := by
  let f := G.weighted a x
  have c := G.weighted_cont a x
  have v : IntervalIntegrable f volume 0 T := c.intervalIntegrable ..
  let L := (G.op t).restrictScalars ℝ
  change L (∫ s in (0:ℝ)..T, f s)=_
  rw [← L.intervalIntegral_comp_comm v]
  have e (s : ℝ) : L (f s)=Real.exp (a*t) • f (s+t) := by
    change (G.op t).restrictScalars ℝ (Real.exp (-a*s) • G.op s x)=_
    rw [map_smul]
    change Real.exp (-a*s) • G.op t (G.op s x)=Real.exp (a*t) • (Real.exp (-a*(s+t)) • G.op (s+t) x)
    rw [G.mul,add_comm t s,smul_smul,← Real.exp_add,show a*t+-a*(s+t)= -a*s by ring]
  simp_rw [e]; rw [intervalIntegral.integral_smul,intervalIntegral.integral_comp_add_right,zero_add]
  congr 1
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (c.intervalIntegrable 0 t) (c.intervalIntegrable t (T+t))
  exact eq_sub_of_add_eq' h

theorem segment_derivative (a T : ℝ) (x : E) :
    HasDerivAt (fun t => G.op t (G.segment a T x)) (a • G.segment a T x+(Real.exp (-a*T) • G.op T x-x)) 0 := by
  let f := G.weighted a x
  let F (t : ℝ) := ∫ s in (0:ℝ)..t, f s
  have c := G.weighted_cont a x
  have d (t : ℝ) : HasDerivAt F (f t) t := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have dT : HasDerivAt (fun t => F (T+t)) (f T) 0 := by
    simpa only [Function.comp_def,add_zero,one_smul] using (d (T+0)).scomp 0 ((hasDerivAt_id (0:ℝ)).const_add T)
  have da : HasDerivAt (fun t : ℝ => Real.exp (a*t)) a 0 := by
    simpa only [Function.comp_def,mul_zero,Real.exp_zero,mul_one,one_mul,id_eq] using ((hasDerivAt_id (0:ℝ)).const_mul a).exp
  simp_rw [G.translated]
  have q := da.smul (dT.sub (d 0))
  simpa only [F,f,segment,weighted,zero_mul,mul_zero,Real.exp_zero,one_smul,G.zero,add_zero,intervalIntegral.integral_same,sub_zero,add_comm] using q

theorem dense_domain : Dense (G.domain:Set E) := by
  intro x
  let f (t : ℝ) := ∫ s in (0:ℝ)..t, G.op s x
  have c := G.continuous x
  have d : HasDerivAt f x 0 := by
    simpa only [G.zero] using (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 0)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt)
  have m (t : ℝ) : f t∈G.domain := by
    have e := (G.segment_derivative 0 t x).differentiableAt
    simpa only [segment,weighted,neg_zero,zero_mul,Real.exp_zero,one_smul] using e
  apply mem_closure_of_tendsto d.tendsto_slope_zero
  apply Eventually.of_forall; intro t
  have h := G.domain.smul_mem ((t⁻¹:ℝ):ℂ) (m t)
  simpa only [f,zero_add,intervalIntegral.integral_same,sub_zero,Complex.real_smul] using h

/-- Both nonreal resolvent ranges follow using finite one-sided integrals.
The residual at the far endpoint is an isometry times exp(-1). -/
theorem solve (a T : ℝ) (atT : a*T=1) (y : E) :
    ∃ x : G.domain, a • (x:E)-G.velocity x=y := by
  let c := Real.exp (-a*T)
  have positive : 0≤c := (Real.exp_pos _).le
  have small : c<1 := Real.exp_lt_one_iff.mpr (by rw [neg_mul,atT]; norm_num)
  let B : E →L[ℂ] E := (c:ℂ) • G.op T
  have bd : ‖B‖≤c := (B.opNorm_le_bound positive (fun x => by
    change ‖(c:ℂ) • G.op T x‖≤c*‖x‖; rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg positive,G.norm]))
  let u := Units.oneSub B (bd.trans_lt small)
  let z := (↑u⁻¹ : E →L[ℂ] E) y
  have ez := congrArg (fun R : E →L[ℂ] E => R y) u.mul_inv
  change (u:E →L[ℂ] E) z=y at ez
  rw [Units.val_oneSub] at ez
  have sz : z-c • G.op T z=y := by simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,B,
    ContinuousLinearMap.smul_apply,Complex.real_smul] using ez
  let x : G.domain := ⟨G.segment a T z,(G.segment_derivative a T z).differentiableAt⟩
  refine ⟨x,?_⟩
  change a • G.segment a T z-deriv (fun s => G.op s (G.segment a T z)) 0=y
  rw [(G.segment_derivative a T z).deriv]
  exact (show a • G.segment a T z-(a • G.segment a T z+(c • G.op T z-z))=z-c • G.op T z by abel).trans sz

def translate (H : E →ₗ.[ℂ] E) (z : ℂ) (x : H.domain) := H x+z • (x:E)

theorem ranges : Function.Surjective (translate G.generator Complex.I) ∧
    Function.Surjective (translate G.generator (-Complex.I)) := by
  have sq (y : E) : Complex.I • (Complex.I • y)= -y := by rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  constructor
  · intro y; obtain ⟨x,hx⟩ := G.solve (-1) (-1) (by norm_num) (Complex.I • y)
    have e := congrArg (fun u : E => Complex.I • u) hx
    simp only [neg_one_smul,smul_sub,smul_neg,sq] at e
    refine ⟨x,?_⟩; change Complex.I • G.velocity x+Complex.I • (x:E)=y
    rw [← neg_inj,← e]; abel
  · intro y; obtain ⟨x,hx⟩ := G.solve 1 1 (by norm_num) (Complex.I • y)
    have e := congrArg (fun u : E => Complex.I • u) hx
    simp only [one_smul,smul_sub,sq] at e
    refine ⟨x,?_⟩; change Complex.I • G.velocity x+(-Complex.I) • (x:E)=y
    rw [neg_smul,← neg_inj,← e]; abel

omit [CompleteSpace E] in
private theorem paired {H T : E →ₗ.[ℂ] E} (h : H.IsFormalAdjoint T) (z : ℂ)
    (x : H.domain) (y : T.domain) :
    inner (𝕜 := ℂ) (translate H (conj z) x) (y:E)=inner (𝕜 := ℂ) (x:E) (translate T z y) := by
  simp only [translate,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,h x y,RingHomCompTriple.comp_apply,Complex.conj_conj,RingHom.id_apply]

/-- The generator of the strongly continuous group is self-adjoint on exactly
the vectors whose norm derivative at zero exists. -/
theorem selfAdjoint : IsSelfAdjoint G.generator := by
  let H := G.generator
  have hd : Dense (H.domain:Set E) := G.dense_domain
  have inc : H≤H.adjoint := G.symmetric.le_adjoint hd
  apply LinearPMap.isSelfAdjoint_def.2; apply Eq.symm
  apply LinearPMap.eq_of_le_of_domain_eq inc
  apply le_antisymm inc.1; intro x hx
  let v : H.adjoint.domain := ⟨x,hx⟩
  obtain ⟨y,hy⟩ := G.ranges.2 (translate H.adjoint (-Complex.I) v)
  have eq (w : E) : inner (𝕜 := ℂ) x w=inner (𝕜 := ℂ) (y:E) w := by
    obtain ⟨z,rfl⟩ := G.ranges.1 w
    have hx' := paired (H.adjoint_isFormalAdjoint hd) Complex.I v z
    have hy' := paired G.symmetric Complex.I y z
    rw [Complex.conj_I] at hx' hy'
    exact hx'.symm.trans ((congrArg (fun t : E => inner (𝕜 := ℂ) t (z:E)) hy.symm).trans hy')
  exact (ext_inner_right ℂ eq) ▸ y.property

omit [CompleteSpace E] in
theorem schrodinger (x : G.domain) (s : ℝ) :
    HasDerivAt (fun t => G.op t (x:E)) ((-Complex.I) • G.op s (G.generator x)) s := by
  have g := (G.op s).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt 0 (G.derivative x)
  have d : HasDerivAt (fun h => G.op s (G.op h (x:E))) (G.op s (G.velocity x)) 0 := g
  have hshift : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id s).sub_const s
  have shift := d.scomp_of_eq s hshift (sub_self s).symm
  simp only [Function.comp_def,G.mul,sub_self,one_smul,id_eq,show ∀ t : ℝ, s+(t-s)=t from fun t => by ring] at shift
  simpa only [generator_apply,map_smul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] using shift

end Group
end
end MemoryProofs.UnitaryGenerator

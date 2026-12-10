import MemoryProofs.CyclicHilbert
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

namespace MemoryProofs.CyclicActions
open MemoryProofs.CyclicHilbert Finsupp Filter UniformSpace
open scoped InnerProductSpace Topology
noncomputable section
variable {A : Type*} (G : Gram A) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Extend through the null space and completion of the thermal form. -/
def prolong (p : Vector G →L[ℂ] E) : Space G →L[ℂ] E :=
  let f := Completion.extension p
  have hc : Continuous f := Completion.uniformContinuous_extension.continuous
  have e (x : Vector G) : f (x : Space G)=p x := Completion.extension_coe p.uniformContinuous x
  { toFun := f
    map_add' := fun x y => Completion.induction_on₂ x y
      (isClosed_eq (hc.comp (continuous_fst.add continuous_snd)) ((hc.comp continuous_fst).add (hc.comp continuous_snd)))
      (fun a b => by rw [← Completion.coe_add,e,e,e,map_add])
    map_smul' := fun c x => Completion.induction_on x
      (isClosed_eq (hc.comp (continuous_const.smul continuous_id)) (continuous_const.smul hc))
      (fun a => by rw [← Completion.coe_smul,e,e,map_smul]; rfl)
    cont := hc }

theorem prolong_embed (p : Vector G →L[ℂ] E) (x : Vector G) : prolong G p (embed G x)=p x :=
  Completion.extension_coe p.uniformContinuous x

def extend (f : A → E) (c : ℝ) (bd : ∀ x : Vector G, ‖linearCombination ℂ f x‖≤c*‖x‖) : Space G →L[ℂ] E :=
  let p : Vector G →ₗ[ℂ] E := linearCombination ℂ f
  prolong G (p.mkContinuous c bd)

theorem extend_ket (f : A → E) (c : ℝ) (bd : ∀ x : Vector G, ‖linearCombination ℂ f x‖≤c*‖x‖) (i : A) :
    extend G f c bd (ket G i)=f i := by
  rw [extend,ket,prolong_embed]
  change linearCombination ℂ f (single i 1)=f i
  simp

theorem ext_ket {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] (f g : Space G →L[ℂ] E')
    (h : ∀ i, f (ket G i)=g (ket G i)) : f=g := by
  apply ContinuousLinearMap.ext; intro x
  refine congrFun ((dense G).equalizer f.continuous g.continuous ?_) x
  funext l
  simp only [Function.comp_apply,linearCombination_apply,Finsupp.sum,map_sum,map_smul,h]

omit [CompleteSpace E] in
theorem lift_norm (f : A → E) (iso : ∀ i j, inner (𝕜 := ℂ) (f i) (f j)=G.kernel i j)
    (x : Vector G) : ‖linearCombination ℂ f x‖=‖x‖ := by
  have e := form_gram f x x
  rw [show (fun i j => inner (𝕜 := ℂ) (f i) (f j))=G.kernel from funext (fun i => funext (iso i))] at e
  have n : (form G.kernel x x).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have q := congrArg Complex.re e
  rw [n] at q
  have a : (inner (𝕜 := ℂ) (linearCombination ℂ f x) (linearCombination ℂ f x)).re=‖linearCombination ℂ f x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [a] at q
  nlinarith [norm_nonneg x,norm_nonneg (linearCombination ℂ f x)]

def lift (f : A → E) (iso : ∀ i j, inner (𝕜 := ℂ) (f i) (f j)=G.kernel i j) : Space G →L[ℂ] E :=
  extend G f 1 (fun x => (lift_norm G f iso x).le.trans_eq (one_mul _).symm)

theorem lift_ket (f : A → E) (iso : ∀ i j, inner (𝕜 := ℂ) (f i) (f j)=G.kernel i j) (i : A) :
    lift G f iso (ket G i)=f i := extend_ket G f 1 _ i

theorem lift_isometry (f : A → E) (iso : ∀ i j, inner (𝕜 := ℂ) (f i) (f j)=G.kernel i j)
    (x : Space G) : ‖lift G f iso x‖=‖x‖ := by
  refine congrFun ((dense G).equalizer ((lift G f iso).continuous.norm) continuous_norm ?_) x
  funext l
  change ‖lift G f iso (linearCombination ℂ (ket G) l)‖=‖linearCombination ℂ (ket G) l‖
  have e : lift G f iso (linearCombination ℂ (ket G) l)=linearCombination ℂ f l := by
    simp only [linearCombination_apply,Finsupp.sum,map_sum,map_smul,lift_ket]
  rw [e,total]
  exact (lift_norm G f iso l).trans (@Completion.norm_coe (Vector G) _ l).symm

end
end MemoryProofs.CyclicActions

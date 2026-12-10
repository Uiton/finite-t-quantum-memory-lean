import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

namespace MemoryProofs.CyclicHilbert
open Finset Filter Finsupp UniformSpace
open scoped InnerProductSpace Topology ComplexConjugate BigOperators
noncomputable section
variable {A : Type*}

def form (K : A → A → ℂ) (x y : A →₀ ℂ) :=
  conj (linearCombination ℂ (fun i => conj (linearCombination ℂ (K i) y)) x)

theorem form_sum (K : A → A → ℂ) (x y : A →₀ ℂ) : form K x y =
    ∑ i ∈ x.support, ∑ j ∈ y.support, conj (x i)*(y j*K i j) := by
  simp [form,linearCombination_apply,Finsupp.sum,Finset.mul_sum,smul_eq_mul]

theorem form_limit {D : Type*} {l : Filter D} (k : D → A → A → ℂ) (K : A → A → ℂ)
    (h : ∀ i j, Tendsto (fun d => k d i j) l (𝓝 (K i j))) (x y : A →₀ ℂ) :
    Tendsto (fun d => form (k d) x y) l (𝓝 (form K x y)) := by
  simp only [form_sum]
  exact tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ => ((h i j).const_mul _).const_mul _))

theorem form_gram {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : A → E) (x y : A →₀ ℂ) : form (fun i j => inner (𝕜 := ℂ) (v i) (v j)) x y =
      inner (𝕜 := ℂ) (linearCombination ℂ v x) (linearCombination ℂ v y) := by
  simp only [form_sum,linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _; ring

structure Gram (A : Type*) where
  kernel : A → A → ℂ
  herm : ∀ x y, conj (form kernel y x)=form kernel x y
  positive : ∀ x, 0≤(form kernel x x).re

/-- A convergent family of actual Hilbert-space Gram matrices produces
the full positive form on arbitrary finite linear combinations. -/
def fromLimit {D : Type*} (l : Filter D) [NeBot l] {E : D → Type*}
    [∀ d, SeminormedAddCommGroup (E d)] [∀ d, InnerProductSpace ℂ (E d)]
    (v : ∀ d, A → E d) (K : A → A → ℂ)
    (cv : ∀ i j, Tendsto (fun d => inner (𝕜 := ℂ) (v d i) (v d j)) l (𝓝 (K i j))) : Gram A where
  kernel := K
  herm x y := by
    have hx := form_limit _ K cv x y
    have hy := Complex.continuous_conj.continuousAt.tendsto.comp (form_limit _ K cv y x)
    exact tendsto_nhds_unique (hy.congr (fun d => by simp [Function.comp_def,form_gram])) hx
  positive x := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (form_limit _ K cv x x)
    exact ge_of_tendsto h (Eventually.of_forall fun d => by
      dsimp only [Function.comp_apply]; rw [form_gram]; exact inner_self_nonneg (𝕜 := ℂ) (x := linearCombination ℂ (v d) x))

variable (G : Gram A)
def Vector (_ : Gram A) := A →₀ ℂ
instance : AddCommGroup (Vector G) := inferInstanceAs (AddCommGroup (A →₀ ℂ))
instance : Module ℂ (Vector G) := inferInstanceAs (Module ℂ (A →₀ ℂ))

private def core : PreInnerProductSpace.Core ℂ (Vector G) where
  inner := form G.kernel
  conj_inner_symm := G.herm
  re_inner_nonneg := G.positive
  add_left x y z := by simp [form,map_add]
  smul_left x y r := by change form G.kernel (r • (x:A →₀ ℂ)) y = _; simp [form,map_smul,smul_eq_mul]

instance : SeminormedAddCommGroup (Vector G) := @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ (core G)
instance : InnerProductSpace ℂ (Vector G) :=
  letI c := core G
  letI : NormedSpace ℂ (Vector G) := @InnerProductSpace.Core.toSeminormedSpace ℂ _ _ _ _ c
  { c with norm_sq_eq_re_inner := fun x => Real.sq_sqrt (G.positive x) }

abbrev Space := Completion (Vector G)
def embed : Vector G →L[ℂ] Space G := Completion.toComplL
def ket (i : A) : Space G := embed G (Finsupp.single i 1)

theorem gram_ket (i j : A) : inner (𝕜 := ℂ) (ket G i) (ket G j)=G.kernel i j := by
  unfold ket embed; simp only [Completion.coe_toComplL,Completion.inner_coe]
  change form G.kernel (Finsupp.single i 1) (Finsupp.single j 1)=_
  simp [form]

theorem total (x : A →₀ ℂ) : (linearCombination ℂ (ket G) x) = embed G x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,hx,hy]
    exact ((embed G).map_add x y).symm
  | single a c =>
    rw [linearCombination_single,ket,← map_smul]
    apply congrArg (embed G)
    change c • Finsupp.single a (1:ℂ)=_
    simp [Finsupp.smul_single]

theorem dense : DenseRange (linearCombination ℂ (ket G)) := by
  have eq : (fun x : A →₀ ℂ => linearCombination ℂ (ket G) x) = (fun x : Vector G => embed G x) := funext (total G)
  rw [show (⇑(linearCombination ℂ (ket G))) = _ from eq]
  exact (Completion.denseRange_coe (α := Vector G))

end
end MemoryProofs.CyclicHilbert

import MemoryProofs.ContinuumDynamics
import MemoryProofs.WickCommutator
import Mathlib.Analysis.InnerProductSpace.LinearPMap

namespace MemoryProofs.GaussianFields
open Matrix Finset Finsupp Filter MemoryProofs.Thermal MemoryProofs.ThermalHistories MemoryProofs.ThermalRepresentation
open MemoryProofs.GaussianVectors MemoryProofs.ThermalSynthesis MemoryProofs.ContinuumDynamics
open scoped Topology InnerProductSpace
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable (b : Bath J)
abbrev Label (S J : Type*) := Mat S × RWord J
def total := linearCombination ℂ (fun p : Label S J => bra b p.1 p.2)
def core (S : Type*) [Fintype S] [DecidableEq S] (b : Bath J) := LinearMap.range (total (S := S) b)
def base (p : Label S J) : core S b :=
  ⟨bra b p.1 p.2, ⟨single p 1,by simp [total]⟩⟩

theorem dense : Dense (core S b:Set (Space S b)) := by
  rw [dense_iff_closure_eq]
  have h : (core S b).topologicalClosure=⊤ := by
    unfold core total; rw [Finsupp.range_linearCombination]; exact polynomial_total b
  exact congrArg (fun s : Submodule ℂ (Space S b) => (s:Set (Space S b))) h

theorem total_test (x y : Space S b) (h : ∀ (p : Label S J), inner (𝕜 := ℂ) (bra b p.1 p.2) x=inner (𝕜 := ℂ) (bra b p.1 p.2) y) : x=y := by
  apply ext_inner_left ℂ
  intro z
  have f : Continuous (fun q : Space S b => inner (𝕜 := ℂ) q x) := continuous_id.inner continuous_const
  have g : Continuous (fun q : Space S b => inner (𝕜 := ℂ) q y) := continuous_id.inner continuous_const
  refine (closure_minimal (s := (core S b:Set (Space S b))) (t := {w | inner (𝕜 := ℂ) w x=inner (𝕜 := ℂ) w y}) ?_ (isClosed_eq f g)) (dense b z)
  rintro _ ⟨v,rfl⟩
  change inner (𝕜 := ℂ) (total b v) x=inner (𝕜 := ℂ) (total b v) y
  simp only [total,linearCombination_apply,Finsupp.sum,sum_inner,inner_smul_left,h]

def col (a : J×ℝ) := linearCombination ℂ (fun p : Label S J => base b (p.1,p.2++[a]))

theorem mixed (a : J×ℝ) (v u : Label S J →₀ ℂ) :
    inner (𝕜 := ℂ) ((col b a v:core S b):Space S b) (total b u)=
      inner (𝕜 := ℂ) (total b v) ((col b a u:core S b):Space S b) := by
  have gram (p q : Label S J) : inner (𝕜 := ℂ) (bra b p.1 (p.2++[a])) (bra b q.1 q.2)=
      inner (𝕜 := ℂ) (bra b p.1 p.2) (bra b q.1 (q.2++[a])) := by simp [gram_pure,List.append_assoc]
  simp only [col,total,linearCombination_apply,Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    sum_inner,inner_sum,inner_smul_left,inner_smul_right,base,gram]

theorem null (a : J×ℝ) : LinearMap.ker (total (S := S) b)≤LinearMap.ker (col (S := S) b a) := by
  intro v hv; change total b v=0 at hv; change col b a v=0
  apply Subtype.ext
  apply total_test b; intro p
  have e := mixed b a (single p 1) v
  rw [hv,inner_zero_right] at e
  simp only [total,linearCombination_single,one_smul] at e
  simpa using e.symm

/-- All real frequency-smeared coupling fields share the same dense invariant
polynomial domain. Coincident labels retain their multiplicity in the Wick form. -/
def field (a : J×ℝ) : core S b →ₗ[ℂ] core S b :=
  ((LinearMap.ker (total b)).liftQ (col b a) (null b a)).comp (total b).quotKerEquivRange.symm.toLinearMap

theorem at_total (a : J×ℝ) (v : Label S J →₀ ℂ) :
    field b a ((total b).rangeRestrict v)=col b a v := by
  unfold field; rw [LinearMap.comp_apply]; change (LinearMap.ker (total b)).liftQ _ _ ((total b).quotKerEquivRange.symm ⟨total b v,_⟩)=_
  rw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl

theorem at_base (a : J×ℝ) (p : Label S J) :
    field b a (base b p)=base b (p.1,p.2++[a]) := by
  have e : base b p=(total b).rangeRestrict (single p 1) := by apply Subtype.ext; simp [base,total]
  rw [e,at_total]; simp [col]

def unbounded (a : J×ℝ) : Space S b →ₗ.[ℂ] Space S b where
  domain := core S b
  toFun := (core S b).subtype.comp (field b a)

theorem symmetric (a : J×ℝ) : (unbounded (S := S) b a).IsFormalAdjoint (unbounded b a) := by
  intro x y
  obtain ⟨v,hv⟩ := x.property
  obtain ⟨u,hu⟩ := y.property
  have ex : x=(total b).rangeRestrict v := Subtype.ext hv.symm
  have ey : y=(total b).rangeRestrict u := Subtype.ext hu.symm
  change inner (𝕜 := ℂ) ((field b a x:core S b):Space S b) (y:Space S b)=
    inner (𝕜 := ℂ) (x:Space S b) ((field b a y:core S b):Space S b)
  rw [ex,ey,at_total,at_total]; exact mixed b a v u

def contraction (a c : J×ℝ) := ContourLimit.independent (TensorReservoir.kernel b.μ b.β id)
  (a.1,RealProgram.phase a.2) (c.1,RealProgram.phase c.2)

/-- Canonical commutation relation on the entire common polynomial domain. -/
theorem ccr (a c : J×ℝ) (x : core S b) :
    field b a (field b c x)-field b c (field b a x)=(contraction b a c-contraction b c a) • x := by
  have on (p : Label S J) : field b a (field b c (base b p))-field b c (field b a (base b p))=
      (contraction b a c-contraction b c a) • base b p := by
    simp only [at_base]; apply Subtype.ext; apply total_test b; intro q
    change inner (𝕜 := ℂ) (bra b q.1 q.2) (bra b p.1 ((p.2++[c])++[a])-bra b p.1 ((p.2++[a])++[c]))=_
    simp only [inner_sub_right,Submodule.coe_smul_of_tower,base,inner_smul_right,gram_pure,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,complexWord,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    rw [← mul_sub,WickCommutator.adjacent]; unfold contraction; ring
  obtain ⟨v,hv⟩ := x.property
  have bx : x=linearCombination ℂ (base b) v := by
    apply Subtype.ext; change (x:Space S b)=_
    rw [← hv]; simp only [total,linearCombination_apply,Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul_of_tower,base]
  rw [bx]
  simp only [linearCombination_apply,Finsupp.sum,map_sum,map_smul,← sum_sub_distrib,← smul_sub,on,Finset.smul_sum]
  apply sum_congr rfl; intro i _; exact smul_comm _ _ _

end
end MemoryProofs.GaussianFields

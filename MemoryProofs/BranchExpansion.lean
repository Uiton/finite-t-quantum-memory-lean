import MemoryProofs.LabelledDyson
import MemoryProofs.OrderedVolume

namespace MemoryProofs.BranchExpansion
open MemoryProofs.Thermal MemoryProofs.LabelledDyson MemoryProofs.Dyson
open Finset Matrix Filter MeasureTheory
open scoped Matrix.L2OpNorm BigOperators Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance : NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

structure Expansion (α : Type*) (X : Mat I) where
  term : α → Mat I
  absolute : Summable (fun a => ‖term a‖)
  identity : HasSum term X

namespace Expansion
variable {α β : Type*} {X Y : Mat I}

def left (A : Mat I) (p : Expansion α X) : Expansion α (A*X) where
  term i := A*p.term i
  absolute := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le ..) (p.absolute.mul_left ‖A‖)
  identity := p.identity.mul_left A

def right (p : Expansion α X) (A : Mat I) : Expansion α (X*A) where
  term i := p.term i*A
  absolute := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le ..) (p.absolute.mul_right ‖A‖)
  identity := p.identity.mul_right A

def product (p : Expansion α X) (q : Expansion β Y) : Expansion (α × β) (X*Y) where
  term i := p.term i.1*q.term i.2
  absolute := p.absolute.mul_norm q.absolute
  identity := p.identity.mul q.identity (summable_mul_of_summable_norm p.absolute q.absolute)

def adj (p : Expansion α X) : Expansion α Xᴴ where
  term i := (p.term i)ᴴ
  absolute := by simpa only [Matrix.l2_opNorm_conjTranspose] using p.absolute
  identity := p.identity.star

def changeTarget (p : Expansion α X) (h : X=Y) : Expansion α Y :=
  ⟨p.term,p.absolute,h ▸ p.identity⟩

def byOrder (p : Expansion α X) (deg : α → ℕ × ℕ) (B : ℝ) (k n : ℕ) : ℂ :=
  ∑' a : deg ⁻¹' {(k,n)}, (p.term a).trace / (B:ℂ)

theorem trace_orders (p : Expansion α X) (deg : α → ℕ × ℕ) (B : ℝ) :
    MomentEstimates.value (p.byOrder deg B) = X.trace/(B:ℂ) := by
  have ht : HasSum (fun a => (p.term a).trace) X.trace :=
    p.identity.map (Matrix.traceAddMonoidHom I ℂ) (by
      change Continuous (fun A : Mat I => ∑ i, A i i); fun_prop)
  have hd := (ht.div_const (B:ℂ)).tsum_fiberwise deg
  exact hd.summable.tsum_prod.symm.trans hd.tsum_eq

end Expansion

def exponential {J : Type*} [Fintype J] (A : Mat I) (B : J → Mat I) (t : ℝ) (ht : 0≤t) :
    Expansion (History J) (prop (A+∑ j, B j) t) :=
  let body : Expansion (History J) (prop (-A) t*prop (A+∑ j, B j) t) :=
    ⟨fun w => LabelledDyson.term (translated A B) w.1 w.2 t,
      absolute _ (translated_cont A B) ht,interaction_sum A B ht⟩
  (body.left (prop A t)).changeTarget (by rw [← mul_assoc,cancel_prop,one_mul])

def interaction {J : Type*} [Fintype J] (A : Mat I) (B : J → Mat I) (t : ℝ) (ht : 0≤t) :
    Expansion (History J) (prop (-A) t*prop (A+∑ j, B j) t) :=
  ⟨fun w => LabelledDyson.term (translated A B) w.1 w.2 t,
    absolute _ (translated_cont A B) ht,interaction_sum A B ht⟩

def heat (H : Mat I) (z : ℂ) := NormedSpace.exp ℂ (z • H)

theorem scaled_prop (H : Mat I) (z : ℂ) (t : ℝ) :
    prop (z • H) t=heat H ((t:ℂ)*z) := by
  unfold Dyson.prop heat
  rw [NormedSpace.exp_eq_exp ℝ ℂ (Mat I)]
  congr 1
  rw [← Complex.real_smul,smul_assoc]

def heatBranch {J : Type*} [Fintype J] (H₀ : Mat I) (W : J → Mat I) (z : ℂ) (t : ℝ) (ht : 0≤t) :
    Expansion (History J) (heat (H₀+∑ j, W j) ((t:ℂ)*z)) :=
  (exponential (z • H₀) (fun j => z • W j) t ht).changeTarget (by rw [← Finset.smul_sum,← smul_add,scaled_prop])

end
end MemoryProofs.BranchExpansion

import MemoryProofs.CSSLogicalCNOT
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic

namespace MemoryProofs.CSSQuotientBasis

open Matrix Finset MemoryProofs.PhysicalCNOT MemoryProofs
open scoped BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {I S : Type*} [AddCommGroup S] [Module CNOT.Bit S]
local notation "Bit" => CNOT.Bit
variable (h : (CNOT.Bits I) →ₗ[Bit] S) (X : Submodule Bit (CNOT.Bits I))

/-- X stabilizers act inside the kernel of the Z-check map. Logical
labels are the additive quotient of that kernel by these translations. -/
abbrev inKernel (h : (CNOT.Bits I) →ₗ[Bit] S) (X : Submodule Bit (CNOT.Bits I)) := X.comap (LinearMap.ker h).subtype
abbrev Label := (LinearMap.ker h) ⧸ inKernel h X

def retract : (CNOT.Bits I) →ₗ[Bit] (LinearMap.ker h) :=
  Classical.choose ((LinearMap.exists_leftInverse_of_injective (LinearMap.ker h).subtype (Submodule.ker_subtype (LinearMap.ker h))))

theorem retract_on_zero (v : (LinearMap.ker h)) : retract h v.val=v :=
  LinearMap.congr_fun
    (Classical.choose_spec ((LinearMap.exists_leftInverse_of_injective (LinearMap.ker h).subtype (Submodule.ker_subtype (LinearMap.ker h))))) v

/-- Extend the quotient label additively to the ambient physical
computational-basis labels. Its value on the code support is canonical. -/
def label : (CNOT.Bits I) →ₗ[Bit] Label h X :=
  (inKernel h X).mkQ.comp (retract h)

theorem label_on_zero (v : (LinearMap.ker h)) :
    label h X v.val=(inKernel h X).mkQ v := by
  simp only [label,LinearMap.comp_apply,retract_on_zero]

theorem stabilizer_label (orth : X≤(LinearMap.ker h)) (v : X) : label h X v.val=0 := by
  let u : (LinearMap.ker h) := ⟨v.val,orth v.property⟩
  rw [show v.val=u.val from rfl,label_on_zero,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact v.property

theorem binary_label (l : Label h X) : l+l=0 := by
  rw [← two_smul Bit,show (2:Bit)=0 by decide,zero_smul]

variable [Fintype I] [DecidableEq I] [DecidableEq S]

/-- The physical ideal CNOT acts on the actual CSS quotient labels by
binary addition. This holds for any common normalization of the columns. -/
theorem physical_action [Fintype (Label h X)] [DecidableEq (Label h X)] (a : ℂ) :
    let A := CSSLogicalCNOT.cosetColumn h.toAddMonoidHom (label h X).toAddMonoidHom a
    let F := A ⊗ₖ A
    G*F=F*CSSLogicalCNOT.logicalGate := by
  exact CSSLogicalCNOT.exact_coset_action h.toAddMonoidHom (label h X).toAddMonoidHom a
    (binary_label h X)

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
private def fiberEquiv (orth : X≤LinearMap.ker h) (l : Label h X) :
    X ≃ {v : CNOT.Bits I // h v=0 ∧ label h X v=l} := by
  let r := Classical.choose ((inKernel h X).mkQ_surjective l)
  have hr := Classical.choose_spec ((inKernel h X).mkQ_surjective l)
  have hz : h r.val=0 := r.property
  have hr' : label h X r.val=l := (label_on_zero h X r).trans hr
  refine {
    toFun := fun x => ⟨x.val+r.val,?_⟩
    invFun := fun v => ⟨v.val-r.val,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have hx : h x.val=0 := orth x.property
    simp [hx,hz,stabilizer_label h X orth x,hr']
  · have hp : h (v.val-r.val)=0 := by rw [map_sub,v.property.1,hz,sub_self]
    let y : LinearMap.ker h := ⟨v.val-r.val,hp⟩
    have hy : (inKernel h X).mkQ y=0 := by
      rw [← label_on_zero]
      change label h X (v.val-r.val)=0
      rw [map_sub,v.property.2,hr',sub_self]
    exact (Submodule.Quotient.mk_eq_zero (inKernel h X)).mp hy
  · intro x
    apply Subtype.ext
    exact add_sub_cancel_right x.val r.val
  · intro v
    apply Subtype.ext
    exact sub_add_cancel v.val r.val

/-- The actual binary CSS cosets all have the same cardinality, equal to
the number of X-stabilizer translations. -/
theorem fiber_count [Fintype X] [DecidableEq (Label h X)]
    (orth : X≤LinearMap.ker h) (l : Label h X) :
    (univ.filter (fun v => h v=0 ∧ label h X v=l)).card=Fintype.card X := by
  calc
    _ = Fintype.card {v : CNOT.Bits I // h v=0 ∧ label h X v=l} :=
      (Fintype.card_subtype _).symm
    _ = _ := (Fintype.card_congr (fiberEquiv h X orth l)).symm

/-- The quotient columns are orthonormal with the common codeword
normalization. -/
theorem orthonormal_columns [Fintype X] [Fintype (Label h X)] [DecidableEq (Label h X)]
    (orth : X≤LinearMap.ker h) (a : ℂ) (norm : (Fintype.card X:ℂ)*(star a*a)=1) :
    let F := CSSLogicalCNOT.cosetColumn h.toAddMonoidHom (label h X).toAddMonoidHom a
    Fᴴ*F=1 := by
  intro F
  ext l j
  simp only [F,CSSLogicalCNOT.cosetColumn,Matrix.mul_apply,Matrix.conjTranspose_apply,
    LinearMap.toAddMonoidHom_coe,Matrix.one_apply]
  by_cases e : l=j
  · subst j
    simp only [if_true,apply_ite star,star_zero,ite_mul,zero_mul,mul_ite,mul_zero,ite_self]
    rw [← Finset.sum_filter]
    calc
      _ = ∑ _x ∈ univ.filter (fun v => h v=0 ∧ label h X v=l), star a*a := by
        apply sum_congr rfl
        intro x hx
        rw [if_pos (mem_filter.mp hx).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,fiber_count h X orth]; exact norm
  · rw [if_neg e]
    apply sum_eq_zero
    intro x _
    by_cases hq : h x=0 ∧ label h X x=l
    · have ne : ¬(h x=0 ∧ label h X x=j) := fun hj => e (hq.2.symm.trans hj.2)
      simp only [if_pos hq,if_neg ne,mul_zero]
    · simp only [if_neg hq,star_zero,zero_mul]

/-- The exact zero-check computational support and the X-orbit periodicity
are both satisfied by the quotient columns. -/
theorem stabilizer_gauge [DecidableEq (Label h X)]
    (orth : X≤LinearMap.ker h) (a : ℂ) (v : X) (k : S →+ Bit) :
    let F := CSSLogicalCNOT.cosetColumn h.toAddMonoidHom (label h X).toAddMonoidHom a
    let A := mono (fun x => x+v.val) (fun _ => 1)
    let B := mono (id : CNOT.Bits I → CNOT.Bits I) (fun x => sign (k (h x)))
    A*F=F ∧ B*F=F := by
  intro F A B
  have product (f : CNOT.Bits I → CNOT.Bits I) (g : CNOT.Bits I → ℂ) (x : CNOT.Bits I)
      (l : Label h X) : (mono f g*F) x l=g x*F (f x) l := by
    simp only [Matrix.mul_apply,mono,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  constructor
  · ext x l
    have hx : h v.val=0 := orth v.property
    change (mono (fun x => x+v.val) (fun _ => 1)*F) x l=F x l
    rw [product,one_mul]
    simp [F,CSSLogicalCNOT.cosetColumn,hx,stabilizer_label h X orth v]
  · ext x l
    change (mono id (fun x => sign (k (h x)))*F) x l=F x l
    rw [product]
    by_cases eq : h x=0
    · simp [F,CSSLogicalCNOT.cosetColumn,eq]
    · simp [F,CSSLogicalCNOT.cosetColumn,eq]

omit [Fintype I] [DecidableEq I] in
/-- States on the zero Z-check support that are invariant under all X
translations are exactly the span of these logical columns. -/
theorem ground_span [Fintype (Label h X)] [DecidableEq (Label h X)]
    (a : ℂ) (a0 : a≠0) (ψ : CNOT.Bits I → ℂ)
    (support : ∀ v, h v≠0 → ψ v=0)
    (fixed : ∀ (v : CNOT.Bits I) (x : X), ψ (v+x.val)=ψ v) :
    let F := CSSLogicalCNOT.cosetColumn h.toAddMonoidHom (label h X).toAddMonoidHom a
    ∃ coefficients, F *ᵥ coefficients=ψ := by
  intro F
  let rep (l : Label h X) := Classical.choose ((inKernel h X).mkQ_surjective l)
  have eq (l : Label h X) : label h X (rep l).val=l :=
    (label_on_zero h X (rep l)).trans (Classical.choose_spec ((inKernel h X).mkQ_surjective l))
  refine ⟨fun l => a⁻¹*ψ (rep l).val,?_⟩
  ext v
  by_cases hz : h v=0
  · let l := label h X v
    have hsub : h (v-(rep l).val)=0 := by rw [map_sub,hz,show h (rep l).val=0 from (rep l).property,sub_self]
    let y : LinearMap.ker h := ⟨v-(rep l).val,hsub⟩
    have ly : (inKernel h X).mkQ y=0 := by
      rw [← label_on_zero]
      change label h X (v-(rep l).val)=0
      rw [map_sub,eq,sub_self]
    let x : X := ⟨y.val,(Submodule.Quotient.mk_eq_zero (inKernel h X)).mp ly⟩
    have translation : (rep l).val+x.val=v := by
      change (rep l).val+(v-(rep l).val)=v
      abel
    have orbit : ψ (rep l).val=ψ v := (fixed (rep l).val x).symm.trans (congrArg ψ translation)
    change (∑ j, F v j*(a⁻¹*ψ (rep j).val))=ψ v
    simp [F,CSSLogicalCNOT.cosetColumn,hz,ite_mul,a0,← mul_assoc,orbit,l]
  · change (∑ j, F v j*(a⁻¹*ψ (rep j).val))=ψ v
    simp [F,CSSLogicalCNOT.cosetColumn,hz,support v hz]

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
/-- Finite X-translation orbits have a common positive normalization. -/
theorem orbit_normalization [Fintype X] :
    ∃ a : ℂ, a≠0 ∧ (Fintype.card X:ℂ)*(star a*a)=1 := by
  let n := (Fintype.card X:ℝ)
  have hn : 0<n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card X)
  let r := Real.sqrt n
  have hr : r≠0 := (Real.sqrt_pos.2 hn).ne'
  have sq : r^2=n := Real.sq_sqrt hn.le
  have real : n*(r⁻¹*r⁻¹)=1 := by
    rw [← sq]
    field_simp
    ring
  refine ⟨(r⁻¹:ℝ),?_,?_⟩
  · exact_mod_cast inv_ne_zero hr
  · simpa only [n,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one] using
      congrArg Complex.ofReal real

end
end MemoryProofs.CSSQuotientBasis

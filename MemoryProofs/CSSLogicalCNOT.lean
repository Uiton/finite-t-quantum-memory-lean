import MemoryProofs.PhysicalCNOT
import Mathlib.Tactic

namespace MemoryProofs.CSSLogicalCNOT
open Matrix Finset MemoryProofs.PhysicalCNOT
open scoped BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {I S L : Type*} [Fintype I] [DecidableEq I] [DecidableEq S] [AddCommGroup S]
  [Fintype L] [DecidableEq L] [AddCommGroup L]
local notation "Bits" => (MemoryProofs.CNOT.Bits I)

/-- Codeword amplitudes in a CSS coset basis. The first additive label
tests the computational-basis support, and the second gives the
logical coset inside that support. -/
def cosetColumn (h : Bits →+ S) (logical : Bits →+ L) (a : ℂ) : Matrix Bits L ℂ :=
  fun x l => if h x=0 ∧ logical x=l then a else 0

def logicalGate : Matrix (L × L) (L × L) ℂ := mono (fun p => (p.1,p.2+p.1)) (fun _ => 1)

/-- Transversal physical CNOT realizes logical bitwise addition on two
identically encoded CSS blocks. The proof uses the actual support
characters and preserves the amplitudes of arbitrary logical inputs. -/
theorem exact_coset_action (h : Bits →+ S) (logical : Bits →+ L) (a : ℂ)
    (two : ∀ x : L, x+x=0) :
    let F := cosetColumn h logical a ⊗ₖ cosetColumn h logical a
    PhysicalCNOT.G*F=F*logicalGate := by
  intro F
  ext ⟨u,v⟩ ⟨j,k⟩
  have lhs : (PhysicalCNOT.G*F : Matrix (Bits × Bits) (L × L) ℂ) (u,v) (j,k)=F (u,v+u) (j,k) := by
    simp [PhysicalCNOT.G,mono,Matrix.mul_apply,MemoryProofs.CNOT.gate,ite_mul]
  have rhs : (F*logicalGate : Matrix (Bits × Bits) (L × L) ℂ) (u,v) (j,k)=F (u,v) (j,k+j) := by
    have pair (s : L × L) : (j,k)=(s.1,s.2+s.1) ↔ s=(j,k+j) := by
      constructor
      · intro h
        have jh : j=s.1 := congrArg Prod.fst h
        have kh : k=s.2+s.1 := congrArg Prod.snd h
        apply Prod.ext jh.symm
        change s.2=k+j
        rw [jh,kh,add_assoc,two,add_zero]
      · intro h
        rw [h]
        simp [add_assoc,two]
    simp [logicalGate,mono,Matrix.mul_apply,mul_ite,pair]
  rw [lhs,rhs]
  simp only [F,cosetColumn,Matrix.kronecker_apply,map_add]
  have eq : logical v+j=k ↔ logical v=k+j := by
    constructor
    · intro h
      rw [← h,add_assoc,two,add_zero]
    · intro h
      rw [h,add_assoc,two,add_zero]
  by_cases hu : h u=0 <;> by_cases hq : logical u=j <;>
    simp [hu,hq,eq]

/-- The logical addition is itself a unitary involution for binary
logical labels. -/
theorem logical_gate_unit (two : ∀ x : L, x+x=0) :
    (logicalGate (L := L))ᴴ*logicalGate=1 := by
  have invol : Function.Involutive (fun p : L × L => (p.1,p.2+p.1)) := by
    intro x
    ext <;> simp [add_assoc,two]
  unfold logicalGate
  rw [mono_herm _ _ invol (by simp),mono_mul]
  have eq : (fun v : L × L => ((v.1,v.2+v.1).1,(v.1,v.2+v.1).2+(v.1,v.2+v.1).1))=id :=
    funext invol
  simpa only [eq,one_mul] using (mono_id (D := L × L))

end
end MemoryProofs.CSSLogicalCNOT

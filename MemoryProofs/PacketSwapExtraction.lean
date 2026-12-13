import MemoryProofs.PacketRestart
import MemoryProofs.DecodedProtocol

namespace MemoryProofs.PacketSwapExtraction
open Matrix Finset MemoryProofs.Thermal MemoryProofs.CarrierSwap
open scoped Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

def fixedColumn (base : L) (χ : B → ℂ) (x : L × B) :=
  if x.1=base then χ x.2 else 0

def select (base : L) : Matrix (L × B) (L × (L × B)) ℂ :=
  fun x y => if y=(x.1,(base,x.2)) then 1 else 0

theorem select_mul {D : Type*} (base : L) (A : Matrix (L × (L × B)) D ℂ)
    (x : L × B) (i : D) : ((select (B := B) base*A : Matrix (L × B) D ℂ)) x i=A (x.1,(base,x.2)) i := by
  simp [Matrix.mul_apply,select,ite_mul]

private theorem select_unit (base : L) : (select (B := B) base*(select (B := B) base)ᴴ : Mat (L × B))=1 := by
  ext x y
  rw [select_mul]
  simp only [Matrix.conjTranspose_apply,select,Matrix.one_apply]
  by_cases h : x=y
  · subst y
    simp
  · have ne : (x.1,base,x.2) ≠ (y.1,base,y.2) := by
      intro eq
      exact h (Prod.ext (congrArg (fun z : L × (L × B) => z.1) eq) (congrArg (fun z : L × (L × B) => z.2.2) eq))
    simp [h,ne]

private theorem select_output (base : L) (W : Mat (L × B)) (χ : B → ℂ) :
    select base*MemoryProofs.DecodedProtocol.output W (fixedColumn base χ)=W*prep L χ := by
  ext x i
  rw [select_mul]
  unfold MemoryProofs.DecodedProtocol.output
  simp only [Matrix.mul_assoc]
  rw [swap_left]
  simp only [CarrierSwap.flip,Matrix.mul_apply,Fintype.sum_prod_type,lift,Matrix.kronecker_apply,Matrix.one_apply,
    ite_mul,one_mul,zero_mul]
  -- Reduce each spectator sum against its fixed logical label.
  simp [swap_left,CarrierSwap.flip,prep,fixedColumn,Matrix.mul_apply,Fintype.sum_prod_type,swap,Prod.mk.injEq,
    ite_mul,mul_ite,Finset.sum_ite_irrel]
  have term (a : L) (b : B) :
      (∑ z, if i=a ∧ z=b then χ z else 0)=if i=a then χ b else 0 := by
    by_cases h : i=a <;> simp [h]
  simp only [term,mul_ite,mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ne
    simp [Ne.symm ne]
  · simp

private theorem select_ideal (base : L) (G : Mat L) (ξ : L × B → ℂ) :
    select base*(swap*twist G*prep L ξ)=
      prep L (fun b => ((Gᴴ ⊗ₖ (1:Mat B)) *ᵥ ξ) (base,b))*G := by
  have eq : swap*twist G*prep L ξ=(G ⊗ₖ (1:Mat (L×B)))*prep L
      ((Gᴴ ⊗ₖ (1:Mat B)) *ᵥ ξ) := by
    unfold twist
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,promote,Matrix.mul_assoc,lift_prep]
  rw [eq]
  ext ⟨a,b⟩ i
  rw [select_mul]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    prep,mul_ite,ite_mul,Prod.mk.injEq,Finset.sum_ite_irrel,mul_comm]

/-- A physical dressed-swap displacement gives a uniform dilation
comparison after extracting the fixed spectator label. The comparison
carrier is read from the same actual unitary evolution. -/
theorem column_from_swap (base : L) (W : Mat (L × B)) (G : Mat L) (χ : B → ℂ) :
    let ξ := (Gᴴ ⊗ₖ (1:Mat B)) *ᵥ (W *ᵥ fixedColumn base χ)
    ‖W*prep L χ-prep L (fun b => ξ (base,b))*G‖ ≤
      ‖(lift L W*swap-twist G*lift L W)*prep L (fixedColumn base χ)‖ := by
  intro ξ
  let S := swap (L := L) (B := B)
  let A := (lift L W*S-twist G*lift L W)*prep L (fixedColumn base χ)
  have eq : select base*S*A=W*prep L χ-prep L (fun b => ξ (base,b))*G := by
    unfold A
    rw [Matrix.sub_mul,Matrix.mul_sub]
    have act : lift L W*prep L (fixedColumn base χ)=prep L (W *ᵥ fixedColumn base χ) := lift_prep W _
    simp only [Matrix.mul_assoc,act]
    rw [← Matrix.mul_assoc S (twist G),← Matrix.mul_assoc S (lift L W),
      ← Matrix.mul_assoc (S*lift L W) S]
    change select base*MemoryProofs.DecodedProtocol.output W (fixedColumn base χ)-
        select base*(S*twist G*prep L (W *ᵥ fixedColumn base χ))=_
    rw [select_output,select_ideal]
  have s := opnorm_of_gram S (swap_self (L := L) (B := B))
  have p : ‖select (B := B) base‖≤1 := by
    have le := opnorm_of_gram (select (B := B) base)ᴴ (by
      rw [Matrix.conjTranspose_conjTranspose,select_unit])
    rwa [Matrix.l2_opNorm_conjTranspose] at le
  rw [← eq]
  exact (Matrix.l2_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _)
    ((Matrix.l2_opNorm_mul ..).trans ((mul_le_mul p s (norm_nonneg _) zero_le_one).trans_eq (one_mul _))))

end
end MemoryProofs.PacketSwapExtraction

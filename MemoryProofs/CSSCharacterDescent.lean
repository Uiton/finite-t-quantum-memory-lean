import MemoryProofs.CSSCharacterRows
import MemoryProofs.CSSPhysicalTransfer

namespace MemoryProofs.CSSCharacterDescent
open Matrix Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

local notation "𝔹" => ZMod 2

variable {P C : Type*} [Fintype P] [Fintype C]
  (Idx : C → Type*) [∀ c, Fintype (Idx c)]

def value (M : Matrix (Σ c, Idx c) P 𝔹) (v : P → 𝔹) (a : C) : Idx a → 𝔹 :=
  fun j => (M *ᵥ v) ⟨a,j⟩

def energy (b : ℕ) (M : Matrix (Σ c, Idx c) P 𝔹) (v : P → 𝔹) : ℕ :=
  2*(univ.filter (fun r => (CSSCharacterRows.rows Idx b M *ᵥ v) r=1)).card

def faceMask (v : (Σ c, Idx c) → 𝔹) (a : C) : (Σ c, Idx c) → 𝔹 :=
  fun j => if j.1=a then v j else 0

/-- This statement uses the repeated physical row list. It requires
both occupation and an exact single-tag syndrome change. -/
theorem clears (b : ℕ) (width : ∀ c, Fintype.card (Idx c)≤b)
    (M : Matrix (Σ c, Idx c) P 𝔹) (v move : P → 𝔹) (a : C)
    (occupied : value Idx M v a≠0)
    (effect : M *ᵥ move=faceMask Idx (M *ᵥ v) a) :
    energy Idx b M v=energy Idx b M (v+move)+2^b := by
  have h (c : C) (j : Idx c) :
      value Idx M (v+move) c j=value Idx M v c j+faceMask Idx (M *ᵥ v) a ⟨c,j⟩ := by
    unfold value
    rw [Matrix.mulVec_add,effect]
    rfl
  have clear : value Idx M (v+move) a=0 := by
    funext j
    rw [h]
    simp only [faceMask,if_pos rfl]
    change value Idx M v a j+value Idx M v a j=0
    rw [← two_mul]
    rw [show (2:𝔹)=0 from CharP.cast_eq_zero _ 2,zero_mul]
  have rest (c : C) (ne : c≠a) : value Idx M (v+move) c=value Idx M v c := by
    funext j
    rw [h]
    simp [faceMask,ne]
  unfold energy
  rw [CSSCharacterRows.count_actual_rows,CSSCharacterRows.count_actual_rows]
  exact CSSFaceCharacters.clearing_face Idx b width _ _ a occupied clear rest

/-- A prescribed single-tag syndrome can be corrected by a matrix
with bounded column support when all of that tag is in its residual image. -/
theorem bounded_clears {U J : Type*} [Fintype U] [Fintype J]
    (pack : (Σ c, Idx c) ≃ U) (inj : J ↪ U) (b cap : ℕ)
    (width : ∀ c, Fintype.card (Idx c)≤b)
    (M : Matrix U P 𝔹) (L : Matrix P J 𝔹)
    (column : CSSMatrixSupport.RowBound Lᵀ cap)
    (at_residue : ∀ w j, (M *ᵥ (L *ᵥ w)) (inj j)=w j)
    (off_residue : ∀ w u, (∀ j, inj j≠u) → (M *ᵥ (L *ᵥ w)) u=0)
    (v : P → 𝔹) (a : C) (is_residue : ∀ j, ∃ k, inj k=pack ⟨a,j⟩)
    (occupied : value Idx (M.submatrix pack id) v a≠0) :
    ∃ move : P → 𝔹, Barrier.weight move≤b*cap ∧
      energy Idx b (M.submatrix pack id) v=energy Idx b (M.submatrix pack id) (v+move)+2^b := by
  let mask := faceMask Idx ((M.submatrix pack id) *ᵥ v) a
  let w : J → 𝔹 := fun j => mask (pack.symm (inj j))
  have small : Barrier.weight w≤Fintype.card (Idx a) := by
    let s := (univ : Finset J).filter (fun j => w j≠0)
    have on_tag (j : {j // j ∈ s}) : (pack.symm (inj j.val)).1=a := by
      have nz : w j.val≠0 := (mem_filter.mp j.property).2
      by_contra ne
      exact nz (by simp [w,mask,faceMask,ne])
    let pick (j : {j // j ∈ s}) : Idx a :=
      (on_tag j) ▸ (pack.symm (inj j.val)).2
    rw [Barrier.weight,← Fintype.card_coe s]
    apply Fintype.card_le_of_injective pick
    intro j k eq
    apply Subtype.ext
    apply inj.injective
    apply pack.symm.injective
    have transport (q : Σ c, Idx c) (h : q.1=a) : q=⟨a,h ▸ q.2⟩ := by
      rcases q with ⟨t,i⟩
      change t=a at h
      subst t
      rfl
    have lift (j : {j // j ∈ s}) : pack.symm (inj j.val)=⟨a,pick j⟩ :=
      transport _ (on_tag j)
    rw [lift j,lift k,eq]
  refine ⟨L *ᵥ w,(CSSPhysicalTransfer.weight_support L column w).trans
    (Nat.mul_le_mul_right cap (small.trans (width a))),?_⟩
  apply clears Idx b width _ _ _ a occupied
  change (M.submatrix pack id) *ᵥ (L *ᵥ w)=mask
  funext q
  change (M *ᵥ (L *ᵥ w)) (pack q)=mask q
  by_cases h : ∃ k, inj k=pack q
  · obtain ⟨k,hk⟩ := h
    rw [← hk,at_residue]
    change mask (pack.symm (inj k))=mask q
    rw [hk,pack.symm_apply_apply]
  · rw [off_residue _ _ (fun k hk => h ⟨k,hk⟩)]
    have ne : q.1≠a := by
      rintro rfl
      exact h (is_residue q.2)
    simp [mask,faceMask,ne]

end
end MemoryProofs.CSSCharacterDescent

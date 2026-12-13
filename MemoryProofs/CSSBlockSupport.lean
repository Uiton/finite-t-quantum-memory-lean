import MemoryProofs.CSSMatrixSupport
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace MemoryProofs.CSSBlockSupport
open Matrix Finset CSSMatrixSupport
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {F R S I J : Type*} [CommSemiring F]
  [Fintype R] [Fintype S] [Fintype I] [Fintype J]
  {A : Matrix R I F} {B : Matrix R J F} {C : Matrix S I F} {D : Matrix S J F}
  {a b c d : ℕ}

omit [Fintype R] [Fintype S] in
private theorem rowBlocks (hA : RowBound A a) (hB : RowBound B b)
    (hC : RowBound C c) (hD : RowBound D d) : RowBound (fromBlocks A B C D) (a+b+c+d) := by
  let e : I ↪ I ⊕ J := ⟨Sum.inl,Sum.inl_injective⟩
  let f : J ↪ I ⊕ J := ⟨Sum.inr,Sum.inr_injective⟩
  intro x
  cases x with
  | inl r =>
    have sub : rowSet (fromBlocks A B C D) (.inl r) ⊆
        (rowSet A r).map e ∪ (rowSet B r).map f := by
      rintro (i|j) hj
      · exact mem_union_left _ (mem_map.mpr ⟨i,(mem_rowSet A r i).mpr ((mem_rowSet (fromBlocks A B C D) (.inl r) (.inl i)).mp hj),rfl⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨j,(mem_rowSet B r j).mpr ((mem_rowSet (fromBlocks A B C D) (.inl r) (.inr j)).mp hj),rfl⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_map,card_map]
    have x := hA r
    have y := hB r
    omega
  | inr r =>
    have sub : rowSet (fromBlocks A B C D) (.inr r) ⊆
        (rowSet C r).map e ∪ (rowSet D r).map f := by
      rintro (i|j) hj
      · exact mem_union_left _ (mem_map.mpr ⟨i,(mem_rowSet C r i).mpr ((mem_rowSet (fromBlocks A B C D) (.inr r) (.inl i)).mp hj),rfl⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨j,(mem_rowSet D r j).mpr ((mem_rowSet (fromBlocks A B C D) (.inr r) (.inr j)).mp hj),rfl⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_map,card_map]
    have x := hC r
    have y := hD r
    omega

theorem blocks (hA : Bound A a) (hB : Bound B b) (hC : Bound C c) (hD : Bound D d) :
    Bound (fromBlocks A B C D) (a+b+c+d) := by
  refine ⟨rowBlocks hA.row hB.row hC.row hD.row,?_⟩
  rw [fromBlocks_transpose]
  exact (rowBlocks hA.col hC.col hB.col hD.col).mono (by omega)

theorem cols (hA : Bound A a) (hB : Bound B b) : Bound (fromCols A B) (a+b) := by
  have h := blocks hA hB (Bound.zero (X:=Empty) (Y:=I)) (Bound.zero (X:=Empty) (Y:=J))
  have h' := h.submatrix ⟨Sum.inl,Sum.inl_injective⟩ (Equiv.refl (I ⊕ J)).toEmbedding
  simpa only [add_zero] using h'

theorem rows (hA : Bound A a) (hC : Bound C c) : Bound (fromRows A C) (a+c) := by
  have h := blocks hA (Bound.zero (X:=R) (Y:=Empty)) hC (Bound.zero (X:=S) (Y:=Empty))
  have h' := h.submatrix (Equiv.refl (R ⊕ S)).toEmbedding ⟨Sum.inl,Sum.inl_injective⟩
  have eq : (fromBlocks A (0 : Matrix R Empty F) C (0 : Matrix S Empty F)).submatrix
      (Equiv.refl (R ⊕ S)).toEmbedding (⟨Sum.inl,Sum.inl_injective⟩ : I ↪ I ⊕ Empty) = fromRows A C := by
    ext i j
    cases i <;> rfl
  rw [eq] at h'
  simpa only [add_zero] using h'

omit [Fintype R] [Fintype S] in
theorem rows_action (A : Matrix R I F) (C : Matrix S I F) (v : I → F) :
    fromRows A C *ᵥ v=Sum.elim (A*ᵥv) (C*ᵥv) := by
  funext j
  cases j <;> rfl

omit [Fintype R] [Fintype S] in
theorem cols_action (A : Matrix R I F) (B : Matrix R J F) (v : I ⊕ J → F) :
    fromCols A B *ᵥ v=A *ᵥ (v ∘ Sum.inl)+B *ᵥ (v ∘ Sum.inr) := by
  have ev : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)=v := by
    funext s
    cases s <;> rfl
  simpa only [ev] using fromCols_mulVec_sumElim A B (v ∘ Sum.inl) (v ∘ Sum.inr)

def vectorWeight {X : Type*} [Fintype X] (v : X → F) : ℕ :=
  (univ.filter fun x => v x≠0).card

/-- A matrix with bounded columns sends a vector supported on at
most k coordinates to at most k times as many coordinates. -/
theorem vector_support {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y F)
    {m k : ℕ} (h : RowBound Mᵀ m) (v : Y → F) (hv : vectorWeight v≤k) :
    vectorWeight (M *ᵥ v)≤k*m := by
  unfold vectorWeight at hv ⊢
  let s := univ.filter (fun y => v y≠0)
  have e : (univ.filter fun x => (M *ᵥ v) x≠0) ⊆ s.biUnion (rowSet Mᵀ) := by
    intro x hx
    by_contra bad
    apply (mem_filter.mp hx).2
    unfold mulVec dotProduct
    apply Finset.sum_eq_zero
    intro y hy
    change M x y * v y=0
    by_cases ey : v y=0
    · rw [ey,mul_zero]
    · have zero : M x y=0 := by
        by_contra nv
        exact bad (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hy,ey⟩,(mem_rowSet _ _ _).mpr nv⟩)
      rw [zero,zero_mul]
  calc
    _ ≤ (s.biUnion (rowSet Mᵀ)).card := card_le_card e
    _ ≤ ∑ y ∈ s,(rowSet Mᵀ y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ s,m := sum_le_sum (fun y _ => h y)
    _ ≤ k*m := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hv

section Coordinates
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The permutation implementing a change of labels, in the direction
of evaluation along the given equivalence. -/
def perm (e : X ≃ Y) : Matrix X Y F := (1 : Matrix Y Y F).submatrix e id

omit [DecidableEq X] in
theorem perm_support (e : X ≃ Y) : Bound (perm (F:=F) e) 1 :=
  Bound.one.submatrix e.toEmbedding (Equiv.refl Y).toEmbedding

omit [Fintype X] [DecidableEq X] in
theorem perm_action (e : X ≃ Y) (v : Y → F) :
    perm e *ᵥ v=v ∘ e := by
  unfold perm
  have H := submatrix_mulVec_equiv (1 : Matrix Y Y F) v e (Equiv.refl Y)
  simpa only [Equiv.refl_apply,Equiv.refl_symm,Function.comp_id,one_mulVec] using H

omit [Fintype X] [DecidableEq X] in
theorem perm_toMatrix (e : X ≃ Y) :
    LinearMap.toMatrix' (LinearEquiv.funCongrLeft F F e).toLinearMap=perm e := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_toMatrix']
  exact LinearMap.ext (fun v => (perm_action e v).symm)

end Coordinates
end
end MemoryProofs.CSSBlockSupport

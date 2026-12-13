import MemoryProofs.CSSMatrixDegree

namespace MemoryProofs.CSSMatrixSupport
open Matrix
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
variable {F X Y Z U V : Type*} [CommSemiring F]

def rowSet [Fintype Y] (M : Matrix X Y F) (x : X) : Finset Y :=
  Finset.univ.filter (fun y => M x y≠0)

def RowBound [Fintype Y] (M : Matrix X Y F) (m : ℕ) : Prop :=
  ∀ x, (rowSet M x).card≤m

structure Bound [Fintype X] [Fintype Y] (M : Matrix X Y F) (m : ℕ) : Prop where
  row : RowBound M m
  col : RowBound Mᵀ m

theorem mem_rowSet [Fintype Y] (M : Matrix X Y F) (x : X) (y : Y) :
    y ∈ rowSet M x ↔ M x y≠0 := by simp [rowSet]

namespace RowBound
variable [Fintype Y]

theorem all (M : Matrix X Y F) : RowBound M (Fintype.card Y) :=
  fun _ => Finset.card_filter_le _ _

theorem mono {M : Matrix X Y F} {m n : ℕ} (h : RowBound M m) (e : m≤n) :
    RowBound M n := fun x => (h x).trans e

theorem zero : RowBound (0 : Matrix X Y F) 0 := by
  intro x
  simp [rowSet]

theorem one [Fintype X] [DecidableEq X] : RowBound (1 : Matrix X X F) 1 := by
  intro x
  apply (Finset.card_le_card (t:={x}) ?_).trans (by simp)
  intro y hy
  rw [Finset.mem_singleton]
  by_contra ne
  exact (mem_rowSet _ _ _).mp hy (Matrix.one_apply_ne (Ne.symm ne))

theorem add {M N : Matrix X Y F} {m n : ℕ} (hM : RowBound M m) (hN : RowBound N n) :
    RowBound (M+N) (m+n) := by
  intro x
  have sub : rowSet (M+N) x ⊆ rowSet M x ∪ rowSet N x := by
    intro y hy
    simp only [mem_rowSet,Finset.mem_union] at hy ⊢
    by_contra z
    push_neg at z
    exact hy (by rw [Matrix.add_apply,z.1,z.2,add_zero])
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (hM x) (hN x)))

theorem mul [Fintype Z] {M : Matrix X Y F} {N : Matrix Y Z F}
    {m n : ℕ} (hM : RowBound M m) (hN : RowBound N n) : RowBound (M*N) (m*n) := by
  intro x
  have sub : rowSet (M*N) x ⊆ (rowSet M x).biUnion (rowSet N) := by
    intro z hz
    obtain ⟨y,h,k⟩ := CSSMatrixDegree.HasDegree.nonzero_factor M N x z ((mem_rowSet _ _ _).mp hz)
    exact Finset.mem_biUnion.mpr ⟨y,(mem_rowSet _ _ _).mpr h,(mem_rowSet _ _ _).mpr k⟩
  calc
    _ ≤ ((rowSet M x).biUnion (rowSet N)).card := Finset.card_le_card sub
    _ ≤ ∑ y ∈ rowSet M x,(rowSet N y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ rowSet M x,n := Finset.sum_le_sum (fun y _ => hN y)
    _ ≤ m*n := by simp only [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right n (hM x)

theorem reindex [Fintype V] {M : Matrix X Y F} {m : ℕ} (h : RowBound M m)
    (e : U → X) (f : V ↪ Y) : RowBound (M.submatrix e f) m := by
  intro x
  have sub : (rowSet (M.submatrix e f) x).map f ⊆ rowSet M (e x) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    exact (mem_rowSet M (e x) (f z)).mpr ((mem_rowSet (M.submatrix e f) x z).mp hz)
  have b := Finset.card_le_card sub
  rw [Finset.card_map] at b
  exact b.trans (h (e x))

end RowBound

namespace Bound
variable [Fintype X] [Fintype Y]

theorem mono {M : Matrix X Y F} {m n : ℕ} (h : Bound M m) (e : m≤n) : Bound M n :=
  ⟨h.row.mono e,h.col.mono e⟩

theorem of_card (M : Matrix X Y F) {m : ℕ} (x : Fintype.card X≤m) (y : Fintype.card Y≤m) :
    Bound M m := ⟨(RowBound.all M).mono y,(RowBound.all Mᵀ).mono x⟩

theorem zero : Bound (0 : Matrix X Y F) 0 := ⟨RowBound.zero,RowBound.zero⟩

theorem one [DecidableEq X] : Bound (1 : Matrix X X F) 1 :=
  ⟨RowBound.one, by rw [Matrix.transpose_one]; exact RowBound.one⟩

theorem add {M N : Matrix X Y F} {m n : ℕ} (hM : Bound M m) (hN : Bound N n) :
    Bound (M+N) (m+n) := ⟨hM.row.add hN.row,by rw [transpose_add]; exact hM.col.add hN.col⟩

theorem mul [Fintype Z] {M : Matrix X Y F} {N : Matrix Y Z F} {m n : ℕ}
    (hM : Bound M m) (hN : Bound N n) : Bound (M*N) (m*n) := by
  refine ⟨hM.row.mul hN.row,?_⟩
  rw [transpose_mul,Nat.mul_comm]
  exact hN.col.mul hM.col

theorem pow [DecidableEq X] {M : Matrix X X F} {m : ℕ} (h : Bound M m) (j : ℕ) :
    Bound (M^j) (m^j) := by
  induction j with
  | zero => simpa only [pow_zero] using one (F:=F) (X:=X)
  | succ j ih => simpa only [pow_succ] using ih.mul h

theorem sum {ι : Type*} (s : Finset ι) {M : ι → Matrix X Y F} {m : ι → ℕ}
    (h : ∀ i ∈ s, Bound (M i) (m i)) : Bound (∑ i ∈ s,M i) (∑ i ∈ s,m i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (F:=F) (X:=X) (Y:=Y)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem submatrix [Fintype U] [Fintype V] {M : Matrix X Y F} {m : ℕ} (h : Bound M m)
    (e : U ↪ X) (f : V ↪ Y) : Bound (M.submatrix e f) m :=
  ⟨h.row.reindex e f,h.col.reindex f e⟩

end Bound

section Dependent
variable {T : Type*} [DecidableEq T] [Fintype T] {P Q : T → Type*}
  [pF : ∀ t, Fintype (P t)] [∀ t, Fintype (Q t)]

omit pF in
theorem rowBlock {M : ∀ t, Matrix (P t) (Q t) F} {m : ℕ} (h : ∀ t, RowBound (M t) m) :
    RowBound (blockDiagonal' M) m := by
  rintro ⟨a,x⟩
  let e : Q a ↪ Sigma Q := ⟨Sigma.mk a, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have sub : rowSet (blockDiagonal' M) ⟨a,x⟩ ⊆ (rowSet (M a) x).map e := by
    rintro ⟨b,y⟩ ne
    have nz := (mem_rowSet _ _ _).mp ne
    by_cases eq : a=b
    · subst b
      rw [blockDiagonal'_apply_eq] at nz
      exact Finset.mem_map.mpr ⟨y,(mem_rowSet _ _ _).mpr nz,rfl⟩
    · exact (nz (blockDiagonal'_apply_ne _ _ _ eq)).elim
  have b := Finset.card_le_card sub
  rw [Finset.card_map] at b
  exact b.trans (h a x)

theorem block {M : ∀ t, Matrix (P t) (Q t) F} {m : ℕ} (h : ∀ t, Bound (M t) m) :
    Bound (blockDiagonal' M) m := by
  refine ⟨rowBlock (fun a => (h a).row),?_⟩
  rw [Matrix.blockDiagonal'_transpose]
  exact rowBlock (fun a => (h a).col)

end Dependent
end
end MemoryProofs.CSSMatrixSupport

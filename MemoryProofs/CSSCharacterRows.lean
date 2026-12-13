import MemoryProofs.CSSFaceCharacters
import MemoryProofs.CSSMatrixSupport
import MemoryProofs.CSSReadoutRows

namespace MemoryProofs.CSSCharacterRows
open Matrix Finset CSSMatrixSupport
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

local notation "𝔹" => ZMod 2

variable {T P : Type*} [Fintype T] (I : T → Type*) [∀ t, Fintype (I t)]

abbrev Family (b : ℕ) :=
  Σ t : T, {m : I t → 𝔹 // m≠0} × Fin (2^(b-Fintype.card (I t)))

/-- A row is indexed by a tag, a nonzero functional and an independent
copy index. Coincident or zero physical rows retain their labels. -/
def rows (b : ℕ) (M : Matrix (Sigma I) P 𝔹) : Matrix (Family I b) P 𝔹 :=
  fun r p => ∑ j, r.2.1.val j * M ⟨r.1,j⟩ p

omit [Fintype T] in
theorem tag_count (b : ℕ) (t : T) (width : Fintype.card (I t)≤b) :
    Fintype.card ({m : I t → 𝔹 // m≠0} × Fin (2^(b-Fintype.card (I t)))) ≤ 2^b := by
  rw [Fintype.card_prod,Fintype.card_fin]
  have raw := Fintype.card_le_of_injective (Subtype.val : {m : I t → 𝔹 // m≠0} → I t → 𝔹)
    Subtype.val_injective
  rw [Fintype.card_fun,ZMod.card] at raw
  refine (Nat.mul_le_mul_right _ raw).trans_eq ?_
  rw [← pow_add,Nat.add_sub_of_le width]

variable [Fintype P]

omit [Fintype T] in
theorem evaluation (b : ℕ) (M : Matrix (Sigma I) P 𝔹) (x : P → 𝔹) (r : Family I b) :
    (rows I b M *ᵥ x) r=∑ j, r.2.1.val j * (M *ᵥ x) ⟨r.1,j⟩ := by
  simp only [mulVec,dotProduct,rows,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private def coordinateMask (t : T) (j : I t) : {m : I t → 𝔹 // m≠0} :=
  ⟨Pi.single j 1, fun h => (one_ne_zero : (1:𝔹)≠0) (by simpa using congrFun h j)⟩

omit [Fintype T] in
theorem same_kernel (b : ℕ) (M : Matrix (Sigma I) P 𝔹) (x : P → 𝔹) :
    rows I b M *ᵥ x=0 ↔ M *ᵥ x=0 := by
  constructor
  · intro h
    funext s
    rcases s with ⟨t,j⟩
    let r : Family I b := ⟨t,coordinateMask I t j,⟨0,pow_pos (by decide : (0:ℕ)<2) _⟩⟩
    have e := congrFun h r
    rw [evaluation] at e
    simpa [r,coordinateMask,Pi.single_apply,ite_mul] using e
  · intro h
    funext r
    rw [evaluation,h]
    simp

theorem rank_eq (b : ℕ) (M : Matrix (Sigma I) P 𝔹) :
    (rows I b M).rank=M.rank :=
  CSSReadoutRows.rank_preserved _ _ (same_kernel I b M)

omit [Fintype T] in
/-- Each character touches at most the union of the supports of the
coordinate rows of its own tag. -/
theorem row_bound {b m : ℕ} (M : Matrix (Sigma I) P 𝔹)
    (h : RowBound M m) (width : ∀ t, Fintype.card (I t) ≤ b) :
    RowBound (rows I b M) (b*m) := by
  intro r
  let s := (univ : Finset (I r.1)).biUnion (fun j => rowSet M ⟨r.1,j⟩)
  have sub : rowSet (rows I b M) r ⊆ s := by
    intro p hp
    by_contra ne
    apply (mem_rowSet _ _ _).mp hp
    apply sum_eq_zero
    intro j hj
    have h0 : M ⟨r.1,j⟩ p=0 := by
      by_contra hn
      exact ne (mem_biUnion.mpr ⟨j,hj,(mem_rowSet _ _ _).mpr hn⟩)
    rw [h0,mul_zero]
  calc
    _ ≤ s.card := card_le_card sub
    _ ≤ ∑ j : I r.1, (rowSet M ⟨r.1,j⟩).card := card_biUnion_le
    _ ≤ ∑ _ : I r.1,m := sum_le_sum (fun j _ => h ⟨r.1,j⟩)
    _ ≤ b*m := by rw [sum_const,nsmul_eq_mul,card_univ]; exact Nat.mul_le_mul_right m (width r.1)

omit [Fintype P] in
/-- Charge every repeated character to a tag with at least one
nonzero coordinate in the chosen physical column. -/
theorem col_bound {b m : ℕ} (M : Matrix (Sigma I) P 𝔹) (h : RowBound Mᵀ m)
    (width : ∀ t, Fintype.card (I t)≤b) :
    RowBound (rows I b M)ᵀ (m*2^b) := by
  intro p
  let tags := (rowSet Mᵀ p).image Sigma.fst
  let s := tags.sigma (fun t => (univ : Finset ({m : I t → 𝔹 // m≠0} × Fin (2^(b-Fintype.card (I t))))))
  have sub : rowSet (rows I b M)ᵀ p ⊆ s := by
    intro r hr
    have exists_support : ∃ j : I r.1, M ⟨r.1,j⟩ p≠0 := by
      by_contra! bad
      apply (mem_rowSet _ _ _).mp hr
      simp [rows,bad]
    obtain ⟨j,hj⟩ := exists_support
    exact mem_sigma.mpr ⟨mem_image.mpr ⟨⟨r.1,j⟩,(mem_rowSet _ _ _).mpr hj,rfl⟩,mem_univ _⟩
  calc
    _ ≤ s.card := card_le_card sub
    _ = ∑ t ∈ tags, Fintype.card ({m : I t → 𝔹 // m≠0} × Fin (2^(b-Fintype.card (I t)))) := by
      simp only [s,card_sigma,card_univ]
    _ ≤ ∑ _t ∈ tags, 2^b := sum_le_sum (fun t _ => tag_count I b t (width t))
    _ ≤ m*2^b := by
      rw [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_image_le.trans (h p))

theorem weight_and_degree {b m : ℕ} (M : Matrix (Sigma I) P 𝔹) (h : Bound M m)
    (width : ∀ t, Fintype.card (I t)≤b) :
    RowBound (rows I b M) (b*m) ∧ RowBound (rows I b M)ᵀ (m*2^b) :=
  ⟨row_bound I M h.row width,col_bound I M h.col width⟩

theorem count_actual_rows (b : ℕ) (M : Matrix (Sigma I) P 𝔹) (x : P → 𝔹) :
    2*(univ.filter (fun r => (rows I b M *ᵥ x) r=1)).card =
      CSSFaceCharacters.characterEnergy I b (fun t j => (M *ᵥ x) ⟨t,j⟩) := by
  unfold CSSFaceCharacters.characterEnergy
  simp only [evaluation,card_filter,Fintype.sum_sigma,Fintype.sum_prod_type,Finset.sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  let q := fun m : I t → 𝔹 => CSSFaceCharacters.checkBit m (fun j => (M *ᵥ x) ⟨t,j⟩)=1
  let c := 2^(b-Fintype.card (I t))
  change (∑ m : {m : I t → 𝔹 // m≠0}, ∑ _i : Fin c, 2 * (if q m.val then 1 else 0)) =
    ∑ m : I t → 𝔹, 2*c * (if m≠0 ∧ q m then 1 else 0)
  calc
    _ = ∑ m : {m : I t → 𝔹 // m≠0}, 2*c * (if q m.val then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      by_cases hq : q m.val <;> simp [hq,mul_comm]
    _ = ∑ m : I t → 𝔹, 2*c * (if m≠0 ∧ q m then 1 else 0) := by
      let p := fun m : I t → 𝔹 => m≠0
      have e := Finset.sum_subtype (p:=p) (F:=inferInstanceAs (Fintype {m : I t → 𝔹 // m≠0}))
        (univ.filter p) (fun m => by simp) (fun m => 2*c * (if q m then 1 else 0))
      rw [← e,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hp : p m <;> simp [p] at hp <;> simp [p,hp]

theorem exact_energy (b : ℕ) (width : ∀ t, Fintype.card (I t)≤b)
    (M : Matrix (Sigma I) P 𝔹) (x : P → 𝔹) :
    CSSFaceCharacters.characterEnergy I b (fun t j => (M *ᵥ x) ⟨t,j⟩) =
      2^b * (univ.filter (fun t => (fun j => (M *ᵥ x) ⟨t,j⟩)≠0)).card :=
  CSSFaceCharacters.energy_eq_faces I b width _

end
end MemoryProofs.CSSCharacterRows

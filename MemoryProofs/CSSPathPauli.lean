import MemoryProofs.CSSComponentCompression
import MemoryProofs.CSSConePauli

namespace MemoryProofs.CSSPathPauli
open Matrix Finset Barrier SafeSwap CSSPauliChecks CSSSyndromeBasis CSSConePauli
open CSSSyndromePath CSSComponentCompression
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)

local notation "H" => rowMap rx
local notation "K" => rowMap rz

private theorem weight_single (i : I) (b : ℕ) (le : b≤1) :
    weight (Pi.single i (b : ZMod 2))≤b := by
  rcases show b=0 ∨ b=1 by omega with rfl|rfl
  · simp [weight]
  · unfold weight
    rw [Nat.cast_one]
    let v : Bits I := Pi.single i 1
    change (univ.filter (fun j => v j≠0)).card≤1
    have sub : (univ.filter (fun j => v j≠0))⊆{i} := by
      intro j hj
      have nz : v j≠0 := (mem_filter.mp hj).2
      by_contra no
      have ne : j≠i := fun e => no (mem_singleton.mpr e)
      exact nz (by simp [v,Pi.single_apply,ne])
    simpa only [card_singleton] using card_le_card sub

omit [Fintype X] [Fintype Z] in
/-- The accumulated shift of an actual Pauli word has physical
binary increment witnesses. Cancellations can reduce their weight. -/
theorem word_deltas (w : Word I) :
    ∃ z x : Bits I, weight z≤wz w ∧ weight x≤wx w ∧
      (wordShift rx rz w).1.val=H z ∧ (wordShift rx rz w).2.val=K x := by
  induction w with
  | nil => exact ⟨0,0,by simp [weight,wz],by simp [weight,wx],by simp [wordShift],by simp [wordShift]⟩
  | cons a w ih =>
    obtain ⟨z,x,hz,hx,ez,ex⟩ := ih
    let c : Bits I := Pi.single a.1 (zbit a.2 : ZMod 2)
    let d : Bits I := Pi.single a.1 (xbit a.2 : ZMod 2)
    have b₁ : zbit a.2≤1 := by cases a.2 <;> decide
    have b₂ : xbit a.2≤1 := by cases a.2 <;> decide
    refine ⟨c+z,d+x,?_,?_,?_,?_⟩
    · exact (CSSLocalSyndrome.weight_add c z).trans (Nat.add_le_add (weight_single a.1 _ b₁) hz)
    · exact (CSSLocalSyndrome.weight_add d x).trans (Nat.add_le_add (weight_single a.1 _ b₂) hx)
    · change H c+(wordShift rx rz w).1.val=H (c+z)
      rw [ez,map_add]
    · change K d+(wordShift rx rz w).2.val=K (d+x)
      rw [ex,map_add]

/-- Every nonzero entry in the chip check eigenbasis yields an edge
of support at most the two word weights. -/
theorem word_steps (C : LabeledBasis rx rz) (w : Word I) :
    LocalEntries H K C.label (wz w) (wx w) (readFrame rx rz C (nativeWord w)) := by
  intro i j nz
  have label : C.label i=C.label j+wordShift rx rz w :=
    by by_contra h; exact nz (word_entry rx rz C w i j h)
  obtain ⟨z,x,hz,hx,ez,ex⟩ := word_deltas rx rz w
  have pz : (C.label i).1.val=(C.label j).1.val+(wordShift rx rz w).1.val :=
    congrArg (fun s => s.1.val) label
  have px : (C.label i).2.val=(C.label j).2.val+(wordShift rx rz w).2.val :=
    congrArg (fun s => s.2.val) label
  rw [ez] at pz
  rw [ex] at px
  exact ⟨z,x,hz,hx,pz,px⟩

/-- An arbitrary operator supported on the patch inherits the edge
bound by expanding it in physical Pauli tensors. -/
theorem patch_steps (C : LabeledBasis rx rz) (s : Finset I) (D : Matrix (I → Bool) (I → Bool) ℂ)
    (localD : D ∈ PacketSupport.algebra Bool s) :
    LocalEntries H K C.label s.card s.card (readFrame rx rz C D) := by
  obtain ⟨coef,expand⟩ := patch_expansion s D localD
  rw [expand,map_sum]
  apply LocalEntries.sum H K
  intro b _
  rw [map_smul,← patch_word_eq]
  apply LocalEntries.smul H K
  intro i j nz
  have hw := patch_word_weight s b
  exact step_mono H K (word_steps rx rz C (patchLetters s b) i j nz) hw.2 hw.1

/-- The support for a product of physical pre- and post-factors is
the union of the two patches, including any overlap only once. -/
theorem patch_product_steps (C : LabeledBasis rx rz) (s t : Finset I)
    (D F : Matrix (I → Bool) (I → Bool) ℂ)
    (localD : D ∈ PacketSupport.algebra Bool s) (localF : F ∈ PacketSupport.algebra Bool t) :
    LocalEntries H K C.label (s∪t).card (s∪t).card (readFrame rx rz C D*readFrame rx rz C F) := by
  rw [← map_mul]
  exact patch_steps rx rz C (s∪t) (D*F) ((PacketSupport.algebra Bool (s∪t)).mul_mem
    (PacketSupport.mono (subset_union_left : s⊆s∪t) localD)
    (PacketSupport.mono (subset_union_right : t⊆s∪t) localF))

end
end MemoryProofs.CSSPathPauli

import MemoryProofs.CSSLocalSyndrome

namespace MemoryProofs.CSSCoreMoveEnergy
open Matrix Finset CSSLocalSyndrome
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

local notation "𝔹" => ZMod 2

variable {T S P Q C R U : Type*} [Fintype T] [Fintype S]
  (Idx : T ⊕ S → Type*) [∀ t, Fintype (Idx t)]

def leftValues (v : (Σ t, Idx t) → 𝔹) : (Σ t : T, Idx (.inl t)) → 𝔹 :=
  fun j => v ⟨.inl j.1,j.2⟩

def rightValues (v : (Σ t, Idx t) → 𝔹) : (Σ t : S, Idx (.inr t)) → 𝔹 :=
  fun j => v ⟨.inr j.1,j.2⟩

theorem count_split (v : (Σ t, Idx t) → 𝔹) :
    occupied Idx v =
      occupied (fun t : T => Idx (.inl t)) (leftValues Idx v) +
      occupied (fun t : S => Idx (.inr t)) (rightValues Idx v) := by
  unfold occupied
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_sum_type,leftValues,rightValues]

variable [Fintype P] [Fintype Q]
def coreCount (left : (Σ t : T, Idx (.inl t)) → C) (v : C → 𝔹) : ℕ :=
  occupied (fun t : T => Idx (.inl t)) (v ∘ left)

/-- A prescribed core move pays the physical support cost of the lift.
Every occupied core tag removed, net of created core tags, lowers the
full energy by one compensated face unit. -/
theorem transport (pack : (Σ t, Idx t) ≃ U) (split : C ⊕ R ≃ U)
    (left : (Σ t : T, Idx (.inl t)) → C) (right : (Σ t : S, Idx (.inr t)) → R)
    (tagLeft : ∀ j, pack ⟨.inl j.1,j.2⟩=split (.inl (left j)))
    (tagRight : ∀ j, pack ⟨.inr j.1,j.2⟩=split (.inr (right j)))
    (M : Matrix U P 𝔹) (A : Matrix C Q 𝔹) (E : Matrix Q P 𝔹) (L : Matrix P Q 𝔹)
    (b cap : ℕ) (size : ∀ t, Fintype.card (Idx t)≤b) (lSup : CSSMatrixSupport.RowBound Lᵀ cap)
    (projection : ∀ x, (M *ᵥ x) ∘ split ∘ Sum.inl=A *ᵥ (E *ᵥ x))
    (lift : ∀ q, (M *ᵥ (L *ᵥ q)) ∘ split=Sum.elim (A *ᵥ q) (0 : R → 𝔹))
    (x : P → 𝔹) (q : Q → 𝔹) (drop : ℕ)
    (gain : coreCount Idx left (A *ᵥ (E *ᵥ x))=
      coreCount Idx left (A *ᵥ (E *ᵥ x+q))+drop) :
    ∃ y : P → 𝔹, Barrier.weight y≤Barrier.weight q*cap ∧
      2*Barrier.weight (CSSCharacterRows.rows Idx b (M.submatrix pack id) *ᵥ x)=
      2*Barrier.weight (CSSCharacterRows.rows Idx b (M.submatrix pack id) *ᵥ (x+y))+2^b*drop := by
  let y := L *ᵥ q
  let C₀ := (M.submatrix pack id) *ᵥ x
  let C₁ := (M.submatrix pack id) *ᵥ (x+y)
  have atLeft (j : Σ t : T, Idx (.inl t)) : leftValues Idx C₀ j=(A *ᵥ (E *ᵥ x)) (left j) := by
    change (M *ᵥ x) (pack ⟨.inl j.1,j.2⟩)=_
    rw [tagLeft]
    exact congrFun (projection x) (left j)
  have afterLeft (j : Σ t : T, Idx (.inl t)) :
      leftValues Idx C₁ j=(A *ᵥ (E *ᵥ x+q)) (left j) := by
    change (M *ᵥ (x+y)) (pack ⟨.inl j.1,j.2⟩)=_
    rw [tagLeft,Matrix.mulVec_add,Matrix.mulVec_add,Pi.add_apply,Pi.add_apply]
    exact congrArg₂ (·+·) (congrFun (projection x) (left j)) (congrFun (lift q) (.inl (left j)))
  have afterRight : rightValues Idx C₁=rightValues Idx C₀ := by
    funext j
    change (M *ᵥ (x+y)) (pack ⟨.inr j.1,j.2⟩)=(M *ᵥ x) (pack ⟨.inr j.1,j.2⟩)
    rw [tagRight,Matrix.mulVec_add,Pi.add_apply]
    have h : (M *ᵥ y) (split (.inr (right j)))=0 := congrFun (lift q) (.inr (right j))
    rw [h,add_zero]
  have exactCount : occupied Idx C₀=occupied Idx C₁+drop := by
    rw [count_split Idx C₀,count_split Idx C₁,afterRight,funext atLeft,funext afterLeft]
    change occupied (fun t : T => Idx (.inl t)) (fun j => (A *ᵥ (E *ᵥ x)) (left j)) =
      occupied (fun t : T => Idx (.inl t)) (fun j => (A *ᵥ (E *ᵥ x+q)) (left j))+drop at gain
    rw [gain]
    exact Nat.add_right_comm _ _ _
  refine ⟨y,CSSPhysicalTransfer.weight_support L lSup q,?_⟩
  rw [listed_energy Idx b size,listed_energy Idx b size]
  change 2^b*occupied Idx C₀=2^b*occupied Idx C₁+2^b*drop
  rw [exactCount,mul_add]

end
end MemoryProofs.CSSCoreMoveEnergy

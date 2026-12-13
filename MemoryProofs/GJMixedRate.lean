import MemoryProofs.GJMixedNormalized

namespace MemoryProofs.GJMixedRate
open NumberField GJFaces GJFaceGeometry GJChamberCounts
open GJRateProfile GJMixedMiddle GJMixedCounts GJMixedNormalized
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 150000

def ladderMode (i : Fin 4) : Bool := decide (2 ≤ i.val)

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}

theorem chamber_nonempty : Nonempty (Chamber A ev (n:=n)) := by
  let e : GJTransport.Frames A := fun _ => ⟨1,by simp⟩
  refine ⟨⟨GJDeck.orbit (GJActual.group A) n (make A ev e (fun _ => none)),?_⟩⟩
  rw [shape_mk,liftShape_make]

variable [Fintype (Table A ev n)]

/-- Number of middle-layer coordinates in the two-sided cylinder size
formula, expressed using the actual quotient layers. -/
def paddedSize (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) : ℕ :=
  chainDim A ev (n:=n) mode tw 2 + shapeSum A ev (n:=n) mode tw true 2 +
    chainDim A ev (n:=n) mode tw 1 + shapeSum A ev (n:=n) mode tw true 0 +
    chainDim A ev (n:=n) mode tw 3

theorem padded_size_formula (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) :
    let S := ratio d tw mode false
    (paddedSize A ev (n:=n) mode tw : ℚ) =
      (Nat.card (Chamber A ev (n:=n)) : ℚ) * paddedDegreeTwo (S 0) (S 1) (S 2) (S 3) := by
  dsimp only
  obtain ⟨_,a,b,c,_,t,u⟩ := dimensions A ev hn mode tw
  unfold paddedSize paddedDegreeTwo
  push_cast
  rw [a,b,c,t,u]
  ring

variable {r : ℕ}
  (D : GJBase.Data (Fin 4) (GJBase.sizes r) K) (evenD : ∀ i, Even (GJBase.sizes r i))
  [Fintype (Table D evenD n)]

/-- Middle Betti dimension over the actual coefficient field, divided by the
coordinate budget of the two-sided cylinder. The quotient and all four
axis maps are the ones used in the mixed transfer. -/
theorem actual_middle_rate (hn : 1≤n) (hr : 10≤r) :
    0 < paddedSize D evenD (n:=n) ladderMode (ladderTwist r) ∧
    (2/25 : ℚ) < (betti D evenD hn ladderMode (ladderTwist r) 2 : ℚ) /
      paddedSize D evenD (n:=n) ladderMode (ladderTwist r) := by
  let S := ratio (GJBase.sizes r) (ladderTwist r) ladderMode false
  let L := fourDimensionalLower (S 0) (S 1) (S 2) (S 3)
  let P := paddedDegreeTwo (S 0) (S 1) (S 2) (S 3)
  let N : ℚ := Nat.card (Chamber D evenD (n:=n))
  have npos : 0<N := by
    haveI := chamber_nonempty D evenD (n:=n)
    change (0 : ℚ)<(Nat.card (Chamber D evenD (n:=n)) : ℚ)
    exact_mod_cast (Nat.card_pos (α:=Chamber D evenD (n:=n)))
  have arith : 0<P ∧ (2/25 : ℚ)<L/P := by
    simpa only [P,L,S,ratio,Bool.false_xor,GJShapePolynomial.ratio,show ladderMode 0=false from rfl,
      show ladderMode 1=false from rfl,show ladderMode 2=true from rfl,show ladderMode 3=true from rfl,
      Bool.false_eq_true,if_false,if_true] using ladder_mixed_arithmetic r hr
  have size := padded_size_formula D evenD hn ladderMode (ladderTwist r)
  change (paddedSize D evenD (n:=n) ladderMode (ladderTwist r) : ℚ)=N*P at size
  have pos : 0<(paddedSize D evenD (n:=n) ladderMode (ladderTwist r) : ℚ) :=
    size.symm ▸ mul_pos npos arith.1
  have lower : N*L ≤ (betti D evenD hn ladderMode (ladderTwist r) 2 : ℚ) :=
    normalized_middle_lower D evenD hn ladderMode (ladderTwist r)
  refine ⟨by exact_mod_cast pos,(lt_div_iff₀ pos).mpr ?_⟩
  rw [size,← mul_left_comm]
  exact (mul_lt_mul_of_pos_left ((lt_div_iff₀ arith.1).mp arith.2) npos).trans_le lower

end
end MemoryProofs.GJMixedRate

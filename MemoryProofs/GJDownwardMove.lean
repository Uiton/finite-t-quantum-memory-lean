import MemoryProofs.GJPhysicalSupport

namespace MemoryProofs.GJDownwardMove
open NumberField GJFaces GJCoefficients GJPhysicalCylinder GJPhysicalSupport
open CSSMatrixSupport CSSBlockSupport CSSQuotientChecks GJMixedDegree CSSDegreeHomology
open Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide

local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔽" => Coeff d
local notation "𝔹" => ZMod 2
local notation "aI" => AI A ev (n:=n) mode tw
local notation "bI" => BI A ev (n:=n) mode tw
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "R" => GJPhysicalDownward.ReadoutIndex A ev (n:=n) mode tw
local notation "L" => Bit (d:=d)

abbrev input := bI 2 ⊕ aI 1
local notation "J" => input A ev (n:=n) mode tw

/-- A core move writes the B2 group and a residual move writes the
shifted A1 group. The A2 component and both disk groups receive zero. -/
def liftField : Matrix p₂ J 𝔽 :=
  fromRows 0 (fromBlocks 1 0 0 (fromRows 1 0))

def effectField : Matrix R J 𝔽 :=
  fromBlocks (slice (GJMixedTransfer.dualMatrix A ev hn mode tw) (bGrade A ev mode tw)
    (bGrade A ev mode tw) 1 2) 0 0 1

theorem lift_field_support : Bound (liftField A ev (n:=n) mode tw) 2 := by
  exact CSSBlockSupport.rows Bound.zero
    (blocks Bound.one Bound.zero Bound.zero (CSSBlockSupport.rows Bound.one Bound.zero))

theorem readout_effect : minusMatrix A ev hn mode tw * liftField A ev mode tw =
    effectField A ev hn mode tw := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul]
  apply LinearMap.ext
  intro v
  let b := v ∘ Sum.inl
  let t := v ∘ Sum.inr
  have w : liftField A ev mode tw *ᵥ v=Sum.elim (0 : aI 2 → 𝔽) (Sum.elim b (Sum.elim t (0 : Disk A ev mode tw → 𝔽))) := by
    unfold liftField
    simp only [rows_action,fromBlocks_mulVec,one_mulVec,zero_mulVec,add_zero,zero_add]
    rfl
  change minusMatrix A ev hn mode tw *ᵥ (liftField A ev mode tw *ᵥ v) =
    effectField A ev hn mode tw *ᵥ v
  rw [w]
  have l (p : aI 2 → 𝔽) (q : bI 2 ⊕ (aI 1 ⊕ Disk A ev (n:=n) mode tw) → 𝔽) :
      Sum.elim p q ∘ Sum.inl=p := rfl
  unfold minusMatrix effectField
  simp only [fromBlocks_mulVec,cols_action,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
    zero_mulVec,mulVec_zero,one_mulVec,zero_add,add_zero]
  simp only [l,mulVec_zero,zero_add]
  rfl

def binaryLift : Matrix (p₂ × L) (J × L) 𝔹 :=
  binary (basis A) (liftField A ev mode tw)

theorem binary_lift_support : Bound (binaryLift A ev (n:=n) mode tw) (2*commonDegree d) :=
  binary_support _ (lift_field_support A ev mode tw) _

/-- This equality is on the physical bit coordinates and separates
the B-core syndrome from the freely prescribed A1 residual. -/
theorem binary_readout_effect :
    GJMeasuredCSS.measuredZ A ev hn mode tw * binaryLift A ev mode tw =
      binary (basis A) (effectField A ev hn mode tw) := by
  rw [measured_Z_matrix,binaryLift,binary_mul,readout_effect]

end
end MemoryProofs.GJDownwardMove

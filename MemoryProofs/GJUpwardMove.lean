import MemoryProofs.GJPhysicalSupport

namespace MemoryProofs.GJUpwardMove
open NumberField GJFaces GJCoefficients GJPhysicalCylinder GJPhysicalCone GJPhysicalSupport
open CSSMatrixSupport CSSBlockSupport CSSQuotientChecks CSSDegreeHomology GJMixedDegree
open Matrix LinearMap
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔽" => Coeff d
local notation "𝔹" => ZMod 2
local notation "Fbit" => Bit (d:=d)
local notation "aI" => AI A ev (n:=n) mode tw
local notation "Q" => LayerAt A ev (n:=n) mode tw
local notation "S₂" => GJPhysicalUpward.Split A ev (n:=n) mode tw 2
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "U" => GJMeasuredCSS.UpperIndex A ev (n:=n) mode tw

abbrev input := Q 3 ⊕ Q 5
local notation "J" => input A ev (n:=n) mode tw

/-- Inverse change for chain coordinates. Its transpose implements
physical covectors from the split coordinates. -/
def intoSplit : Matrix S₂ p₂ 𝔽 :=
  let e : S₂ ≃ p₂ := GJPhysicalUpward.tag A ev (n:=n) mode tw 2
  perm e * shearMatrix A ev hn mode tw

theorem into_support : Bound (intoSplit A ev hn mode tw) (2+2*mapCap d) := by
  unfold intoSplit
  simpa only [one_mul] using (perm_support (F:=𝔽)
    (show S₂ ≃ p₂ from GJPhysicalUpward.tag A ev (n:=n) mode tw 2)).mul
      (shear_support A ev hn mode tw)

theorem into_inverse :
    (intoSplit A ev hn mode tw) * toPhysical A ev hn mode tw=1 := by
  let e : S₂ ≃ p₂ := GJPhysicalUpward.tag A ev (n:=n) mode tw 2
  let T : Matrix p₂ p₂ 𝔽 := shearMatrix A ev hn mode tw
  have sq (v : p₂ → 𝔽) : T *ᵥ (T *ᵥ v)=v := by
    letI : DecidableEq (BI A ev (n:=n) mode tw 2 ⊕ (aI 1 ⊕ Disk A ev (n:=n) mode tw)) := Classical.decEq _
    have square : T*T=1 := by
      unfold T shearMatrix
      rw [fromBlocks_multiply]
      have cancel (M : Matrix (aI 2) (BI A ev (n:=n) mode tw 2 ⊕ (aI 1 ⊕ Disk A ev (n:=n) mode tw)) 𝔽) :
          M+M=0 := by
        have zero : (2:𝔽)=0 := CharP.cast_eq_zero 𝔽 2
        calc
          M+M = (2:𝔽) • M := (two_smul 𝔽 M).symm
          _ = 0 := by rw [zero,zero_smul]
      simp [cancel,fromBlocks_one]
    rw [mulVec_mulVec,square,one_mulVec]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_one]
  apply LinearMap.ext
  intro v
  change ((intoSplit A ev hn mode tw) * toPhysical A ev hn mode tw) *ᵥ v=v
  unfold intoSplit toPhysical
  simp only [← mulVec_mulVec,perm_action]
  change (T *ᵥ (T *ᵥ (v ∘ e.symm))) ∘ e=v
  rw [sq]
  funext j
  exact congrArg v (e.symm_apply_apply j)

def diskFromResidual : Matrix (Q 4) (Q 3) 𝔽 := deltaM A ev hn mode tw 3
def coneFromResidual : Matrix (Q 2) (Q 3) 𝔽 :=
  let W : Matrix (Q 3) (Q 4) 𝔽 := fillingM A ev hn mode tw 3
  let U₂ : Matrix (Q 2) (Q 3) 𝔽 := fillingM A ev hn mode tw 2
  U₂ * (1+W*diskFromResidual A ev hn mode tw)

def liftSplit : Matrix S₂ J 𝔽 :=
  fromRows 0 (fromBlocks (coneFromResidual A ev hn mode tw) 0
    (diskFromResidual A ev hn mode tw) (fillingM A ev hn mode tw 4))

def liftField : Matrix p₂ J 𝔽 := (intoSplit A ev hn mode tw)ᵀ * liftSplit A ev hn mode tw

def moveCap (d : Fin 4 → ℕ) :=
  (2+2*mapCap d)*(54*(mapCap d)^3*(1+54*(mapCap d)^3*(3*mapCap d))+3*mapCap d+54*(mapCap d)^3)

theorem move_support : Bound (liftField A ev hn mode tw) (moveCap d) := by
  have d₃ : Bound (diskFromResidual A ev hn mode tw) (3*mapCap d) := delta_support A ev hn mode tw 3
  have w₂ : Bound (fillingM A ev hn mode tw 2 : Matrix (Q 2) (Q 3) 𝔽) (54*(mapCap d)^3) :=
    filling_support A ev hn mode tw 2
  have w₃ : Bound (fillingM A ev hn mode tw 3 : Matrix (Q 3) (Q 4) 𝔽) (54*(mapCap d)^3) :=
    filling_support A ev hn mode tw 3
  have w₄ := filling_support A ev hn mode tw 4
  have split := CSSBlockSupport.rows (Bound.zero (X:=aI 2) (Y:=J))
    (blocks (w₂.mul (Bound.one.add (w₃.mul d₃))) Bound.zero d₃ w₄)
  refine Bound.mono (M:=liftField A ev hn mode tw)
    ((transpose_bound _ (into_support A ev hn mode tw)).mul split) ?_
  unfold moveCap
  simp

def residualOutput : Matrix U J 𝔽 := fromRows 0 1

theorem split_effect :
    plusSplit A ev hn mode tw * liftSplit A ev hn mode tw = residualOutput A ev mode tw := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul]
  apply LinearMap.ext
  intro v
  let z := v ∘ Sum.inl
  let w := v ∘ Sum.inr
  let r := (residualSplit A ev hn mode tw).symm (z,w)
  have close : delta A ev hn mode tw 3 r.1.val=0 := r.1.property
  have back : delta A ev hn mode tw 2 (filling A ev hn mode tw 2 r.1.val)=r.1.val := by
    have eq := identity_three A ev hn mode tw r.1.val
    rw [close,map_zero] at eq
    have simplify (x : Q 3 → 𝔽) : Add.add x 0=x := add_zero x
    rwa [simplify] at eq
  have lift : liftSplit A ev hn mode tw *ᵥ v=
      Sum.elim (0 : aI 2 → 𝔽) (Sum.elim (filling A ev hn mode tw 2 r.1.val) r.2) := by
    unfold liftSplit coneFromResidual diskFromResidual
    simp only [rows_action,fromBlocks_mulVec,zero_mulVec,add_zero,← mulVec_mulVec,
      Matrix.add_mulVec,one_mulVec]
    rfl
  change plusSplit A ev hn mode tw *ᵥ (liftSplit A ev hn mode tw *ᵥ v)=residualOutput A ev mode tw *ᵥ v
  rw [lift]
  unfold plusSplit residualDisk residualOutput
  simp only [rows_action,fromBlocks_mulVec,zero_mulVec,mulVec_zero,add_zero,zero_add,
    ← mulVec_mulVec,Matrix.add_mulVec,one_mulVec]
  have H := (residualSplit A ev hn mode tw).apply_symm_apply (z,w)
  change (r.1.val+filling A ev hn mode tw 3
    (r.2+filling A ev hn mode tw 4 (delta A ev hn mode tw 4 r.2)),delta A ev hn mode tw 4 r.2)=(z,w) at H
  have l (a : aI 2 → 𝔽) (b : Q 2 ⊕ Q 4 → 𝔽) : Sum.elim a b ∘ Sum.inl=a := rfl
  simp only [l,mulVec_zero]
  change Sum.elim (0 : aI 3 → 𝔽) (Sum.elim (Add.add (α:=Q 3 → 𝔽) (delta A ev hn mode tw 2 (filling A ev hn mode tw 2 r.1.val)) _)
    (delta A ev hn mode tw 4 r.2)) = Sum.elim (0 : aI 3 → 𝔽) v
  rw [back]
  refine (congrArg (fun c : (Q 3 → 𝔽) × (Q 5 → 𝔽) =>
    Sum.elim (0 : aI 3 → 𝔽) (Sum.elim c.1 c.2)) H).trans ?_
  funext j
  rcases j with j|(j|j) <;> rfl

theorem readout_effect :
    plusMatrix A ev hn mode tw * liftField A ev hn mode tw = residualOutput A ev mode tw := by
  have inv : (toPhysical A ev hn mode tw)ᵀ * (intoSplit A ev hn mode tw)ᵀ=1 := by
    rw [← transpose_mul,into_inverse,transpose_one]
  unfold plusMatrix liftField
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (plusSplit A ev hn mode tw),inv,Matrix.mul_one,split_effect]

def binaryLift : Matrix (p₂ × Fbit) (J × Fbit) 𝔹 :=
  binary (CSSTraceBinary.dual (basis A)) (liftField A ev hn mode tw)

theorem binary_lift_support :
    Bound (binaryLift A ev hn mode tw) (moveCap d*commonDegree d) :=
  binary_support _ (move_support A ev hn mode tw) _

theorem binary_readout_effect :
    GJMeasuredCSS.measuredX A ev hn mode tw * binaryLift A ev hn mode tw =
      binary (CSSTraceBinary.dual (basis A)) (residualOutput A ev mode tw) := by
  rw [measured_X_matrix,binaryLift,binary_mul,readout_effect]

end
end MemoryProofs.GJUpwardMove

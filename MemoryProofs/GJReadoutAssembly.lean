import MemoryProofs.GJPhysicalDistance
import MemoryProofs.GJResidualDescent
import MemoryProofs.CSSLocalSyndrome

namespace MemoryProofs.GJReadoutAssembly
open NumberField GJFaces GJCoefficients GJPhysicalCylinder GJPhysicalCone GJPhysicalSupport
open GJCoreProjections GJMixedDegree CSSDegreeHomology CSSQuotientChecks
open CSSMatrixSupport CSSBlockSupport
open CSSTraceBinary (encode encode_mulVec dual)
open Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 230000

local notation "𝔹" => ZMod 2

def sumBits (C R T : Type*) : (C × T ⊕ R × T) ≃ (C ⊕ R) × T :=
  (Equiv.sumProdDistrib C R T).symm

section Encode
variable {F I P C R T : Type*} [Field F] [Algebra 𝔹 F]
  [Fintype I] [Fintype P] [Fintype T] [DecidableEq T] (b : Basis T 𝔹 F)

private theorem binary_left [Fintype C] [Fintype R]
    (M : Matrix (C ⊕ R) P F) (D : Matrix C I F) (E : Matrix I P F)
    (he : ∀ u : P → F, (M *ᵥ u) ∘ Sum.inl=D *ᵥ (E *ᵥ u))
    (v : P × T → 𝔹) :
    (binary b M *ᵥ v) ∘ sumBits C R T ∘ Sum.inl=binary b D *ᵥ (binary b E *ᵥ v) := by
  let e := encode b P
  rw [← e.apply_symm_apply v,encode_mulVec,encode_mulVec,encode_mulVec]
  funext ⟨i,t⟩
  change b.equivFun ((M *ᵥ e.symm v) (Sum.inl i)) t=b.equivFun ((D *ᵥ (E *ᵥ e.symm v)) i) t
  rw [show (M *ᵥ e.symm v) (Sum.inl i)=(D *ᵥ (E *ᵥ e.symm v)) i from congrFun (he _) i]

private theorem binary_core_lift (M : Matrix (C ⊕ R) P F) (L : Matrix P I F)
    (D : Matrix C I F) (he : ∀ u : I → F, M *ᵥ (L *ᵥ u)=Sum.elim (D *ᵥ u) (0 : R → F))
    (v : I × T → 𝔹) :
    (binary b M *ᵥ (binary b L *ᵥ v)) ∘ sumBits C R T =
      Sum.elim (binary b D *ᵥ v) (0 : R × T → 𝔹) := by
  let e := encode b I
  rw [← e.apply_symm_apply v,encode_mulVec,encode_mulVec,he,encode_mulVec]
  funext i
  rcases i with ⟨i,t⟩|⟨i,t⟩
  · rfl
  · change b.equivFun 0 t=0
    rw [map_zero]
    rfl

omit [Fintype I] [Fintype P] in
private theorem binary_injected [Fintype R] [DecidableEq R] (v : R × T → 𝔹) :
    (binary b (fromRows (0 : Matrix C R F) 1) *ᵥ v) ∘ sumBits C R T=Sum.elim (0 : C × T → 𝔹) v := by
  let e := encode b R
  rw [← e.apply_symm_apply v,encode_mulVec,rows_action,zero_mulVec,one_mulVec]
  funext i
  rcases i with ⟨i,t⟩|⟨i,t⟩
  · change b.equivFun 0 t=0
    rw [map_zero]
    rfl
  · rfl
end Encode

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔽" => Coeff d
local notation "l" => Bit (d:=d)
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "aI" => AI A ev (n:=n) mode tw
local notation "bI" => BI A ev (n:=n) mode tw
local notation "Q" => LayerAt A ev (n:=n) mode tw
local notation "J" => GJUpwardMove.input A ev (n:=n) mode tw
local notation "S₂" => GJPhysicalUpward.Split A ev (n:=n) mode tw 2
local notation "minusM" => minusMatrix A ev hn mode tw
local notation "plusM" => plusMatrix A ev hn mode tw
local notation "zMeas" => GJMeasuredCSS.measuredZ A ev hn mode tw
local notation "xMeas" => GJMeasuredCSS.measuredX A ev hn mode tw

def downCheckField : Matrix (bI 1) (bI 2) 𝔽 := bBoundary A ev hn mode tw 2
def downCheck := binary (basis A) (downCheckField A ev hn mode tw)
def upCheck := binary (dual (basis A)) (coreUp A ev (n:=n) mode tw)

def downCoreField : Matrix p₂ (bI 2) 𝔽 :=
  (GJDownwardMove.liftField A ev (n:=n) mode tw).submatrix id Sum.inl
def downCoreLift := binary (basis A) (downCoreField A ev (n:=n) mode tw)

def upCoreField : Matrix p₂ (aI 2) 𝔽 :=
  (GJUpwardMove.intoSplit A ev hn mode tw)ᵀ * fromRows 1 (0 : Matrix (Q 2 ⊕ Q 4) (aI 2) 𝔽)
def upCoreLift := binary (dual (basis A)) (upCoreField A ev hn mode tw)

theorem down_core_support :
    Bound (downCoreLift A ev (n:=n) mode tw) (2*commonDegree d) := by
  have h := (GJDownwardMove.lift_field_support A ev (n:=n) mode tw).submatrix
    (Equiv.refl p₂).toEmbedding (Function.Embedding.inl : bI 2 ↪ GJDownwardMove.input A ev mode tw)
  exact binary_support _ h _

theorem up_core_support :
    Bound (upCoreLift A ev hn mode tw) ((2+2*mapCap d)*commonDegree d) := by
  have h := (transpose_bound _ (GJUpwardMove.into_support A ev hn mode tw)).mul
    (CSSBlockSupport.rows (Bound.one (F:=𝔽) (X:=aI 2)) (Bound.zero (X:=Q 2 ⊕ Q 4)))
  exact binary_support _ (by simpa only [add_zero,mul_one] using h) _

theorem down_projection (v : p₂ × l → 𝔹) :
    (zMeas *ᵥ v) ∘ sumBits (bI 1) (aI 1) l ∘ Sum.inl=
      downCheck A ev hn mode tw *ᵥ (minusBinary A ev hn mode tw *ᵥ v) := by
  rw [measured_Z_matrix]
  apply binary_left
  intro u
  let D := downCheckField A ev hn mode tw
  change (minusM *ᵥ u) ∘ Sum.inl=D *ᵥ (minusCore A ev hn mode tw *ᵥ u)
  unfold minusMatrix minusCore D downCheckField bBoundary
  simp only [fromBlocks_mulVec,cols_action,one_mulVec,zero_mulVec,add_zero,zero_add,
    ← mulVec_mulVec,Matrix.mulVec_add]
  rfl

theorem up_projection (v : p₂ × l → 𝔹) :
    (xMeas *ᵥ v) ∘ sumBits (aI 3) J l ∘ Sum.inl=
      upCheck A ev mode tw *ᵥ (plusBinary A ev hn mode tw *ᵥ v) := by
  rw [measured_X_matrix]
  apply binary_left
  intro u
  unfold plusMatrix plusCore plusSplit
  simp only [← mulVec_mulVec,fromBlocks_mulVec,cols_action,one_mulVec,zero_mulVec,add_zero]
  rfl

theorem down_core_effect (v : bI 2 × l → 𝔹) :
    (zMeas *ᵥ (downCoreLift A ev mode tw *ᵥ v)) ∘ sumBits (bI 1) (aI 1) l=
      Sum.elim (downCheck A ev hn mode tw *ᵥ v) (0 : aI 1 × l → 𝔹) := by
  rw [measured_Z_matrix]
  apply binary_core_lift
  intro u
  have h := (Matrix.submatrix_mul minusM (GJDownwardMove.liftField A ev mode tw)
    id id (Sum.inl : bI 2 → GJDownwardMove.input A ev mode tw) Function.bijective_id).symm
  rw [Matrix.submatrix_id_id,GJDownwardMove.readout_effect] at h
  change minusM *ᵥ (downCoreField A ev mode tw *ᵥ u)=_
  rw [mulVec_mulVec,downCoreField,h]
  have h' : (GJDownwardMove.effectField A ev hn mode tw).submatrix id Sum.inl =
      fromRows (downCheckField A ev hn mode tw) (0 : Matrix (aI 1) (bI 2) 𝔽) := by
    ext i j
    cases i <;> rfl
  rw [h',rows_action,zero_mulVec]

theorem up_core_effect (v : aI 2 × l → 𝔹) :
    (xMeas *ᵥ (upCoreLift A ev hn mode tw *ᵥ v)) ∘ sumBits (aI 3) J l=
      Sum.elim (upCheck A ev mode tw *ᵥ v) (0 : J × l → 𝔹) := by
  rw [measured_X_matrix]
  apply binary_core_lift
  intro u
  have inv : (toPhysical A ev hn mode tw)ᵀ * (GJUpwardMove.intoSplit A ev hn mode tw)ᵀ=1 := by
    rw [← transpose_mul,GJUpwardMove.into_inverse,transpose_one]
  change plusM *ᵥ (upCoreField A ev hn mode tw *ᵥ u)=_
  unfold upCoreField plusMatrix
  rw [mulVec_mulVec,← Matrix.mul_assoc,Matrix.mul_assoc (plusSplit A ev hn mode tw),inv,Matrix.mul_one,
    ← mulVec_mulVec,rows_action,one_mulVec,zero_mulVec]
  unfold plusSplit
  have h₁ : Sum.elim u (0 : Q 2 ⊕ Q 4 → 𝔽) ∘ Sum.inl=u := rfl
  have h₂ : Sum.elim u (0 : Q 2 ⊕ Q 4 → 𝔽) ∘ Sum.inr=0 := rfl
  rw [fromBlocks_mulVec,h₁,h₂,zero_mulVec,Matrix.mulVec_zero,add_zero,add_zero,zero_mulVec]

theorem down_residual_effect (v : aI 1 × l → 𝔹) :
    (zMeas *ᵥ (GJResidualDescent.downLift A ev mode tw *ᵥ v)) ∘ sumBits (bI 1) (aI 1) l=
      Sum.elim (0 : bI 1 × l → 𝔹) v := by
  rw [mulVec_mulVec,GJResidualDescent.down_effect]
  exact binary_injected (basis A) v

theorem up_residual_effect (v : J × l → 𝔹) :
    (xMeas *ᵥ (GJUpwardMove.binaryLift A ev hn mode tw *ᵥ v)) ∘ sumBits (aI 3) J l=
      Sum.elim (0 : aI 3 × l → 𝔹) v := by
  rw [mulVec_mulVec,GJUpwardMove.binary_readout_effect]
  exact binary_injected (dual (basis A)) v

end
end MemoryProofs.GJReadoutAssembly

import MemoryProofs.GJCharacterFamily
import MemoryProofs.CSSCharacterDescent

namespace MemoryProofs.GJResidualDescent
open NumberField GJFaces GJCoefficients GJPhysicalCylinder GJPhysicalSupport GJCharacterChecks
open CSSBlockSupport CSSMatrixSupport CSSQuotientChecks
open CSSTraceBinary (encode encode_mulVec dual)
open Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000

universe u
variable {K : Type u} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔽" => Coeff d
local notation "𝔹" => ZMod 2
local notation "l" => Bit (d:=d)
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "aI" => AI A ev (n:=n) mode tw
local notation "XT" => (xTags A ev (n:=n) mode tw)
local notation "ZT" => (zTags A ev (n:=n) mode tw)
local notation "J" => GJUpwardMove.input A ev (n:=n) mode tw
local notation "D" => GJPhysicalDownward.ReadoutIndex A ev (n:=n) mode tw
local notation "U" => GJMeasuredCSS.UpperIndex A ev (n:=n) mode tw

private def residueEmbedding {C R : Type*} (L : Type*) : R × L ↪ (C ⊕ R) × L :=
  Function.Embedding.prodMap Function.Embedding.inr (Function.Embedding.refl L)

private theorem binary_sum_effect {F C R T : Type*} [Field F] [Algebra 𝔹 F]
    [Fintype R] [Fintype T] [DecidableEq T] (b : Basis T 𝔹 F)
    (M : Matrix (C ⊕ R) R F)
    (effect : ∀ v : R → F, M *ᵥ v=Sum.elim (0 : C → F) v) (w : R × T → 𝔹) :
    (∀ j, (binary b M *ᵥ w) (residueEmbedding T j)=w j) ∧
      (∀ u, (∀ j, residueEmbedding T j≠u) → (binary b M *ᵥ w) u=0) := by
  let e := encode b R
  have h : binary b M *ᵥ w=encode b (C ⊕ R) (Sum.elim (0 : C → F) (e.symm w)) := by
    rw [← e.apply_symm_apply w,encode_mulVec,effect,LinearEquiv.symm_apply_apply]
  constructor
  · intro ⟨j,t⟩
    rw [h]
    exact congrFun (e.apply_symm_apply w) (j,t)
  · intro ⟨j,t⟩ h'
    cases j with
    | inl j =>
      rw [h]
      change b.equivFun 0 t=0
      rw [map_zero]
      rfl
    | inr j => exact (h' (j,t) rfl).elim

def downField : Matrix p₂ (aI 1) 𝔽 :=
  (GJDownwardMove.liftField A ev (n:=n) mode tw).submatrix id Sum.inr

def downLift : Matrix (p₂ × l) (aI 1 × l) 𝔹 := binary (basis A) (downField A ev mode tw)

theorem down_support :
    Bound (downLift A ev (n:=n) mode tw) (2*commonDegree d) := by
  have h := (GJDownwardMove.lift_field_support A ev (n:=n) mode tw).submatrix
    (Equiv.refl p₂).toEmbedding (Function.Embedding.inr : aI 1 ↪ GJDownwardMove.input A ev mode tw)
  exact binary_support _ h _

theorem down_effect :
    GJMeasuredCSS.measuredZ A ev hn mode tw * downLift A ev mode tw =
      binary (basis A) (fromRows (0 : Matrix (BI A ev mode tw 1) (aI 1) 𝔽) 1) := by
  rw [measured_Z_matrix,downLift,binary_mul]
  apply congrArg (binary (basis A))
  unfold downField
  have h := (Matrix.submatrix_mul (minusMatrix A ev hn mode tw) (GJDownwardMove.liftField A ev mode tw)
    id id (Sum.inr : aI 1 → GJDownwardMove.input A ev mode tw) Function.bijective_id).symm
  rw [Matrix.submatrix_id_id,GJDownwardMove.readout_effect] at h
  rw [h]
  ext i j
  cases i <;> rfl

private theorem injection_action {C R : Type*} [Fintype R] [DecidableEq R] (v : R → 𝔽) :
    fromRows (0 : Matrix C R 𝔽) 1 *ᵥ v=Sum.elim (0 : C → 𝔽) v := by
  rw [rows_action,zero_mulVec,one_mulVec]

open CSSCharacterDescent in
/-- An occupied shifted A1 face admits an actual bounded physical
move that lowers the full tagged Z-check energy by one face unit. -/
theorem downward_face (v : p₂ × l → 𝔹)
    (a : (aTags A ev (n:=n) mode tw 1).Tag)
    (occupied : value (ZT).coord (taggedZ A ev hn mode tw) v (.inr a)≠0) :
    ∃ move : p₂ × l → 𝔹, Barrier.weight move≤width d*(2*commonDegree d) ∧
      energy (ZT).coord (width d) (taggedZ A ev hn mode tw) v =
        energy (ZT).coord (width d) (taggedZ A ev hn mode tw) (v+move)+2^width d := by
  let ι : aI 1 × l ↪ D × l := residueEmbedding l
  have h (w : aI 1 × l → 𝔹) := binary_sum_effect (basis A) _
    (injection_action (d:=d) (C:=BI A ev (n:=n) mode tw 1) (R:=aI 1)) w
  have eff := down_effect A ev hn mode tw
  apply bounded_clears (ZT).coord (ZT).pack ι (width d) (2*commonDegree d)
    (z_width A ev hn mode tw) (GJMeasuredCSS.measuredZ A ev hn mode tw) (downLift A ev mode tw)
    (down_support A ev mode tw).col _ _ v (.inr a) _ occupied
  · intro w j
    rw [mulVec_mulVec,eff]
    exact (h w).1 j
  · intro w j hj
    rw [mulVec_mulVec,eff]
    exact (h w).2 j hj
  · intro j
    exact ⟨((aTags A ev mode tw 1).pack ⟨a,j.1⟩,j.2),rfl⟩

open CSSCharacterDescent in
/-- Every occupied residual cone tag on the Q3 or Q5 side can be
cleared by the actual inverse-transposed move while preserving A3. -/
theorem upward_face (v : p₂ × l → 𝔹)
    (a : ((coneTags A ev (n:=n) mode tw 3).sum (coneTags A ev (n:=n) mode tw 5)).Tag)
    (occupied : value (XT).coord (taggedX A ev hn mode tw) v (.inr a)≠0) :
    ∃ move : p₂ × l → 𝔹, Barrier.weight move≤width d*(GJUpwardMove.moveCap d*commonDegree d) ∧
      energy (XT).coord (width d) (taggedX A ev hn mode tw) v =
        energy (XT).coord (width d) (taggedX A ev hn mode tw) (v+move)+2^width d := by
  let ι : J × l ↪ U × l := residueEmbedding l
  let W := (coneTags A ev (n:=n) mode tw 3).sum (coneTags A ev (n:=n) mode tw 5)
  have h (w : J × l → 𝔹) := binary_sum_effect (dual (basis A)) _
    (injection_action (d:=d) (C:=aI 3) (R:=J)) w
  apply bounded_clears (XT).coord (XT).pack ι (width d) (GJUpwardMove.moveCap d*commonDegree d)
    (x_width A ev hn mode tw) (GJMeasuredCSS.measuredX A ev hn mode tw) (GJUpwardMove.binaryLift A ev hn mode tw)
    (GJUpwardMove.binary_lift_support A ev hn mode tw).col _ _ v (.inr a) _ occupied
  · intro w j
    rw [mulVec_mulVec,GJUpwardMove.binary_readout_effect]
    exact (h w).1 j
  · intro w j hj
    rw [mulVec_mulVec,GJUpwardMove.binary_readout_effect]
    exact (h w).2 j hj
  · intro j
    exact ⟨(W.pack ⟨a,j.1⟩,j.2),rfl⟩

end
end MemoryProofs.GJResidualDescent

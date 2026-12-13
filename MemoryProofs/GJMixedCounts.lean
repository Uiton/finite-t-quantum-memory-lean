import MemoryProofs.GJMixedDegree
import MemoryProofs.GJShapePolynomial

namespace MemoryProofs.GJMixedCounts
open NumberField Matrix GJFaces GJFaceGeometry GJCoefficients GJRows GJChamberCounts
open GJMixedDegree GJMixedActual GJAnchoredFaces GJAnchoredBlocks GJMixedLocal
open GJComplement
open GJLayerCounts (message RankMasks RankFaces maskDecomposition starSize_pos)
open GJRateProfile (messages_le_length)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 170000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ)

local notation "Q" => Table A ev n
local notation "S" => StalkIndex A ev (n:=n) mode tw
local notation "𝔽" => Coeff d

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
  GJAnchorTensor.upperFT GJMixedTensor.tensorFiberFT GJAnchoredBlocks.neighborFinite

def endpointDim (d tw : Fin 4 → ℕ) (i : Fin 4) (c m : Bool) : ℕ :=
  if m then (2^d i+1)-message d tw i c else message d tw i c

def weight (d tw : Fin 4 → ℕ) (mode : Fin 4 → Bool) (dual : Bool) (m : Mask (Fin 4)) : ℕ :=
  ∏ i, match m i with
    | none => 1
    | some c => endpointDim d tw i c (Bool.xor dual (mode i))

theorem endpointDim_complement (i : Fin 4) (c m : Bool) :
    (2^d i+1)-endpointDim d tw i c m=endpointDim d tw i c (!m) := by
  cases m
  · rfl
  · have h := messages_le_length d tw i
    have le : message d tw i c≤2^d i+1 := by cases c <;> omega
    simp [endpointDim,Nat.sub_sub_self le]

theorem basis_card (i : Fin 4) (c m : Bool) :
    Fintype.card (basis (F:=fieldAt A i) (tw i) (some c) m)=endpointDim d tw i c m := by
  cases m
  · change Fintype.card (Fin (GJStalk.degree (Fintype.card (fieldAt A i)) (tw i) c+1))=_
    rw [Fintype.card_fin,residue_card A i]
    rfl
  · change Fintype.card (CIndex (fieldAt A i) (tw i) c)=_
    rw [ccard,residue_card A i]
    rfl

theorem primal_stalk_card (a : Q) : Nat.card (S a)=weight d tw mode false (shape A ev a) := by
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (basis (F:=fieldAt A i) (tw i) (shape A ev a i) (mode i))=_
  cases h : shape A ev a i
  · cases mode i <;> rfl
  · simpa only [Bool.false_xor] using basis_card A tw i _ (mode i)

theorem local_dual_card (a : Q) (i : Fin 4) :
    Nat.card (localData A ev a mode tw i).retained =
      match shape A ev a i with | none => 1 | some c => endpointDim d tw i c (!mode i) := by
  by_cases e : shape A ev a i=none
  · simp only [localData,dif_pos e]
    have sub : Subsingleton (GJMixedTensor.At A ev a mode tw i) := by
      refine ⟨?_⟩
      rintro ⟨f,x⟩ ⟨g,y⟩
      have e' : f=g := Subtype.ext ((fixed_edge A ev a i e f).trans (fixed_edge A ev a i e g).symm)
      subst g
      have shapeF : factorShape A ev i f.val=none :=
        (congrArg (factorShape A ev i) (fixed_edge A ev a i e f)).trans (factorShape_frame A ev i _ _)
      have hs : Subsingleton (basis (F:=fieldAt A i) (tw i) (factorShape A ev i f.val) (mode i)) :=
        shapeF.symm ▸ (inferInstance : Subsingleton Unit)
      exact congrArg (Sigma.mk f) (hs.elim x y)
    let f : Factor A ev a i := ⟨factorFace A ev i (GJVerticalMatrix.frame A ev a i) none,
      ⟨_,none,rfl⟩,fun c => by simp [anchorAt,e,factorFace]⟩
    letI : Unique (GJMixedTensor.At A ev a mode tw i) :=
      ⟨⟨⟨f,(factorShape_frame A ev i _ _).symm ▸ ()⟩⟩,fun x => sub.elim x _⟩
    simp only [e]
    exact Nat.card_unique
  · let c := (Option.ne_none_iff_exists'.mp e).choose
    have h : shape A ev a i=some c := (Option.ne_none_iff_exists'.mp e).choose_spec
    simp only [localData,dif_neg e]
    change Nat.card (ULift (CSSAnchorSplit.KernelIndex (GJMixedBlocks.encoderAt A ev tw a i c (mode i))ᵀ ⊕ Empty)) =
      match shape A ev a i with | none => 1 | some b => endpointDim d tw i b (!mode i)
    rw [h,Nat.card_ulift,Nat.card_sum,Nat.card_eq_fintype_card (α:=Empty),Fintype.card_empty,add_zero,
      Nat.card_eq_fintype_card,Fintype.card_fin,GJTensor.transpose_nullity _ (GJMixedBlocks.encoderAt_injective A ev tw a i c (mode i))]
    have hc := Fintype.card_congr (edgeChart A ev a i c)
    rw [Fintype.card_option,residue_card A i] at hc
    rw [hc,basis_card A tw i c (mode i),endpointDim_complement]

theorem dual_stalk_card (a : Q) : Nat.card (GJMixedRetraction.Retained A ev a mode tw) =
    weight d tw mode true (shape A ev a) := by
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [local_dual_card A ev mode tw a i]
  cases shape A ev a i
  · rfl
  · cases h : mode i <;> rfl

def primalLayer (j : ℤ) : CSSDegreeHomology.Layer (aGrade A ev (n:=n) mode tw) j ≃
    (Σ a : RankFaces A ev (n:=n) j, Fin 1 × S a.val) where
  toFun x := ⟨⟨x.val.1,x.property⟩,x.val.2⟩
  invFun x := ⟨⟨x.1.val,x.2⟩,x.1.property⟩
  left_inv := by rintro ⟨⟨a,x⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨a,h⟩,x⟩; rfl

def dualLayer (j : ℤ) : CSSDegreeHomology.Layer (bGrade A ev (n:=n) mode tw) j ≃
    (Σ a : RankFaces A ev (n:=n) (4-j), GJMixedRetraction.Retained A ev a.val mode tw) where
  toFun x := ⟨⟨x.val.1,by
    have e := x.property
    change 4-(rank A ev x.val.1 : ℤ)=j at e
    change (rank A ev x.val.1 : ℤ)=4-j
    omega⟩,x.val.2⟩
  invFun x := ⟨⟨x.1.val,x.2⟩,by
    have e := x.1.property
    change 4-(rank A ev x.1.val : ℤ)=j
    omega⟩
  left_inv := by rintro ⟨⟨a,x⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨a,h⟩,x⟩; rfl

variable [Fintype (Table A ev n)]

local instance rankFacesFinite (j : ℤ) : Fintype (RankFaces A ev (n:=n) j) :=
  inferInstanceAs (Fintype {a : Table A ev n // (rank A ev a : ℤ)=j})

def shapeSum (dual : Bool) (j : ℤ) : ℕ :=
  ∑ m : RankMasks j, Nat.card (FaceOf A ev (n:=n) m.val)*weight d tw mode dual m.val

theorem sum_by_mask (dual : Bool) (j : ℤ) :
    (∑ a : RankFaces A ev (n:=n) j, weight d tw mode dual (shape A ev a.val)) =
      shapeSum A ev (n:=n) mode tw dual j := by
  let F := maskDecomposition A ev (n:=n) j
  rw [← F.symm.sum_comp (fun a : RankFaces A ev (n:=n) j => weight d tw mode dual (shape A ev a.val))]
  unfold shapeSum
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  have e (a : FaceOf A ev (n:=n) m.val) : shape A ev (F.symm ⟨m,a⟩).val=m.val := a.property
  simp [e,nsmul_eq_mul,Nat.card_eq_fintype_card]

/-- Exact dimensions of the two actual indexed layers, grouped by face
shape. The dual degree is reversed on the physical chain index. -/
theorem primal_count (j : ℤ) :
    Nat.card (CSSDegreeHomology.Layer (aGrade A ev (n:=n) mode tw) j) =
      shapeSum A ev (n:=n) mode tw false j := by
  rw [Nat.card_congr (primalLayer A ev (n:=n) mode tw j),Nat.card_sigma]
  rw [← sum_by_mask A ev mode tw false j]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin 1),Fintype.card_fin,one_mul,primal_stalk_card A ev mode tw]

theorem dual_count (j : ℤ) :
    Nat.card (CSSDegreeHomology.Layer (bGrade A ev (n:=n) mode tw) j) =
      shapeSum A ev (n:=n) mode tw true (4-j) := by
  rw [Nat.card_congr (dualLayer A ev (n:=n) mode tw j),Nat.card_sigma]
  rw [← sum_by_mask A ev mode tw true (4-j)]
  apply Finset.sum_congr rfl
  intro a _
  exact dual_stalk_card A ev mode tw a.val

theorem normalized_counts (hn : 1 ≤ n) (dual : Bool) (j : ℤ) :
    (shapeSum A ev (n:=n) mode tw dual j : ℚ) =
      (Nat.card (Chamber A ev (n:=n)) : ℚ) *
        ∑ m : RankMasks j, (weight d tw mode dual m.val : ℚ)/starSize d m.val := by
  unfold shapeSum
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have e := face_count A ev (n:=n) hn m.val
  have h : ((Nat.card (FaceOf A ev (n:=n) m.val) : ℕ) : ℚ) * (starSize d m.val : ℚ) =
      (Nat.card (Chamber A ev (n:=n)) : ℚ) := by exact_mod_cast e
  have z : (starSize d m.val : ℚ)≠0 := by
    exact_mod_cast (starSize_pos (d:=d) m.val).ne'
  rw [Nat.cast_mul,← h]
  field_simp
  ring

end
end MemoryProofs.GJMixedCounts

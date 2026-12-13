import MemoryProofs.GJChamberCounts
import MemoryProofs.GJFlagSupport

namespace MemoryProofs.GJLayerCounts
open NumberField Matrix GJFaces GJFaceGeometry GJCoefficients GJRows GJChamberCounts
open GJFlagDegree GJVerticalMatrix GJAnchoredFaces GJAnchoredBlocks GJAnchorLocalRetraction
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 170000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (tw : Fin 4 → ℕ)

local notation "Q" => Table A ev n
local notation "S" => StalkIndex A ev (n:=n) tw
local notation "𝔽" => Coeff d

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJAnchorRetraction.localRetainedFinite GJAnchorRetraction.localRetainedDecide
  GJAnchorTensor.upperFT GJAnchorTensor.tensorFiberFT GJAnchoredBlocks.neighborFinite

def message (d tw : Fin 4 → ℕ) (i : Fin 4) (c : Bool) : ℕ :=
  GJStalk.degree (2^d i) (tw i) c + 1

def weight (d tw : Fin 4 → ℕ) (dual : Bool) (m : Mask (Fin 4)) : ℕ :=
  ∏ i, match m i with
    | none => 1
    | some c =>
      if dual then (2^d i+1)-message d tw i c else message d tw i c

theorem primal_stalk_card (a : Q) : Nat.card (S a)=weight d tw false (shape A ev a) := by
  rw [Nat.card_eq_fintype_card,local_card A ev tw]
  apply Finset.prod_congr rfl
  intro i _
  cases h : shape A ev a i <;>
    simp [weight,message,GJHorizontalFiber.faceDegree,h,GJVertexStalk.Degree,residue_card A i]

theorem local_dual_card (a : Q) (i : Fin 4) :
    Nat.card (localData A ev a tw i).retained =
      match shape A ev a i with | none => 1 | some c => (2^d i+1)-message d tw i c := by
  by_cases e : shape A ev a i=none
  · simp only [localData,dif_pos e]
    have h := Nat.card_congr (chartIndex A ev a i (t:=tw i))
    change Nat.card (GJAnchorTensor.At A ev a tw i) =
      Nat.card (Choices (fieldAt A i) (tw i) (shape A ev a i)) at h
    rw [h,e]
    change Nat.card PUnit = 1
    exact Nat.card_unique
  · let c := (Option.ne_none_iff_exists'.mp e).choose
    have h : shape A ev a i=some c := (Option.ne_none_iff_exists'.mp e).choose_spec
    simp only [localData,dif_neg e]
    change Nat.card (ULift (CSSAnchorSplit.KernelIndex (encoderAt A ev a i c (tw i))ᵀ ⊕ Empty)) =
      match shape A ev a i with | none => 1 | some b => (2^d i+1)-message d tw i b
    rw [h,Nat.card_ulift,Nat.card_sum,Nat.card_eq_fintype_card (α:=Empty),Fintype.card_empty,add_zero,
      Nat.card_eq_fintype_card,Fintype.card_fin,GJTensor.transpose_nullity _ (encoderAt_injective A ev a i c (tw i))]
    have hc := Fintype.card_congr (edgeChart A ev a i c)
    rw [Fintype.card_option,residue_card A i] at hc
    rw [hc,Fintype.card_fin,residue_card A i]
    simp only [message]

theorem dual_stalk_card (a : Q) : Nat.card (GJAnchorRetraction.Retained A ev a tw) =
    weight d tw true (shape A ev a) := by
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [local_dual_card A ev tw a i]
  cases shape A ev a i <;> rfl

abbrev RankFaces (j : ℤ) := {a : Q // (rank A ev a : ℤ)=j}
def maskGrade (m : Mask (Fin 4)) : ℤ := (directions m).card
abbrev RankMasks (j : ℤ) := {m : Mask (Fin 4) // maskGrade m=j}

def maskDecomposition (j : ℤ) : RankFaces A ev (n:=n) j ≃
    (Σ m : RankMasks j, FaceOf A ev (n:=n) m.val) where
  toFun q := ⟨⟨shape A ev q.val,q.property⟩,⟨q.val,rfl⟩⟩
  invFun m := ⟨m.2.val,by change maskGrade (shape A ev m.2.val)=j; rw [m.2.property,m.1.property]⟩
  left_inv q := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨m,h⟩,⟨a,ha⟩⟩
    change shape A ev a=m at ha
    subst m
    rfl

def primalLayer (j : ℤ) : CSSDegreeHomology.Layer (aGrade A ev (n:=n) tw) j ≃
    (Σ a : RankFaces A ev (n:=n) j, Fin 1 × S a.val) where
  toFun x := ⟨⟨x.val.1,x.property⟩,x.val.2⟩
  invFun x := ⟨⟨x.1.val,x.2⟩,x.1.property⟩
  left_inv := by rintro ⟨⟨a,x⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨a,h⟩,x⟩; rfl

def dualLayer (j : ℤ) : CSSDegreeHomology.Layer (bGrade A ev (n:=n) tw) j ≃
    (Σ a : RankFaces A ev (n:=n) (4-j), GJAnchorRetraction.Retained A ev a.val tw) where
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
  ∑ m : RankMasks j, Nat.card (FaceOf A ev (n:=n) m.val)*weight d tw dual m.val

theorem sum_by_mask (dual : Bool) (j : ℤ) :
    (∑ a : RankFaces A ev (n:=n) j, weight d tw dual (shape A ev a.val)) =
      shapeSum A ev (n:=n) tw dual j := by
  let F := maskDecomposition A ev (n:=n) j
  rw [← F.symm.sum_comp (fun a : RankFaces A ev (n:=n) j => weight d tw dual (shape A ev a.val))]
  unfold shapeSum
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  have e (a : FaceOf A ev (n:=n) m.val) : shape A ev (F.symm ⟨m,a⟩).val=m.val := a.property
  simp [e,nsmul_eq_mul,Nat.card_eq_fintype_card]

/-- Exact dimensions of the two actual indexed layers, grouped by face
shape. The dual degree is reversed on the physical chain index. -/
theorem primal_count (j : ℤ) :
    Nat.card (CSSDegreeHomology.Layer (aGrade A ev (n:=n) tw) j) =
      shapeSum A ev (n:=n) tw false j := by
  rw [Nat.card_congr (primalLayer A ev (n:=n) tw j),Nat.card_sigma]
  rw [← sum_by_mask A ev tw false j]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin 1),Fintype.card_fin,one_mul,primal_stalk_card A ev tw]

theorem dual_count (j : ℤ) :
    Nat.card (CSSDegreeHomology.Layer (bGrade A ev (n:=n) tw) j) =
      shapeSum A ev (n:=n) tw true (4-j) := by
  rw [Nat.card_congr (dualLayer A ev (n:=n) tw j),Nat.card_sigma]
  rw [← sum_by_mask A ev tw true (4-j)]
  apply Finset.sum_congr rfl
  intro a _
  exact dual_stalk_card A ev tw a.val

theorem starSize_pos (m : Mask (Fin 4)) : 0<starSize d m := by
  unfold starSize
  apply Finset.prod_pos
  intro i _
  cases h : m i <;> simp [h]

theorem normalized_counts (hn : 1 ≤ n) (dual : Bool) (j : ℤ) :
    (shapeSum A ev (n:=n) tw dual j : ℚ) =
      (Nat.card (Chamber A ev (n:=n)) : ℚ) *
        ∑ m : RankMasks j, (weight d tw dual m.val : ℚ)/starSize d m.val := by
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
end MemoryProofs.GJLayerCounts

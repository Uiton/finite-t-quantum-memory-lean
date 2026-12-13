import MemoryProofs.GJFlagDegree
import MemoryProofs.CSSMatrixSupport
import Mathlib.Data.Matrix.Rank

namespace MemoryProofs.GJFlagSupport
open Matrix NumberField CSSMatrixSupport CSSFlagContraction
open GJFaces GJRows GJFlagDegree GJCoefficients GJAnchoredFibers
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

section Upper
open GJFlagRetraction GJHorizontalFiber
variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (S : Table A ev n → Type*) (F : Type*) [Field F] [CharP F 2]
  [Fintype (Table A ev n)] [∀ q, Fintype (S q)]

attribute [local instance] GJFlagRetraction.coordsFintype GJFlagRetraction.coordsDecidableEq
  GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq

theorem upper_blocks (m : ℕ)
    (cube : ∀ q : Table A ev n, Nat.card (Coordinates A ev q (S q))≤m)
    (ret : ∀ q : Table A ev n, Nat.card (Fin 1 × S q)≤m) :
    let C := GJFlagRetraction.contraction A ev S F
    Bound C.d m ∧ Bound C.h m ∧ Bound C.i m ∧ Bound C.p m := by
  have cm (q : Table A ev n) : Fintype.card (Coordinates A ev q (S q))≤m := by
    rw [← Nat.card_eq_fintype_card]
    exact cube q
  have rm (q : Table A ev n) : Fintype.card (Fin 1 × S q)≤m := by
    rw [← Nat.card_eq_fintype_card]
    exact ret q
  refine ⟨block (fun q => Bound.of_card (atFace A ev q F (S q)).d (cm q) (cm q)),
    block (fun q => Bound.of_card (atFace A ev q F (S q)).h (cm q) (cm q)),
    block (fun q => Bound.of_card (atFace A ev q F (S q)).i (cm q) (rm q)),
    block (fun q => Bound.of_card (atFace A ev q F (S q)).p (rm q) (cm q))⟩

end Upper

section Quotient
variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

local notation "S" => GJVerticalMatrix.StalkIndex A ev (n:=n) tw
local notation "𝔽" => Coeff d
local notation "Q" => Table A ev n
local notation "XA" => GJFlagRetraction.Coords A ev S
local notation "XB" => GJVerticalRetraction.Space A ev (n:=n) tw
local notation "BA" => GJFlagRetraction.Retained A ev S
local notation "BB" => GJVerticalRetraction.Base A ev (n:=n) tw

attribute [local instance] GJFlagRetraction.coordsFintype GJFlagRetraction.coordsDecidableEq
  GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJAnchorTensor.upperFT GJAnchorTensor.tensorFiberFT
  GJAnchorRetraction.localRetainedFinite GJAnchorRetraction.localRetainedDecide

def axisCap (d tw : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  1+(GJStalk.degree (2^d i) (tw i) false+1)+(GJStalk.degree (2^d i) (tw i) true+1)+(2^d i+1)

def fiberCap (d tw : Fin 4 → ℕ) : ℕ := ∏ i, axisCap d tw i

def baseBound (d tw : Fin 4 → ℕ) : ℕ := 81*fiberCap d tw

def seriesBound (d tw : Fin 4 → ℕ) : ℕ :=
  ∑ j ∈ Finset.range 5, (baseBound d tw * baseBound d tw)^j

omit [Fintype Q] in
theorem stalk_card_le (q : Q) : Nat.card (S q)≤fiberCap d tw := by
  rw [Nat.card_eq_fintype_card,GJVerticalMatrix.local_card A ev tw]
  apply Finset.prod_le_prod'
  intro i _
  have eq := GJCoefficients.residue_card A i
  cases h : GJFaceGeometry.shape A ev q i with
  | none =>
    simp only [GJHorizontalFiber.faceDegree,h]
    unfold axisCap
    omega
  | some b =>
    simp only [GJHorizontalFiber.faceDegree,h,GJVertexStalk.Degree,eq]
    cases b <;> unfold axisCap <;> omega

include hn in
theorem anchor_card_le (a : Q) :
    Fintype.card (Fiber A ev S a)≤fiberCap d tw := by
  rw [← Nat.card_eq_fintype_card,actual_fiber_card A ev tw hn a]
  apply Finset.prod_le_prod'
  intro i _
  cases h : GJFaceGeometry.shape A ev a i with
  | none =>
    simp only [h]
    change (1:ℕ)≤axisCap d tw i
    unfold axisCap
    exact ((Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  | some b =>
    simp only [h,GJCoefficients.residue_card A i]
    change GJStalk.degree (2^d i) (tw i) b+1+(2^d i+1)≤axisCap d tw i
    cases b <;> unfold axisCap <;> omega

include hn in
theorem anchor_retained_card_le (a : Q) :
    Fintype.card (GJAnchorRetraction.Retained A ev a tw)≤fiberCap d tw := by
  let C := GJAnchorRetraction.onFiber A ev a hn tw
  have r := Matrix.rank_mul_le_right C.p C.i
  rw [C.retract,Matrix.rank_one] at r
  exact r.trans (C.i.rank_le_card_height.trans (anchor_card_le A ev hn tw a))

omit [Fintype Q] in
theorem upper_card_le (q : Q) :
    Nat.card (GJHorizontalFiber.Coordinates A ev q (S q))≤baseBound d tw := by
  have free : Fintype.card (GJFaceFlags.Free A ev q)≤4 := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : GJFaceFlags.Free A ev q → Fin 4) Subtype.val_injective)
  have cap : (3:ℕ)^Fintype.card (GJFaceFlags.Free A ev q)≤81 :=
    Nat.pow_le_pow_right (by decide) free
  have e : Nat.card (GJFaceFlags.Free A ev q → Option Bool) = (3:ℕ)^Fintype.card (GJFaceFlags.Free A ev q) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun]
    rfl
  rw [show GJHorizontalFiber.Coordinates A ev q (S q) =
    ((GJFaceFlags.Free A ev q → Option Bool) × S q) from rfl,Nat.card_prod,e]
  exact Nat.mul_le_mul cap (stalk_card_le A ev tw q)

omit [Fintype Q] in
theorem upper_retained_card_le (q : Q) : Nat.card (Fin 1 × S q)≤baseBound d tw := by
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin 1),Fintype.card_fin,one_mul]
  exact (stalk_card_le A ev tw q).trans (by unfold baseBound; omega)

theorem a_bounds :
    let C := aRetraction A ev (n:=n) tw
    let m := baseBound d tw
    Bound C.d m ∧ Bound C.h m ∧ Bound C.i m ∧ Bound C.p m :=
  upper_blocks A ev S 𝔽 _ (upper_card_le A ev tw) (upper_retained_card_le A ev tw)

theorem b_bounds :
    let C := bRetraction A ev hn tw
    let m := baseBound d tw
    Bound C.d m ∧ Bound C.h m ∧ Bound C.i m ∧ Bound C.p m := by
  have vm (a : Q) : Fintype.card (Fiber A ev S a)≤baseBound d tw :=
    (anchor_card_le A ev hn tw a).trans (by unfold baseBound; omega)
  have rm (a : Q) : Fintype.card (GJAnchorRetraction.Retained A ev a tw)≤baseBound d tw :=
    (anchor_retained_card_le A ev hn tw a).trans (by unfold baseBound; omega)
  let C (a : Q) := GJAnchorRetraction.onFiber A ev a hn tw
  exact ⟨block (fun a => Bound.of_card (C a).d (vm a) (vm a)),
    block (fun a => Bound.of_card (C a).h (vm a) (vm a)),
    block (fun a => Bound.of_card (C a).i (vm a) (rm a)),
    block (fun a => Bound.of_card (C a).p (rm a) (vm a))⟩

theorem perturbA_matches :
    (aPerturbation A ev (n:=n) tw).submatrix (changeChart A ev tw) (changeChart A ev tw) =
      (bRetraction A ev hn tw).d := by
  rw [bRetraction,GJVerticalRetraction.vContract_d A ev hn tw]
  ext x y
  simp only [aPerturbation,GJFlagRetraction.verticalChart,Matrix.submatrix_apply,
    changeChart,GJFlagTransfer.toUpper_flag,GJVerticalRetraction.QBoundary]

theorem perturbB_matches :
    (aRetraction A ev (n:=n) tw).d.submatrix (changeChart A ev tw) (changeChart A ev tw) =
      bPerturbation A ev tw := by
  rw [aRetraction,GJFlagRetraction.differential A ev S 𝔽]
  ext x y
  simp only [bPerturbation,GJVerticalRetraction.H,Matrix.submatrix_apply,
    changeChart,GJFlagTransfer.toUpper_flag]

include hn in
theorem perturbA_bound : Bound (aPerturbation A ev (n:=n) tw) (baseBound d tw) := by
  let e := changeChart A ev (n:=n) tw
  have b := (b_bounds A ev hn tw).1.submatrix e.symm.toEmbedding e.symm.toEmbedding
  rw [← perturbA_matches A ev hn tw] at b
  have E : ((aPerturbation A ev (n:=n) tw).submatrix e e).submatrix e.symm e.symm =
      aPerturbation A ev (n:=n) tw := by
    ext x y
    simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]
  change Bound (((aPerturbation A ev (n:=n) tw).submatrix e e).submatrix e.symm e.symm) _ at b
  rw [E] at b
  exact b

theorem perturbB_bound : Bound (bPerturbation A ev (n:=n) tw) (baseBound d tw) := by
  rw [← perturbB_matches A ev tw]
  exact (a_bounds A ev tw).1.submatrix (changeChart A ev tw).toEmbedding (changeChart A ev tw).toEmbedding

include hn in
theorem seriesA_bound : Bound (seriesA A ev (n:=n) tw) (seriesBound d tw) :=
  Bound.sum _ (fun j _ => ((perturbA_bound A ev hn tw).mul (a_bounds A ev tw).2.1).pow j)

theorem seriesB_bound : Bound (seriesB A ev hn tw) (seriesBound d tw) :=
  Bound.sum _ (fun j _ => ((perturbB_bound A ev tw).mul (b_bounds A ev hn tw).2.1).pow j)

/-- All four composites have row and column bounds uniform in the
congruence level. The bounds use only the fixed degrees and twists. -/
theorem transfer_support :
    let m := baseBound d tw
    let w := seriesBound d tw
    Bound (forward A ev hn tw) ((m*w)*m) ∧ Bound (backward A ev hn tw) ((m*w)*m) ∧
      Bound (homA A ev hn tw) ((m*w)*(m*w)*m) ∧ Bound (homB A ev hn tw) ((m*w)*(m*w)*m) := by
  let e := (changeChart A ev (n:=n) tw).toEmbedding
  let u := (Equiv.refl BA).toEmbedding
  obtain ⟨_,ah,ai,ap⟩ := a_bounds A ev (n:=n) tw
  obtain ⟨_,bh,bi,bp⟩ := b_bounds A ev hn tw
  have SA := seriesA_bound A ev hn tw
  have SB := seriesB_bound A ev hn tw
  exact ⟨(bp.mul SB).mul (ai.submatrix e u),((ap.mul SA).submatrix u e).mul bi,
    (((ap.mul SA).submatrix u e).mul (bh.mul SB)).mul (ai.submatrix e u),
    ((bp.mul SB).mul ((ah.mul SA).submatrix e e)).mul bi⟩

end Quotient
end
end MemoryProofs.GJFlagSupport

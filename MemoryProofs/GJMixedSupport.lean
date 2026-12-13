import MemoryProofs.GJMixedCounts
import MemoryProofs.GJFlagSupport

namespace MemoryProofs.GJMixedSupport
open Matrix NumberField CSSMatrixSupport CSSFlagContraction
open GJFaces GJRows GJMixedDegree GJCoefficients GJAnchoredFibers
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

section Quotient
variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

local notation "S" => GJMixedActual.StalkIndex A ev (n:=n) mode tw
local notation "𝔽" => Coeff d
local notation "Q" => Table A ev n
local notation "XA" => GJFlagRetraction.Coords A ev S
local notation "XB" => GJMixedVertical.Space A ev (n:=n) mode tw
local notation "BA" => GJFlagRetraction.Retained A ev S
local notation "BB" => GJMixedVertical.Base A ev (n:=n) mode tw

attribute [local instance] GJFlagRetraction.coordsFintype GJFlagRetraction.coordsDecidableEq
  GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJAnchorTensor.upperFT GJMixedTensor.tensorFiberFT
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide

def axisCap (d : Fin 4 → ℕ) (i : Fin 4) : ℕ := 2*(2^d i+1)

def fiberCap (d : Fin 4 → ℕ) : ℕ := ∏ i, axisCap d i

def baseBound (d : Fin 4 → ℕ) : ℕ := 81*fiberCap d

def seriesBound (d : Fin 4 → ℕ) : ℕ :=
  ∑ j ∈ Finset.range 5, (baseBound d * baseBound d)^j

private theorem endpoint_le (i : Fin 4) (c m : Bool) :
    GJMixedCounts.endpointDim d tw i c m ≤ 2^d i+1 := by
  have h := GJRateProfile.messages_le_length d tw i
  cases c <;> cases m <;> simp only [GJMixedCounts.endpointDim,Bool.false_eq_true,if_false,if_true] <;> omega

omit [Fintype Q] in
theorem stalk_card_le (q : Q) : Nat.card (S q)≤fiberCap d := by
  rw [GJMixedCounts.primal_stalk_card A ev mode tw]
  unfold GJMixedCounts.weight fiberCap
  apply Finset.prod_le_prod'
  intro i _
  cases h : GJFaceGeometry.shape A ev q i
  · exact Nat.succ_le_iff.mpr (by unfold axisCap; positivity)
  · exact (endpoint_le (d:=d) tw i _ _).trans (by unfold axisCap; omega)

attribute [local instance] GJAnchoredBlocks.neighborFinite GJMixedTensor.atFinite

omit [Fintype Q] in
theorem factor_card_le (a : Q) (i : Fin 4) :
    Nat.card (GJMixedTensor.At A ev a mode tw i)≤axisCap d i := by
  cases h : GJFaceGeometry.shape A ev a i with
  | none =>
    have h' := GJMixedCounts.local_dual_card A ev mode tw a i
    simp only [GJMixedLocal.localData,h,dif_pos] at h'
    change Nat.card (GJMixedTensor.At A ev a mode tw i)=1 at h'
    rw [h']
    exact Nat.succ_le_iff.mpr (by unfold axisCap; positivity)
  | some c =>
    rw [Nat.card_congr (GJMixedLocal.fromStandard A ev a mode tw i c h).symm,Nat.card_sum]
    have h₁ := Fintype.card_congr (GJAnchoredBlocks.edgeChart A ev a i c)
    rw [Fintype.card_option,residue_card A i] at h₁
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,h₁,GJMixedCounts.basis_card A tw]
    have le := endpoint_le (d:=d) tw i c (mode i)
    unfold axisCap
    omega

include hn in
omit [Fintype Q] in
theorem fiber_card_le (a : Q) : Nat.card (Fiber A ev S a)≤fiberCap d := by
  rw [Nat.card_congr (GJMixedTensor.chart A ev a hn mode tw),Nat.card_pi]
  exact Finset.prod_le_prod' (fun i _ => factor_card_le A ev mode tw a i)

include hn in
theorem anchor_card_le (a : Q) :
    Fintype.card (Fiber A ev S a)≤fiberCap d := by
  rw [← Nat.card_eq_fintype_card]
  exact fiber_card_le A ev hn mode tw a

include hn in
theorem anchor_retained_card_le (a : Q) :
    Fintype.card (GJMixedRetraction.Retained A ev a mode tw)≤fiberCap d := by
  let C := GJMixedRetraction.onFiber A ev a hn mode tw
  have r := Matrix.rank_mul_le_right C.p C.i
  rw [C.retract,Matrix.rank_one] at r
  exact r.trans (C.i.rank_le_card_height.trans (anchor_card_le A ev hn mode tw a))

omit [Fintype Q] in
theorem upper_card_le (q : Q) :
    Nat.card (GJHorizontalFiber.Coordinates A ev q (S q))≤baseBound d := by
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
  exact Nat.mul_le_mul cap (stalk_card_le A ev mode tw q)

omit [Fintype Q] in
theorem upper_retained_card_le (q : Q) : Nat.card (Fin 1 × S q)≤baseBound d := by
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin 1),Fintype.card_fin,one_mul]
  exact (stalk_card_le A ev mode tw q).trans (by unfold baseBound; omega)

theorem a_bounds :
    let C := aRetraction A ev (n:=n) mode tw
    let m := baseBound d
    Bound C.d m ∧ Bound C.h m ∧ Bound C.i m ∧ Bound C.p m :=
  GJFlagSupport.upper_blocks A ev S 𝔽 _ (upper_card_le A ev mode tw) (upper_retained_card_le A ev mode tw)

theorem b_bounds :
    let C := bRetraction A ev hn mode tw
    let m := baseBound d
    Bound C.d m ∧ Bound C.h m ∧ Bound C.i m ∧ Bound C.p m := by
  have vm (a : Q) : Fintype.card (Fiber A ev S a)≤baseBound d :=
    (anchor_card_le A ev hn mode tw a).trans (by unfold baseBound; omega)
  have rm (a : Q) : Fintype.card (GJMixedRetraction.Retained A ev a mode tw)≤baseBound d :=
    (anchor_retained_card_le A ev hn mode tw a).trans (by unfold baseBound; omega)
  let C (a : Q) := GJMixedRetraction.onFiber A ev a hn mode tw
  exact ⟨block (fun a => Bound.of_card (C a).d (vm a) (vm a)),
    block (fun a => Bound.of_card (C a).h (vm a) (vm a)),
    block (fun a => Bound.of_card (C a).i (vm a) (rm a)),
    block (fun a => Bound.of_card (C a).p (rm a) (vm a))⟩

theorem perturbA_matches :
    (aPerturbation A ev (n:=n) mode tw).submatrix (changeChart A ev mode tw) (changeChart A ev mode tw) =
      (bRetraction A ev hn mode tw).d := by
  rw [bRetraction,GJMixedVertical.vContract_d A ev hn mode tw]
  ext x y
  simp only [aPerturbation,GJFlagRetraction.verticalChart,Matrix.submatrix_apply,
    changeChart,GJMixedTransfer.toUpper_flag,GJMixedVertical.QBoundary]

theorem perturbB_matches :
    (aRetraction A ev (n:=n) mode tw).d.submatrix (changeChart A ev mode tw) (changeChart A ev mode tw) =
      bPerturbation A ev mode tw := by
  rw [aRetraction,GJFlagRetraction.differential A ev S 𝔽]
  ext x y
  simp only [bPerturbation,GJMixedVertical.H,Matrix.submatrix_apply,
    changeChart,GJMixedTransfer.toUpper_flag]

include hn in
theorem perturbA_bound : Bound (aPerturbation A ev (n:=n) mode tw) (baseBound d) := by
  let e := changeChart A ev (n:=n) mode tw
  have b := (b_bounds A ev hn mode tw).1.submatrix e.symm.toEmbedding e.symm.toEmbedding
  rw [← perturbA_matches A ev hn mode tw] at b
  have E : ((aPerturbation A ev (n:=n) mode tw).submatrix e e).submatrix e.symm e.symm =
      aPerturbation A ev (n:=n) mode tw := by
    ext x y
    simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]
  change Bound (((aPerturbation A ev (n:=n) mode tw).submatrix e e).submatrix e.symm e.symm) _ at b
  rw [E] at b
  exact b

theorem perturbB_bound : Bound (bPerturbation A ev (n:=n) mode tw) (baseBound d) := by
  rw [← perturbB_matches A ev mode tw]
  exact (a_bounds A ev mode tw).1.submatrix (changeChart A ev mode tw).toEmbedding (changeChart A ev mode tw).toEmbedding

include hn in
theorem seriesA_bound : Bound (seriesA A ev (n:=n) mode tw) (seriesBound d) :=
  Bound.sum _ (fun j _ => ((perturbA_bound A ev hn mode tw).mul (a_bounds A ev mode tw).2.1).pow j)

theorem seriesB_bound : Bound (seriesB A ev hn mode tw) (seriesBound d) :=
  Bound.sum _ (fun j _ => ((perturbB_bound A ev mode tw).mul (b_bounds A ev hn mode tw).2.1).pow j)

/-- All four composites have row and column bounds uniform in the
congruence level. The bounds use only the fixed degrees and twists. -/
theorem transfer_support :
    let m := baseBound d
    let w := seriesBound d
    Bound (forward A ev hn mode tw) ((m*w)*m) ∧ Bound (backward A ev hn mode tw) ((m*w)*m) ∧
      Bound (homA A ev hn mode tw) ((m*w)*(m*w)*m) ∧ Bound (homB A ev hn mode tw) ((m*w)*(m*w)*m) := by
  let e := (changeChart A ev (n:=n) mode tw).toEmbedding
  let u := (Equiv.refl BA).toEmbedding
  obtain ⟨_,ah,ai,ap⟩ := a_bounds A ev (n:=n) mode tw
  obtain ⟨_,bh,bi,bp⟩ := b_bounds A ev hn mode tw
  have SA := seriesA_bound A ev hn mode tw
  have SB := seriesB_bound A ev hn mode tw
  exact ⟨(bp.mul SB).mul (ai.submatrix e u),((ap.mul SA).submatrix u e).mul bi,
    (((ap.mul SA).submatrix u e).mul (bh.mul SB)).mul (ai.submatrix e u),
    ((bp.mul SB).mul ((ah.mul SA).submatrix e e)).mul bi⟩

/-- Both actual based boundary matrices have uniform row and column
bounds. Compression is by the indicated local inclusion and projection. -/
theorem boundary_support :
    let m := baseBound d
    Bound (GJMixedTransfer.physical A ev (n:=n) mode tw) (m*m*m) ∧
      Bound (GJMixedTransfer.dualMatrix A ev hn mode tw) (m*m*m) := by
  obtain ⟨_,_,ai,ap⟩ := a_bounds A ev (n:=n) mode tw
  obtain ⟨_,_,bi,bp⟩ := b_bounds A ev hn mode tw
  refine ⟨?_,(bp.mul (perturbB_bound A ev mode tw)).mul bi⟩
  rw [← GJMixedTransfer.physical_boundary A ev mode tw]
  exact (ap.mul (perturbA_bound A ev hn mode tw)).mul ai

end Quotient
end
end MemoryProofs.GJMixedSupport

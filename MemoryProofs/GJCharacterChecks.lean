import MemoryProofs.GJMeasuredCSS
import MemoryProofs.GJMixedSupport
import MemoryProofs.CSSCharacterRows

namespace MemoryProofs.GJCharacterChecks
open NumberField GJFaces GJCoefficients GJMixedCounts GJMixedActual GJPhysicalCylinder
open GJMeasuredCSS GJPhysicalCone CSSMatrixSupport CSSReadoutRows
open Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

universe u

variable {K : Type u} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide

local notation "Fbit" => Bit (d:=d)
local notation "𝔹" => ZMod 2
local notation "aI" => AI A ev (n:=n) mode tw
local notation "bI" => BI A ev (n:=n) mode tw
local notation "Q" => LayerAt A ev (n:=n) mode tw
local notation "P" => P2 A ev (n:=n) mode tw × Fbit

/-- Dependent labels preserve the summand as well as the base face. -/
structure Tagged (C : Type u) where
  Tag : Type u
  coord : Tag → Type u
  pack : (Σ t, coord t) ≃ C

def Tagged.sum {C D : Type u} (a : Tagged C) (b : Tagged D) : Tagged (C ⊕ D) where
  Tag := a.Tag ⊕ b.Tag
  coord := Sum.elim a.coord b.coord
  pack := (Equiv.sumSigmaDistrib _).trans (Equiv.sumCongr a.pack b.pack)

def Tagged.bits {C : Type u} (a : Tagged C) (L : Type) : Tagged (C × L) where
  Tag := a.Tag
  coord := fun t => a.coord t × L
  pack := (Equiv.sigmaProdDistrib _ _).symm.trans (Equiv.prodCongr a.pack (Equiv.refl _))

def aTags (j : ℤ) : Tagged (aI j) where
  Tag := GJLayerCounts.RankFaces A ev (n:=n) j
  coord := fun a => ULift.{u} (Fin 1 × StalkIndex A ev mode tw a.val)
  pack := (Equiv.sigmaCongrRight (fun _ => Equiv.ulift)).trans (primalLayer A ev (n:=n) mode tw j).symm

def bTags (j : ℤ) : Tagged (bI j) where
  Tag := GJLayerCounts.RankFaces A ev (n:=n) (4-j)
  coord := fun a => GJMixedRetraction.Retained A ev a.val mode tw
  pack := (dualLayer A ev mode tw j).symm

def coneTags (j : ℤ) : Tagged (Q j) :=
  let s := (bTags A ev (n:=n) mode tw j).sum (aTags A ev (n:=n) mode tw (j-1))
  ⟨s.Tag,s.coord,s.pack.trans (layerEquiv A ev mode tw j).symm⟩

abbrev zField := (bTags A ev (n:=n) mode tw 1).sum (aTags A ev (n:=n) mode tw 1)
abbrev xField := (aTags A ev (n:=n) mode tw 3).sum
  ((coneTags A ev (n:=n) mode tw 3).sum (coneTags A ev (n:=n) mode tw 5))

abbrev zTags := (zField A ev (n:=n) mode tw).bits Fbit
abbrev xTags := (xField A ev (n:=n) mode tw).bits Fbit

local notation "ZT" => (zTags A ev (n:=n) mode tw)
local notation "XT" => (xTags A ev (n:=n) mode tw)

instance rankFaceFinite (j : ℤ) : Fintype (GJLayerCounts.RankFaces A ev (n:=n) j) :=
  inferInstanceAs (Fintype {a : Table A ev n // (GJFaceGeometry.rank A ev a : ℤ)=j})

private instance sumTagFinite {C D : Type u} (a : Tagged C) (b : Tagged D)
    [Fintype a.Tag] [Fintype b.Tag] : Fintype (a.sum b).Tag :=
  inferInstanceAs (Fintype (a.Tag ⊕ b.Tag))

private instance sumCoordFinite {C D : Type u} (a : Tagged C) (b : Tagged D)
    [∀ t, Fintype (a.coord t)] [∀ t, Fintype (b.coord t)] (t : (a.sum b).Tag) :
    Fintype ((a.sum b).coord t) :=
  match t with | .inl t => inferInstanceAs (Fintype (a.coord t)) | .inr t => inferInstanceAs (Fintype (b.coord t))

instance zTagFinite : Fintype (ZT).Tag := by
  change Fintype (GJLayerCounts.RankFaces A ev (n:=n) 3 ⊕ GJLayerCounts.RankFaces A ev (n:=n) 1)
  infer_instance

instance xTagFinite : Fintype (XT).Tag := by
  change Fintype (GJLayerCounts.RankFaces A ev (n:=n) 3 ⊕
    ((GJLayerCounts.RankFaces A ev (n:=n) 1 ⊕ GJLayerCounts.RankFaces A ev (n:=n) 2) ⊕
     (GJLayerCounts.RankFaces A ev (n:=n) (-1) ⊕ GJLayerCounts.RankFaces A ev (n:=n) 4)))
  infer_instance

local instance aCoordFinite (j : ℤ) (t : (aTags A ev (n:=n) mode tw j).Tag) :
    Fintype ((aTags A ev (n:=n) mode tw j).coord t) :=
  inferInstanceAs (Fintype (ULift.{u} (Fin 1 × StalkIndex A ev mode tw t.val)))

local instance bCoordFinite (j : ℤ) (t : (bTags A ev (n:=n) mode tw j).Tag) :
    Fintype ((bTags A ev (n:=n) mode tw j).coord t) :=
  inferInstanceAs (Fintype (GJMixedRetraction.Retained A ev t.val mode tw))

local instance coneCoordFinite (j : ℤ) (t : (coneTags A ev (n:=n) mode tw j).Tag) :
    Fintype ((coneTags A ev (n:=n) mode tw j).coord t) :=
  sumCoordFinite (bTags A ev (n:=n) mode tw j) (aTags A ev (n:=n) mode tw (j-1)) t

instance zCoordFinite (t : (ZT).Tag) : Fintype ((ZT).coord t) := by
  change Fintype ((zField A ev mode tw).coord t × Fbit)
  letI := sumCoordFinite (bTags A ev (n:=n) mode tw 1) (aTags A ev (n:=n) mode tw 1) t
  infer_instance

instance xCoordFinite (t : (XT).Tag) : Fintype ((XT).coord t) := by
  change Fintype ((xField A ev mode tw).coord t × Fbit)
  letI : ∀ t, Fintype (((coneTags A ev (n:=n) mode tw 3).sum (coneTags A ev (n:=n) mode tw 5)).coord t) :=
    sumCoordFinite _ _
  letI := sumCoordFinite (aTags A ev (n:=n) mode tw 3)
    ((coneTags A ev (n:=n) mode tw 3).sum (coneTags A ev (n:=n) mode tw 5)) t
  infer_instance

def width (d : Fin 4 → ℕ) : ℕ := GJMixedSupport.baseBound d * commonDegree d

omit [Fintype (Table A ev n)] in
private theorem a_size (j : ℤ) (a : (aTags A ev (n:=n) mode tw j).Tag) :
    Fintype.card ((aTags A ev (n:=n) mode tw j).coord a)≤GJMixedSupport.baseBound d := by
  change Fintype.card (ULift.{u} (Fin 1 × StalkIndex A ev mode tw a.val))≤_
  rw [Fintype.card_ulift,← Nat.card_eq_fintype_card]
  exact GJMixedSupport.upper_retained_card_le A ev mode tw a.val

include hn in
private theorem b_size (j : ℤ) (a : (bTags A ev (n:=n) mode tw j).Tag) :
    Fintype.card ((bTags A ev (n:=n) mode tw j).coord a)≤GJMixedSupport.baseBound d :=
  (GJMixedSupport.anchor_retained_card_le A ev hn mode tw a.val).trans (by unfold GJMixedSupport.baseBound; omega)

include hn in
theorem z_width (t : (ZT).Tag) : Fintype.card ((ZT).coord t)≤width d := by
  cases t with
  | inl t =>
    change Fintype.card (((bTags A ev (n:=n) mode tw 1).coord t) × Fbit)≤_
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (b_size A ev hn mode tw 1 t)
  | inr t =>
    change Fintype.card (((aTags A ev (n:=n) mode tw 1).coord t) × Fbit)≤_
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (a_size A ev mode tw 1 t)

include hn in
theorem x_width (t : (XT).Tag) : Fintype.card ((XT).coord t)≤width d := by
  rcases t with a|((b|c)|(e|f))
  · change Fintype.card ((aTags A ev (n:=n) mode tw 3).coord a × Fbit)≤_
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (a_size A ev mode tw 3 a)
  · change Fintype.card ((bTags A ev (n:=n) mode tw 3).coord b × Fbit)≤_
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (b_size A ev hn mode tw 3 b)
  · change Fintype.card ((aTags A ev (n:=n) mode tw 2).coord c × Fbit)≤_
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (a_size A ev mode tw 2 c)
  · change Fintype.card ((bTags A ev (n:=n) mode tw 5).coord e × Fbit)≤_
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (b_size A ev hn mode tw 5 e)
  · change Fintype.card ((aTags A ev (n:=n) mode tw 4).coord f × Fbit)≤_
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (a_size A ev mode tw 4 f)

def taggedZ : Matrix (Sigma (ZT).coord) P 𝔹 := (measuredZ A ev hn mode tw).submatrix (ZT).pack id
def taggedX : Matrix (Sigma (XT).coord) P 𝔹 := (measuredX A ev hn mode tw).submatrix (XT).pack id

def ZChecks := CSSCharacterRows.rows (ZT).coord (width d) (taggedZ A ev hn mode tw)
def XChecks := CSSCharacterRows.rows (XT).coord (width d) (taggedX A ev hn mode tw)

private theorem pack_kernel {C : Type u} [Fintype C] (a : Tagged C)
    (M : Matrix C P 𝔹) (v : P → 𝔹) :
    M.submatrix a.pack id *ᵥ v=0 ↔ M *ᵥ v=0 := by
  have e := submatrix_mulVec_equiv M v a.pack (Equiv.refl P)
  rw [show M.submatrix a.pack id *ᵥ v=(M *ᵥ v) ∘ a.pack by
    simpa only [Equiv.refl_symm,Equiv.refl_apply,Function.comp_id] using e]
  constructor
  · intro h
    funext i
    obtain ⟨t,rfl⟩ := a.pack.surjective i
    exact congrFun h t
  · intro h
    rw [h]
    rfl

theorem x_kernel (v : P → 𝔹) :
    measuredX A ev hn mode tw *ᵥ v=0 ↔ XChecks A ev hn mode tw *ᵥ v=0 :=
  (pack_kernel A ev mode tw XT _ v).symm.trans
    (CSSCharacterRows.same_kernel (XT).coord _ _ v).symm

theorem z_kernel (v : P → 𝔹) :
    measuredZ A ev hn mode tw *ᵥ v=0 ↔ ZChecks A ev hn mode tw *ᵥ v=0 :=
  (pack_kernel A ev mode tw ZT _ v).symm.trans
    (CSSCharacterRows.same_kernel (ZT).coord _ _ v).symm

theorem orthogonal : ZChecks A ev hn mode tw*(XChecks A ev hn mode tw)ᵀ=0 :=
  CSSReadoutRows.orthogonal _ _ _ _ (x_kernel A ev hn mode tw) (z_kernel A ev hn mode tw)
    (GJMeasuredCSS.orthogonal A ev hn mode tw)

theorem dimension :
    Fintype.card P-(XChecks A ev hn mode tw).rank-(ZChecks A ev hn mode tw).rank=
      logicalDimension A ev hn mode tw := by
  rw [← rank_preserved _ _ (x_kernel A ev hn mode tw),← rank_preserved _ _ (z_kernel A ev hn mode tw),
    measured_dimension A ev hn mode tw]

end
end MemoryProofs.GJCharacterChecks

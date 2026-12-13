import MemoryProofs.GJMeasuredCSS
import MemoryProofs.GJMixedSupport
import MemoryProofs.CSSBlockSupport

namespace MemoryProofs.GJPhysicalSupport
open NumberField GJFaces GJCoefficients GJMixedDegree GJMixedHomology CSSDegreeHomology
open GJPhysicalCylinder GJPhysicalCone CSSMatrixSupport CSSBlockSupport
open Matrix LinearMap
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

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
local notation "Q" => LayerAt A ev (n:=n) mode tw
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "S₂" => GJPhysicalUpward.Split A ev (n:=n) mode tw 2
local notation "aG" => aGrade A ev (n:=n) mode tw
local notation "bG" => bGrade A ev (n:=n) mode tw
local notation "aD" => GJMixedTransfer.physical A ev (n:=n) mode tw
local notation "bD" => GJMixedTransfer.dualMatrix A ev hn mode tw
local notation "qG" => GJPhysicalCone.grade A ev (n:=n) mode tw

def mapCap (d : Fin 4 → ℕ) : ℕ :=
  let m := GJMixedSupport.baseBound d
  let s := GJMixedSupport.seriesBound d
  1+m*m*m+(m*s)*m+(m*s)*(m*s)*m

theorem source_bounds :
    Bound aD (mapCap d) ∧ Bound bD (mapCap d) ∧
      Bound (forward A ev hn mode tw) (mapCap d) ∧ Bound (backward A ev hn mode tw) (mapCap d) ∧
      Bound (homA A ev hn mode tw) (mapCap d) ∧ Bound (homB A ev hn mode tw) (mapCap d) := by
  obtain ⟨a,b⟩ := GJMixedSupport.boundary_support A ev hn mode tw
  obtain ⟨f,g,h,k⟩ := GJMixedSupport.transfer_support A ev hn mode tw
  simp only [mapCap]
  exact ⟨a.mono (by omega),b.mono (by omega),f.mono (by omega),g.mono (by omega),h.mono (by omega),k.mono (by omega)⟩

theorem slice_bound {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y 𝔽) {m : ℕ}
    (h : Bound M m) (rx : X → ℤ) (ry : Y → ℤ) (i j : ℤ) :
    Bound (slice M rx ry i j) m :=
  h.submatrix ⟨Subtype.val,Subtype.val_injective⟩ ⟨Subtype.val,Subtype.val_injective⟩

theorem transpose_bound {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y 𝔽) {m : ℕ}
    (h : Bound M m) : Bound Mᵀ m :=
  ⟨h.col,by rw [Matrix.transpose_transpose]; exact h.row⟩

theorem cone_q_support : Bound (q A ev hn mode tw) (3*mapCap d) := by
  obtain ⟨a,b,f,_,_,_⟩ := source_bounds A ev hn mode tw
  exact (blocks b f Bound.zero a).mono (by omega)

theorem cone_H_support : Bound (H A ev hn mode tw) (54*(mapCap d)^3) := by
  obtain ⟨_,_,_,g,h,k⟩ := source_bounds A ev hn mode tw
  have qBound := cone_q_support A ev hn mode tw
  have R : Bound (CSSPhysicalCone.raw (backward A ev hn mode tw) (homA A ev hn mode tw)
      (homB A ev hn mode tw)) (3*mapCap d) := (blocks k Bound.zero g h).mono (by omega)
  exact (R.mul ((qBound.mul R).add (R.mul qBound))).mono (by ring_nf; rfl)

def deltaM (j : ℤ) : Matrix (Q (j+1)) (Q j) 𝔽 :=
  CSSPhysicalCone.delta qG (q A ev hn mode tw) j

def fillingM (j : ℤ) : Matrix (Q j) (Q (j+1)) 𝔽 :=
  CSSPhysicalCone.filling qG (H A ev hn mode tw) j

theorem delta_support (j : ℤ) : Bound (deltaM A ev hn mode tw j) (3*mapCap d) :=
  slice_bound _ (transpose_bound _ (cone_q_support A ev hn mode tw)) _ _ _ _

theorem filling_support (j : ℤ) : Bound (fillingM A ev hn mode tw j) (54*(mapCap d)^3) :=
  slice_bound _ (transpose_bound _ (cone_H_support A ev hn mode tw)) _ _ _ _

/-- The field matrix of the downward measurement in the actual
four tagged groups of the physical middle space. -/
def minusMatrix : Matrix (GJPhysicalDownward.ReadoutIndex A ev (n:=n) mode tw) p₂ 𝔽 :=
  let a := slice aD aG aG 1 2
  let b := slice bD bG bG 1 2
  let f := slice (forward A ev hn mode tw) bG aG 2 2
  fromBlocks (b*f) (fromCols b (fromCols 0 0)) a (fromCols 0 (fromCols 1 0))

theorem minus_matrix :
    GJPhysicalDownward.readout A ev hn mode tw=minusMatrix A ev hn mode tw := by
  apply Matrix.toLin'.injective
  rw [GJPhysicalDownward.readout,Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr ∘ Sum.inl
  let t := x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let f := transfer2 A ev hn mode tw
  let u := physicalWindow A ev hn mode tw 2
  let v := dualWindow A ev hn mode tw 2
  change Sum.elim (v.down (b+f.mid a)) (Add.add (α:=aI 1 → 𝔽) (u.down a) t)=minusMatrix A ev hn mode tw *ᵥ x
  unfold minusMatrix
  simp only [fromBlocks_mulVec,cols_action,zero_mulVec,one_mulVec,add_zero,zero_add,
    ← mulVec_mulVec,Matrix.mulVec_add]
  rw [map_add,add_comm (v.down b)]
  rfl

theorem minus_support : Bound (minusMatrix A ev hn mode tw) ((mapCap d)^2+2*mapCap d+1) := by
  obtain ⟨a,b,f,_,_,_⟩ := source_bounds A ev hn mode tw
  have a' := slice_bound _ a aG aG 1 2
  have b' := slice_bound _ b bG bG 1 2
  have f' := slice_bound _ f bG aG 2 2
  exact (blocks (b'.mul f') (cols b' (cols Bound.zero Bound.zero)) a'
    (cols Bound.zero (cols Bound.one Bound.zero))).mono (by ring_nf; rfl)

local notation "Tail" => bI 2 ⊕ (aI 1 ⊕ Disk A ev (n:=n) mode tw)

def shearMatrix : Matrix p₂ p₂ 𝔽 := by
  letI : DecidableEq Tail := Classical.decEq _
  let g := slice (backward A ev hn mode tw) aG bG 2 2
  let h := slice (homA A ev hn mode tw) aG aG 2 1
  exact fromBlocks 1 (fromCols g (fromCols h 0)) 0 1

theorem shear_support : Bound (shearMatrix A ev hn mode tw) (2+2*mapCap d) := by
  obtain ⟨_,_,_,g,h,_⟩ := source_bounds A ev hn mode tw
  letI : DecidableEq Tail := Classical.decEq _
  have lo : Bound (1 : Matrix Tail Tail 𝔽) 1 :=
    Bound.one
  have hi : Bound (1 : Matrix (aI 2) (aI 2) 𝔽) 1 := Bound.one
  have e := blocks hi (cols (slice_bound _ g aG bG 2 2)
    (cols (slice_bound _ h aG aG 2 1) (Bound.zero (Y:=Disk A ev (n:=n) mode tw))))
    Bound.zero lo
  refine Bound.mono (M:=shearMatrix A ev hn mode tw) e ?_
  omega

def toPhysical : Matrix p₂ S₂ 𝔽 :=
  let e : S₂ ≃ p₂ := GJPhysicalUpward.tag A ev (n:=n) mode tw 2
  shearMatrix A ev hn mode tw * perm (F:=𝔽) e.symm

theorem toPhysical_support : Bound (toPhysical A ev hn mode tw) (2+2*mapCap d) := by
  unfold toPhysical
  simpa only [mul_one] using (shear_support A ev hn mode tw).mul
    (perm_support (F:=𝔽) (show S₂ ≃ p₂ from GJPhysicalUpward.tag A ev (n:=n) mode tw 2).symm)

theorem toPhysical_matrix :
    LinearMap.toMatrix' (GJPhysicalUpward.into2 A ev hn mode tw).symm.toLinearMap=
      toPhysical A ev hn mode tw := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change (GJPhysicalUpward.into2 A ev hn mode tw).symm x=toPhysical A ev hn mode tw *ᵥ x
  unfold toPhysical
  rw [← mulVec_mulVec,perm_action]
  let y := x ∘ (GJPhysicalUpward.tag A ev (n:=n) mode tw 2).symm
  change (coords2 A ev mode tw).symm
    (CSSPhysicalCylinder.aShear (reverse2 A ev hn mode tw).mid (hSlice A ev hn mode tw 1)
      (coords2 A ev mode tw y)) = shearMatrix A ev hn mode tw *ᵥ y
  unfold shearMatrix
  simp only [fromBlocks_mulVec,cols_action,zero_mulVec,one_mulVec,add_zero,zero_add,← add_assoc]
  let a : aI 2 → 𝔽 := y ∘ Sum.inl
  let b : bI 2 → 𝔽 := y ∘ Sum.inr ∘ Sum.inl
  let t : aI 1 → 𝔽 := y ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let e : Disk A ev (n:=n) mode tw → 𝔽 := y ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
  have sh := CSSPhysicalCylinder.aShear_apply (reverse2 A ev hn mode tw).mid (hSlice A ev hn mode tw 1) a b t e
  rw [show coords2 A ev (n:=n) mode tw y=(a,b,t,e) from rfl]
  refine (congrArg (coords2 A ev mode tw).symm sh).trans ?_
  funext i
  rcases i with i|i
  · rfl
  · rcases i with i|(i|i) <;> rfl

def coreUp : Matrix (aI 3) (aI 2) 𝔽 := (slice aD aG aG 2 3)ᵀ

def residualDisk : Matrix (Q 3) (Q 4) 𝔽 :=
  let w : Matrix (Q 3) (Q 4) 𝔽 := fillingM A ev hn mode tw 3
  w * (1+fillingM A ev hn mode tw 4*deltaM A ev hn mode tw 4)

def plusSplit : Matrix (GJMeasuredCSS.UpperIndex A ev (n:=n) mode tw) S₂ 𝔽 :=
  fromBlocks (coreUp A ev mode tw) 0 0
    (fromBlocks (deltaM A ev hn mode tw 2) (residualDisk A ev hn mode tw) 0 (deltaM A ev hn mode tw 4))

def plusMatrix : Matrix (GJMeasuredCSS.UpperIndex A ev (n:=n) mode tw) p₂ 𝔽 :=
  plusSplit A ev hn mode tw * (toPhysical A ev hn mode tw)ᵀ

def splitCap (d : Fin 4 → ℕ) : ℕ :=
  mapCap d+3*mapCap d+54*(mapCap d)^3*(1+54*(mapCap d)^3*(3*mapCap d))+3*mapCap d

theorem plus_split_support : Bound (plusSplit A ev hn mode tw) (splitCap d) := by
  obtain ⟨a,_,_,_,_,_⟩ := source_bounds A ev hn mode tw
  have ac := transpose_bound _ (slice_bound _ a aG aG 2 3)
  have d₂ := delta_support A ev hn mode tw 2
  have d₄ := delta_support A ev hn mode tw 4
  have w₃ := filling_support A ev hn mode tw 3
  have w₄ := filling_support A ev hn mode tw 4
  have W : Bound (fillingM A ev hn mode tw 3 : Matrix (Q 3) (Q 4) 𝔽) (54*(mapCap d)^3) := w₃
  exact Bound.mono (M:=plusSplit A ev hn mode tw)
    (blocks ac Bound.zero Bound.zero (blocks d₂ (W.mul (Bound.one.add (w₄.mul d₄))) Bound.zero d₄))
    (by unfold splitCap; omega)

theorem plus_support : Bound (plusMatrix A ev hn mode tw) (splitCap d*(2+2*mapCap d)) :=
  (plus_split_support A ev hn mode tw).mul (transpose_bound _ (toPhysical_support A ev hn mode tw))

theorem plus_action (x : p₂ → 𝔽) :
    plusMatrix A ev hn mode tw *ᵥ x =
      (GJMeasuredCSS.upperTags A ev mode tw).symm (GJPhysicalUpward.readout A ev hn mode tw x) := by
  unfold plusMatrix GJPhysicalUpward.readout
  rw [← mulVec_mulVec]
  have eq : (toPhysical A ev hn mode tw)ᵀ *ᵥ x=GJPhysicalUpward.covectorCoordinates A ev hn mode tw x := by
    rw [GJPhysicalUpward.covectorCoordinates,toPhysical_matrix,Matrix.toLin'_apply',Matrix.mulVecLin_apply]
  rw [eq]
  let z := GJPhysicalUpward.covectorCoordinates A ev hn mode tw x
  unfold plusSplit residualDisk
  change _ = (GJMeasuredCSS.upperTags A ev mode tw).symm
    (splitReadout A ev hn mode tw (GJPhysicalUpward.productTags A ev mode tw 2 z))
  simp only [fromBlocks_mulVec,zero_mulVec,add_zero,zero_add,← mulVec_mulVec,
    Matrix.add_mulVec,Matrix.one_mulVec]
  rfl

theorem measured_X_matrix :
    GJMeasuredCSS.measuredX A ev hn mode tw =
      CSSQuotientChecks.binary (CSSTraceBinary.dual (basis A)) (plusMatrix A ev hn mode tw) := by
  apply Matrix.toLin'.injective
  rw [GJMeasuredCSS.measuredX,Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  let e := CSSTraceBinary.encode (CSSTraceBinary.dual (basis A)) p₂
  let c := e.symm v
  have h := CSSTraceBinary.encode_mulVec (CSSTraceBinary.dual (basis A)) (plusMatrix A ev hn mode tw) c
  rw [show e c=v from e.apply_symm_apply v] at h
  rw [plus_action A ev hn mode tw] at h
  exact h.symm

theorem measured_Z_matrix :
    GJMeasuredCSS.measuredZ A ev hn mode tw =
      CSSQuotientChecks.binary (basis A) (minusMatrix A ev hn mode tw) := by
  unfold GJMeasuredCSS.measuredZ GJPhysicalDownward.ZRows
  rw [minus_matrix]

theorem binary_support {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y 𝔽) {m : ℕ} (h : Bound M m)
    (b : Basis (Bit (d:=d)) 𝔹 𝔽) :
    Bound (CSSQuotientChecks.binary b M) (m*commonDegree d) := by
  refine ⟨?_,?_⟩
  · intro r
    have sub : rowSet (CSSQuotientChecks.binary b M) r ⊆ (rowSet M r.1) ×ˢ Finset.univ := by
      intro i hi
      refine Finset.mem_product.mpr ⟨(mem_rowSet _ _ _).mpr ?_,Finset.mem_univ _⟩
      intro z
      exact (mem_rowSet _ _ _).mp hi (by simp [CSSQuotientChecks.binary,z])
    refine (Finset.card_le_card sub).trans ?_
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (h.row r.1)
  · intro r
    have sub : rowSet (CSSQuotientChecks.binary b M)ᵀ r ⊆ (rowSet Mᵀ r.1) ×ˢ Finset.univ := by
      intro i hi
      refine Finset.mem_product.mpr ⟨(mem_rowSet _ _ _).mpr ?_,Finset.mem_univ _⟩
      intro z
      exact (mem_rowSet _ _ _).mp hi (by simp [CSSQuotientChecks.binary,show M i.1 r.1=0 from z])
    refine (Finset.card_le_card sub).trans ?_
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (h.col r.1)

theorem measured_X_support :
    Bound (GJMeasuredCSS.measuredX A ev hn mode tw) (splitCap d*(2+2*mapCap d)*commonDegree d) := by
  rw [measured_X_matrix]
  exact binary_support _ (plus_support A ev hn mode tw) _

theorem measured_Z_support :
    Bound (GJMeasuredCSS.measuredZ A ev hn mode tw) (((mapCap d)^2+2*mapCap d+1)*commonDegree d) := by
  rw [measured_Z_matrix]
  exact binary_support _ (minus_support A ev hn mode tw) _

end
end MemoryProofs.GJPhysicalSupport

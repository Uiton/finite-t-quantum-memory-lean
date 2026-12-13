import MemoryProofs.GJPhysicalCone
import MemoryProofs.CSSReadoutRows

namespace MemoryProofs.GJPhysicalUpward
open NumberField GJFaces GJCoefficients GJMixedDegree GJMixedHomology CSSDegreeHomology
open GJPhysicalCylinder GJPhysicalCone
open Matrix LinearMap
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔽" => Coeff d
local notation "𝔹" => ZMod 2
local notation "aI" => AI A ev (n:=n) mode tw
local notation "bI" => BI A ev (n:=n) mode tw
local notation "Q" => LayerAt A ev (n:=n) mode tw
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "p₃" => P3 A ev (n:=n) mode tw
local notation "aG" => aGrade A ev (n:=n) mode tw
local notation "aD" => GJMixedTransfer.physical A ev (n:=n) mode tw
local notation "qG" => GJPhysicalCone.grade A ev (n:=n) mode tw

abbrev Split (j : ℤ) := aI j ⊕ (Q j ⊕ Q 4)
local notation "S" => Split A ev (n:=n) mode tw

def tag (j : ℤ) : S j ≃ aI j ⊕ (bI j ⊕ (aI (j-1) ⊕ Disk A ev (n:=n) mode tw)) :=
  Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (layerEquiv A ev (n:=n) mode tw j)
    (layerEquiv A ev (n:=n) mode tw 4)).trans (Equiv.sumAssoc _ _ _))

def view2 := (LinearEquiv.funCongrLeft 𝔽 𝔽 (tag A ev (n:=n) mode tw 2).symm).trans (coords2 A ev (n:=n) mode tw)
def view3 := (LinearEquiv.funCongrLeft 𝔽 𝔽 (tag A ev (n:=n) mode tw 3).symm).trans (coords3 A ev (n:=n) mode tw)

def into2 := (coords2 A ev (n:=n) mode tw).trans
  ((CSSPhysicalCylinder.aShear (reverse2 A ev hn mode tw).mid (hSlice A ev hn mode tw 1)).trans
    (view2 A ev (n:=n) mode tw).symm)

def into3 := (coords3 A ev (n:=n) mode tw).trans
  ((CSSPhysicalCylinder.aShear (reverse2 A ev hn mode tw).plus (hSlice A ev hn mode tw 2)).trans
    (view3 A ev (n:=n) mode tw).symm)

/-- The split three-to-two boundary in the A, cone and disk coordinates. -/
def splitD3 : Matrix (S 2) (S 3) 𝔽 :=
  fromBlocks (slice aD aG aG 2 3) 0 0
    (fromBlocks (slice (q A ev hn mode tw) qG qG 2 3) 0 0 1)

theorem split_action (a : aI 3 → 𝔽) (b : bI 3 → 𝔽) (t : aI 2 → 𝔽)
    (e : Disk A ev (n:=n) mode tw → 𝔽) :
    splitD3 A ev hn mode tw *ᵥ (view3 A ev (n:=n) mode tw).symm (a,b,t,e) =
      (view2 A ev (n:=n) mode tw).symm ((physicalWindow A ev hn mode tw 2).up a,
        (dualWindow A ev hn mode tw 2).up b+(transfer2 A ev hn mode tw).mid t,
        (physicalWindow A ev hn mode tw 2).down t,e) := by
  let c : bI 3 ⊕ aI 2 → 𝔽 := Sum.elim b t
  have u := congrArg (fun M : Matrix (bI 2 ⊕ aI 1) (bI 3 ⊕ aI 2) 𝔽 => M *ᵥ c)
    (cone_blocks A ev hn mode tw 2)
  dsimp only at u
  have reindex := submatrix_mulVec_equiv (slice (q A ev hn mode tw) qG qG 2 3) c
    (layerEquiv A ev (n:=n) mode tw 2).symm (layerEquiv A ev (n:=n) mode tw 3).symm
  have u' := reindex.symm.trans u
  rw [fromBlocks_mulVec] at u'
  have e' (x : Q 2) := congrFun u' (layerEquiv A ev (n:=n) mode tw 2 x)
  simp only [Equiv.symm_symm,Function.comp_apply,Equiv.symm_apply_apply,zero_mulVec,zero_add] at e'
  unfold splitD3
  simp only [fromBlocks_mulVec,zero_mulVec,add_zero,zero_add,one_mulVec]
  funext i
  rcases i with j|j
  · rfl
  · rcases j with j|j
    · have src : ((view3 A ev (n:=n) mode tw).symm (a,b,t,e) ∘ Sum.inr) ∘ Sum.inl =
          c ∘ layerEquiv A ev mode tw 3 := by
        funext y
        rcases y with ⟨y,hy⟩
        cases y <;> rfl
      simp only [Sum.elim_inr,Sum.elim_inl,Function.comp_apply]
      calc
        _ = (slice (q A ev hn mode tw) qG qG 2 3 *ᵥ (c ∘ layerEquiv A ev mode tw 3)) j :=
          congrArg (fun v => (slice (q A ev hn mode tw) qG qG 2 3 *ᵥ v) j) src
        _ = _ := (e' j).trans (by
          rcases j with ⟨j,hj⟩
          cases j <;> rfl)
    · rfl

theorem up_conjugation (v : p₃ → 𝔽) :
    into2 A ev hn mode tw (D3 A ev hn mode tw *ᵥ v) =
      splitD3 A ev hn mode tw *ᵥ into3 A ev hn mode tw v := by
  obtain ⟨⟨a,b,t,e⟩,rfl⟩ := (coords3 A ev (n:=n) mode tw).symm.surjective v
  have eq : coords2 A ev (n:=n) mode tw
      (D3 A ev hn mode tw *ᵥ (coords3 A ev (n:=n) mode tw).symm (a,b,t,e)) =
      (productWindow A ev hn mode tw).up (a,b,t,e) := by
    change coords2 A ev (n:=n) mode tw
      (Matrix.toLin' (D3 A ev hn mode tw) ((coords3 A ev (n:=n) mode tw).symm (a,b,t,e)))=_
    rw [D3,Matrix.toLin'_toMatrix']
    change (coords2 A ev (n:=n) mode tw) ((coords2 A ev (n:=n) mode tw).symm
      ((productWindow A ev hn mode tw).up
        ((coords3 A ev (n:=n) mode tw) ((coords3 A ev (n:=n) mode tw).symm (a,b,t,e)))))=_
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  unfold into2 into3
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rw [eq]
  have shear := CSSPhysicalCylinder.aShear_apply (reverse2 A ev hn mode tw).plus
    (hSlice A ev hn mode tw 2) a b t e
  have up := actual_upward_split A ev hn mode tw a b t e
  dsimp only at up
  exact (congrArg (view2 A ev (n:=n) mode tw).symm up).trans
    ((split_action A ev hn mode tw _ b t e).symm.trans
      (congrArg (fun v => splitD3 A ev hn mode tw *ᵥ (view3 A ev (n:=n) mode tw).symm v) shear.symm))

def covectorCoordinates : (p₂ → 𝔽) →ₗ[𝔽] (S 2 → 𝔽) :=
  Matrix.toLin' (LinearMap.toMatrix' (into2 A ev hn mode tw).symm.toLinearMap)ᵀ

set_option maxHeartbeats 4500000 in
theorem covector_kernel (z : p₂ → 𝔽) :
    (D3 A ev hn mode tw)ᵀ *ᵥ z=0 ↔
      (splitD3 A ev hn mode tw)ᵀ *ᵥ covectorCoordinates A ev hn mode tw z=0 := by
  unfold covectorCoordinates
  rw [Matrix.toLin'_apply',Matrix.mulVecLin_apply]
  exact CSSReadoutRows.transpose_kernel_conjugate (I:=p₂) (I':=S 2) (J:=p₃) (J':=S 3)
    (D3 A ev hn mode tw) (splitD3 A ev hn mode tw)
    (into2 A ev hn mode tw) (into3 A ev hn mode tw) (up_conjugation A ev hn mode tw) z

def productTags (j : ℤ) : (S j → 𝔽) ≃ₗ[𝔽] ((aI j → 𝔽) × (Q j → 𝔽) × (Q 4 → 𝔽)) :=
  (LinearEquiv.sumArrowLequivProdArrow (aI j) (Q j ⊕ Q 4) 𝔽 𝔽).trans
    ((LinearEquiv.refl _ _).prodCongr (LinearEquiv.sumArrowLequivProdArrow (Q j) (Q 4) 𝔽 𝔽))

/-- S13.7 as a map on the actual qubit covectors, with the inverse
transpose of the A-side shear included. -/
def readout : (p₂ → 𝔽) →ₗ[𝔹] ((aI 3 → 𝔽) × (Q 3 → 𝔽) × (Q 5 → 𝔽)) :=
  (splitReadout A ev hn mode tw).comp
    (((productTags A ev (n:=n) mode tw 2).toLinearMap.comp
      (covectorCoordinates A ev hn mode tw)).restrictScalars 𝔹)

theorem readout_kernel (z : p₂ → 𝔽) :
    readout A ev hn mode tw z=0 ↔ (D3 A ev hn mode tw)ᵀ *ᵥ z=0 := by
  rw [covector_kernel A ev hn mode tw]
  let w := covectorCoordinates A ev hn mode tw z
  let p := productTags A ev (n:=n) mode tw 2 w
  have eq : productTags A ev (n:=n) mode tw 3 ((splitD3 A ev hn mode tw)ᵀ *ᵥ w)=
      (aCoboundary A ev (n:=n) mode tw p.1,delta A ev hn mode tw 2 p.2.1,p.2.2) := by
    unfold splitD3
    simp only [Matrix.fromBlocks_transpose,Matrix.transpose_zero,Matrix.transpose_one,
      Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,add_zero,zero_add,Matrix.one_mulVec]
    rfl
  change splitReadout A ev hn mode tw (p.1,p.2.1,p.2.2)=0 ↔ _
  rw [splitReadout_kernel,← eq]
  exact (productTags A ev (n:=n) mode tw 3).map_eq_zero_iff

end
end MemoryProofs.GJPhysicalUpward

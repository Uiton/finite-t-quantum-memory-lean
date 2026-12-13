import MemoryProofs.GJCoreProjections

namespace MemoryProofs.GJCylinderCochain
open NumberField GJFaces GJCoefficients GJPhysicalCylinder GJPhysicalCone GJPhysicalSupport
open GJCoreProjections GJMixedDegree GJMixedHomology CSSDegreeHomology CSSMatrixSupport CSSBlockSupport
open Matrix LinearMap
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 240000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔽" => Coeff d
local notation "aI" => AI A ev (n:=n) mode tw
local notation "bI" => BI A ev (n:=n) mode tw
local notation "Q" => LayerAt A ev (n:=n) mode tw
local notation "p₁" => P1 A ev (n:=n) mode tw
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "S₂" => GJPhysicalUpward.Split A ev (n:=n) mode tw 2
local notation "aG" => aGrade A ev (n:=n) mode tw
local notation "bG" => bGrade A ev (n:=n) mode tw
local notation "qG" => GJPhysicalCone.grade A ev (n:=n) mode tw
local notation "aD" => GJMixedTransfer.physical A ev (n:=n) mode tw
local notation "bD" => GJMixedTransfer.dualMatrix A ev hn mode tw

abbrev SplitOne := aI 1 ⊕ Q 1
local notation "S₁" => SplitOne A ev (n:=n) mode tw

def tagOne : S₁ ≃ p₁ := Equiv.sumCongr (Equiv.refl _) (layerEquiv A ev (n:=n) mode tw 1)

def shearOne : Matrix p₁ p₁ 𝔽 :=
  let g := slice (backward A ev hn mode tw) aG bG 1 1
  let h := slice (homA A ev hn mode tw) aG aG 1 0
  fromBlocks 1 (fromCols g h) 0 1

def intoOne : Matrix S₁ p₁ 𝔽 := perm (tagOne A ev (n:=n) mode tw) * shearOne A ev hn mode tw

def splitDown : Matrix S₁ S₂ 𝔽 :=
  fromBlocks (slice aD aG aG 1 2) 0 0
    (fromCols (slice (q A ev hn mode tw) qG qG 1 2) 0)

private theorem left_comp {X Y : Type*} (f : X → 𝔽) (g : Y → 𝔽) :
    Sum.elim f g ∘ Sum.inl=f := rfl

private theorem right_comp {X Y : Type*} (f : X → 𝔽) (g : Y → 𝔽) :
    Sum.elim f g ∘ Sum.inr=g := rfl

/-- Cone boundary at the two concrete layers. -/
theorem cone_action (b : bI 2 → 𝔽) (t : aI 1 → 𝔽) :
    slice (q A ev hn mode tw) qG qG 1 2 *ᵥ (Sum.elim b t ∘ layerEquiv A ev mode tw 2) =
      Sum.elim ((dualWindow A ev hn mode tw 2).down b+(transfer2 A ev hn mode tw).minus t)
        ((physicalWindow A ev hn mode tw 1).down t) ∘ layerEquiv A ev mode tw 1 := by
  let c : bI 2 ⊕ aI 1 → 𝔽 := Sum.elim b t
  have u := congrArg (fun L : Matrix (bI 1 ⊕ aI 0) (bI 2 ⊕ aI 1) 𝔽 => L *ᵥ c)
    (cone_blocks A ev hn mode tw 1)
  dsimp only at u
  have h := submatrix_mulVec_equiv (slice (q A ev hn mode tw) qG qG 1 2) c
    (layerEquiv A ev (n:=n) mode tw 1).symm (layerEquiv A ev (n:=n) mode tw 2).symm
  have v := h.symm.trans u
  rw [fromBlocks_mulVec] at v
  have e (x : Q 1) := congrFun v (layerEquiv A ev mode tw 1 x)
  simp only [Equiv.symm_symm,Function.comp_apply,Equiv.symm_apply_apply,zero_mulVec,zero_add] at e
  funext x
  exact e x

theorem into_two_action (a : aI 2 → 𝔽) (b : bI 2 → 𝔽) (t : aI 1 → 𝔽)
    (e : Disk A ev (n:=n) mode tw → 𝔽) :
    GJUpwardMove.intoSplit A ev hn mode tw *ᵥ (coords2 A ev mode tw).symm (a,b,t,e) =
      Sum.elim (Add.add (α:=aI 2 → 𝔽) (a+(reverse2 A ev hn mode tw).mid b) ((hSlice A ev hn mode tw 1) t))
        (Sum.elim (Sum.elim b t ∘ layerEquiv A ev mode tw 2) (e ∘ layerEquiv A ev mode tw 4)) := by
  unfold GJUpwardMove.intoSplit shearMatrix
  rw [← mulVec_mulVec,perm_action]
  simp only [fromBlocks_mulVec,cols_action,zero_mulVec,one_mulVec,add_zero,zero_add,← add_assoc]
  funext j
  rcases j with j|(j|j)
  · rfl
  · rcases j with ⟨j,hj⟩
    cases j <;> rfl
  · rcases j with ⟨j,hj⟩
    cases j <;> rfl

theorem into_one_action (a : aI 1 → 𝔽) (b : bI 1 → 𝔽) (t : aI 0 → 𝔽) :
    intoOne A ev hn mode tw *ᵥ (coords1 A ev mode tw).symm (a,b,t) =
      Sum.elim (Add.add (α:=aI 1 → 𝔽) (Add.add (α:=aI 1 → 𝔽) a ((reverse2 A ev hn mode tw).minus b)) ((hSlice A ev hn mode tw 0) t))
        (Sum.elim b t ∘ layerEquiv A ev mode tw 1) := by
  unfold intoOne shearOne
  rw [← mulVec_mulVec,perm_action]
  simp only [fromBlocks_mulVec,cols_action,zero_mulVec,one_mulVec,add_zero,zero_add,← add_assoc]
  funext j
  rcases j with j|⟨j,hj⟩
  · rfl
  · cases j <;> rfl

private theorem core_down_conjugation (a : aI 2 → 𝔽) (b : bI 2 → 𝔽) (t : aI 1 → 𝔽) :
    let aw := physicalWindow A ev hn mode tw 2
    let bw := dualWindow A ev hn mode tw 2
    let f := transfer2 A ev hn mode tw
    let g := reverse2 A ev hn mode tw
    let d₁ := (physicalWindow A ev hn mode tw 1).down
    Add.add (α:=aI 1 → 𝔽) (Add.add (α:=aI 1 → 𝔽) (Add.add (α:=aI 1 → 𝔽) (aw.down a) t) (g.minus (bw.down b+f.minus t)))
      ((hSlice A ev hn mode tw 0) (d₁ t)) =
        aw.down (Add.add (α:=aI 2 → 𝔽) (a+g.mid b) ((hSlice A ev hn mode tw 1) t)) := by
  dsimp only
  let aw := physicalWindow A ev hn mode tw 2
  let bw := dualWindow A ev hn mode tw 2
  let f := transfer2 A ev hn mode tw
  let g := reverse2 A ev hn mode tw
  let d₁ := (physicalWindow A ev hn mode tw 1).down
  let H₀ := hSlice A ev hn mode tw 0
  let H₁ := hSlice A ev hn mode tw 1
  have e := slice_homotopy aG bG 1 aD (homA A ev hn mode tw) (forward A ev hn mode tw)
    (backward A ev hn mode tw) (physical_degree A ev mode tw) (homA_degree A ev hn mode tw)
    (forward_degree A ev hn mode tw) (transfer_equations A ev hn mode tw).2.2.1
  have u := congrArg (fun M : Matrix (aI 1) (aI 1) 𝔽 => Matrix.toLin' M) e
  dsimp only at u
  rw [map_add,Matrix.toLin'_mul,Matrix.toLin'_mul,map_add,Matrix.toLin'_one,Matrix.toLin'_mul] at u
  have h : Add.add (α:=aI 1 → 𝔽) (aw.down (H₁ t)) (H₀ (d₁ t)) =
      Add.add (α:=aI 1 → 𝔽) t (g.minus (f.minus t)) := DFunLike.congr_fun u t
  have gc : aw.down (g.mid b)=g.minus (bw.down b) := DFunLike.congr_fun g.lower_comm b
  have twice (v : aI 1 → 𝔽) : v+v=0 := by
    rw [← two_smul 𝔽,show (2:𝔽)=0 from CharP.cast_eq_zero 𝔽 2,zero_smul]
  let a₀ : aI 1 → 𝔽 := aw.down a
  let gb : aI 1 → 𝔽 := g.minus (bw.down b)
  let gt : aI 1 → 𝔽 := g.minus (f.minus t)
  let ht : aI 1 → 𝔽 := H₀ (d₁ t)
  let dh : aI 1 → 𝔽 := aw.down (H₁ t)
  have he : dh+ht=t+gt := h
  have k : t+gt+ht=dh := by rw [← he,add_assoc,twice,add_zero]
  have e₁ := map_add aw.down (a+g.mid b) (H₁ t)
  have e₂ := map_add aw.down a (g.mid b)
  have e₃ := map_add g.minus (bw.down b) (f.minus t)
  have right : aw.down (a+g.mid b)=a₀+gb :=
    e₂.trans (congrArg (fun s : aI 1 → 𝔽 => a₀+s) gc)
  calc
    _ = (a₀+t+(gb+gt))+ht := congrArg (fun s : aI 1 → 𝔽 => a₀+t+s+ht) e₃
    _ = a₀+gb+(t+gt+ht) := by abel
    _ = a₀+gb+dh := by rw [k]
    _ = _ := (e₁.trans (congrArg (fun s : aI 1 → 𝔽 => s+dh) right)).symm

theorem down_conjugation :
    intoOne A ev hn mode tw * D2 A ev hn mode tw =
      splitDown A ev hn mode tw * GJUpwardMove.intoSplit A ev hn mode tw := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
  apply LinearMap.ext
  intro x
  obtain ⟨⟨a,b,t,e⟩,rfl⟩ := (coords2 A ev (n:=n) mode tw).symm.surjective x
  let z := (coords2 A ev (n:=n) mode tw).symm (a,b,t,e)
  let aw := physicalWindow A ev hn mode tw 2
  let bw := dualWindow A ev hn mode tw 2
  let f := transfer2 A ev hn mode tw
  let g := reverse2 A ev hn mode tw
  let d₁ := (physicalWindow A ev hn mode tw 1).down
  have value : D2 A ev hn mode tw *ᵥ z =
      (coords1 A ev mode tw).symm (Add.add (α:=aI 1 → 𝔽) (aw.down a) t,bw.down b+f.minus t,d₁ t) := by
    change Matrix.toLin' (D2 A ev hn mode tw) z=_
    rw [D2,Matrix.toLin'_toMatrix']
    change (coords1 A ev mode tw).symm ((productWindow A ev hn mode tw).down (coords2 A ev mode tw z))=_
    rw [LinearEquiv.apply_symm_apply]
    rfl
  change intoOne A ev hn mode tw *ᵥ (D2 A ev hn mode tw *ᵥ z) =
    splitDown A ev hn mode tw *ᵥ (GJUpwardMove.intoSplit A ev hn mode tw *ᵥ z)
  rw [value,into_one_action,into_two_action]
  unfold splitDown
  simp only [fromBlocks_mulVec,cols_action,left_comp,right_comp,zero_mulVec,add_zero,zero_add]
  have e₀ := core_down_conjugation A ev hn mode tw a b t
  dsimp only at e₀
  have e₁ := cone_action A ev hn mode tw b t
  exact congrArg₂ Sum.elim e₀ e₁.symm

theorem actual_split_kernel (x : p₂ → 𝔽)
    (zero : plusMatrix A ev hn mode tw *ᵥ x=0) :
    let w := (toPhysical A ev hn mode tw)ᵀ *ᵥ x
    let t := GJPhysicalUpward.productTags A ev (n:=n) mode tw 2 w
    ((aBoundary A ev (n:=n) mode tw 3)ᵀ *ᵥ t.1,
      deltaM A ev hn mode tw 2 *ᵥ t.2.1,t.2.2)=(0,0,0) := by
  dsimp only
  rw [plus_action,LinearEquiv.map_eq_zero_iff] at zero
  change splitReadout A ev hn mode tw
    (GJPhysicalUpward.productTags A ev mode tw 2 (GJPhysicalUpward.covectorCoordinates A ev hn mode tw x))=0 at zero
  have u := (splitReadout_kernel A ev hn mode tw _ _ _).mp zero
  have w : (toPhysical A ev hn mode tw)ᵀ *ᵥ x=GJPhysicalUpward.covectorCoordinates A ev hn mode tw x := by
    rw [GJPhysicalUpward.covectorCoordinates,toPhysical_matrix,Matrix.toLin'_apply',Matrix.mulVecLin_apply]
  rw [w]
  exact u

theorem plus_core_closed (x : p₂ → 𝔽) (zero : plusMatrix A ev hn mode tw *ᵥ x=0) :
    (aBoundary A ev (n:=n) mode tw 3)ᵀ *ᵥ (plusCore A ev hn mode tw *ᵥ x)=0 := by
  have h := congrArg Prod.fst (actual_split_kernel A ev hn mode tw x zero)
  change _ *ᵥ ((GJPhysicalUpward.productTags A ev mode tw 2)
    ((toPhysical A ev hn mode tw)ᵀ *ᵥ x)).1=0 at h
  have w : (toPhysical A ev hn mode tw)ᵀ *ᵥ x=GJPhysicalUpward.covectorCoordinates A ev hn mode tw x := by
    rw [GJPhysicalUpward.covectorCoordinates,toPhysical_matrix,Matrix.toLin'_apply',Matrix.mulVecLin_apply]
  rw [plus_core_action,← w]
  exact h

theorem toPhysical_into :
    ∀ x : p₂ → 𝔽,
      (GJUpwardMove.intoSplit A ev hn mode tw)ᵀ *ᵥ ((toPhysical A ev hn mode tw)ᵀ *ᵥ x)=x := by
  let e := GJPhysicalUpward.tag A ev (n:=n) mode tw 2
  letI : DecidableEq p₂ := Classical.decEq _
  have h := (Matrix.mul_eq_one_comm_of_equiv e).mp (GJUpwardMove.into_inverse A ev hn mode tw)
  intro x
  rw [mulVec_mulVec,← Matrix.transpose_mul,h,Matrix.transpose_one,one_mulVec]

private theorem cone_covector_fill (v : Q 2 → 𝔽) (h : deltaM A ev hn mode tw 2 *ᵥ v=0) :
    deltaM A ev hn mode tw 1 *ᵥ (fillingM A ev hn mode tw 1 *ᵥ v)=v := by
  have t := CSSPhysicalCone.split_identity (grade A ev mode tw) _ _ (q_degree A ev hn mode tw)
    (H_degree A ev hn mode tw) (contracts A ev hn mode tw) 2
  let D : Matrix (Q 2) (Q 1) 𝔽 := deltaM A ev hn mode tw 1
  let H : Matrix (Q 1) (Q 2) 𝔽 := fillingM A ev hn mode tw 1
  change D * H + (fillingM A ev hn mode tw 2 : Matrix (Q 2) (Q 3) 𝔽) * deltaM A ev hn mode tw 2=1 at t
  have u := congrArg (fun M : Matrix (Q 2) (Q 2) 𝔽 => M *ᵥ v) t
  dsimp only at u
  rw [Matrix.add_mulVec,← mulVec_mulVec,← mulVec_mulVec,h,mulVec_zero,add_zero,one_mulVec] at u
  exact u

/-- A measured cocycle whose core is a coboundary is an actual
coboundary. The cone is filled and the disk coordinate vanishes. -/
theorem plus_boundary_of_trivial_core (x : p₂ → 𝔽)
    (zero : plusMatrix A ev hn mode tw *ᵥ x=0) (c : aI 1 → 𝔽)
    (triv : (aBoundary A ev (n:=n) mode tw 2)ᵀ *ᵥ c=plusCore A ev hn mode tw *ᵥ x) :
    ∃ y : p₁ → 𝔽, (D2 A ev hn mode tw)ᵀ *ᵥ y=x := by
  let w := (toPhysical A ev hn mode tw)ᵀ *ᵥ x
  let t := GJPhysicalUpward.productTags A ev mode tw 2 w
  have u := actual_split_kernel A ev hn mode tw x zero
  dsimp only at u
  have ht : deltaM A ev hn mode tw 2 *ᵥ t.2.1=0 := congrArg (fun p => p.2.1) u
  have hd : t.2.2=0 := congrArg (fun p => p.2.2) u
  have ha : (aBoundary A ev (n:=n) mode tw 2)ᵀ *ᵥ c=t.1 := by
    rw [triv,plus_core_action]
    have we : w=GJPhysicalUpward.covectorCoordinates A ev hn mode tw x := by
      unfold w
      rw [GJPhysicalUpward.covectorCoordinates,toPhysical_matrix,Matrix.toLin'_apply',Matrix.mulVecLin_apply]
    exact congrArg (fun u => (GJPhysicalUpward.productTags A ev mode tw 2 u).1) we.symm
  let f : Q 1 → 𝔽 := fillingM A ev hn mode tw 1 *ᵥ t.2.1
  let y : S₁ → 𝔽 := Sum.elim c f
  have hs : (splitDown A ev hn mode tw)ᵀ *ᵥ y=w := by
    unfold splitDown
    rw [Matrix.fromBlocks_transpose,Matrix.fromBlocks_mulVec]
    simp only [left_comp,right_comp,Matrix.transpose_zero,Matrix.zero_mulVec,zero_add,add_zero]
    have hf : deltaM A ev hn mode tw 1 *ᵥ f=t.2.1 := cone_covector_fill A ev hn mode tw _ ht
    rw [Matrix.transpose_fromCols,rows_action,Matrix.transpose_zero,Matrix.zero_mulVec]
    change Sum.elim ((aBoundary A ev (n:=n) mode tw 2)ᵀ *ᵥ c)
      (Sum.elim (deltaM A ev hn mode tw 1 *ᵥ f) 0)=w
    rw [ha,hf,← hd]
    exact (GJPhysicalUpward.productTags A ev mode tw 2).symm_apply_apply w
  refine ⟨(intoOne A ev hn mode tw)ᵀ *ᵥ y,?_⟩
  rw [mulVec_mulVec,← Matrix.transpose_mul,down_conjugation,Matrix.transpose_mul,← mulVec_mulVec,hs]
  change _ *ᵥ ((toPhysical A ev hn mode tw)ᵀ *ᵥ x)=x
  exact toPhysical_into A ev hn mode tw x

end
end MemoryProofs.GJCylinderCochain

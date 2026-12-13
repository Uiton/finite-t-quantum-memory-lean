import MemoryProofs.GJPhysicalCylinder
import MemoryProofs.CSSPhysicalCone

namespace MemoryProofs.GJPhysicalCone
open NumberField GJFaces GJFaceGeometry GJCoefficients GJMixedDegree CSSDegreeHomology CSSMatrixDegree
open GJPhysicalCylinder (AI BI)
open Matrix LinearMap
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 190000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔽" => Coeff d
local notation "𝔹" => ZMod 2

def grade := CSSPhysicalCone.grade (aGrade A ev (n:=n) mode tw) (bGrade A ev (n:=n) mode tw)

abbrev LayerAt (j : ℤ) := Layer (grade A ev (n:=n) mode tw) j
local notation "Q" => LayerAt A ev (n:=n) mode tw

/-- The cone index is B_j plus the shifted A_{j-1}. In degree four
this is the same pair of actual quotient layers as the disk. -/
def layerEquiv (j : ℤ) : Q j ≃ BI A ev (n:=n) mode tw j ⊕ AI A ev (n:=n) mode tw (j-1) where
  toFun x := match x with
    | ⟨.inl b,h⟩ => .inl ⟨b,h⟩
    | ⟨.inr a,h⟩ => .inr ⟨a,by
        change (aGrade A ev mode tw a : ℤ)+1=j at h
        omega⟩
  invFun x := match x with
    | .inl ⟨b,h⟩ => ⟨.inl b,h⟩
    | .inr ⟨a,h⟩ => ⟨.inr a,by
        change aGrade A ev mode tw a=j-1 at h
        change aGrade A ev mode tw a+1=j
        omega⟩
  left_inv := by rintro ⟨x,h⟩; cases x <;> rfl
  right_inv := by rintro (⟨b,h⟩|⟨a,h⟩) <;> rfl

def q := CSSPhysicalCone.boundary (GJMixedTransfer.physical A ev mode tw)
  (GJMixedTransfer.dualMatrix A ev hn mode tw) (forward A ev hn mode tw)

def H := CSSPhysicalCone.homotopy (GJMixedTransfer.physical A ev mode tw)
  (GJMixedTransfer.dualMatrix A ev hn mode tw) (forward A ev hn mode tw)
  (backward A ev hn mode tw) (homA A ev hn mode tw) (homB A ev hn mode tw)

theorem q_degree : HasDegree (q A ev hn mode tw) (grade A ev mode tw) (grade A ev mode tw) (-1) :=
  CSSPhysicalCone.boundary_degree _ _ _ (physical_degree A ev mode tw) (dual_degree A ev hn mode tw)
    (forward_degree A ev hn mode tw)

theorem H_degree : HasDegree (H A ev hn mode tw) (grade A ev mode tw) (grade A ev mode tw) 1 :=
  CSSPhysicalCone.homotopy_degree _ _ _ _ _ _ (physical_degree A ev mode tw) (dual_degree A ev hn mode tw)
    (forward_degree A ev hn mode tw) (backward_degree A ev hn mode tw)
    (homA_degree A ev hn mode tw) (homB_degree A ev hn mode tw)

theorem q_square : q A ev hn mode tw * q A ev hn mode tw=0 :=
  CSSPhysicalCone.square _ _ _ (GJMixedTransfer.physical_square A ev hn mode tw)
    (GJMixedTransfer.dual_square A ev hn mode tw) (transfer_equations A ev hn mode tw).1

theorem contracts : q A ev hn mode tw * H A ev hn mode tw +
    H A ev hn mode tw * q A ev hn mode tw=1 := by
  obtain ⟨fc,gc,ha,hb⟩ := transfer_equations A ev hn mode tw
  exact CSSPhysicalCone.contracts _ _ _ _ _ _ (GJMixedTransfer.physical_square A ev hn mode tw)
    (GJMixedTransfer.dual_square A ev hn mode tw) fc gc ha hb

def delta (j : ℤ) : (Q j → 𝔽) →ₗ[𝔹] (Q (j+1) → 𝔽) :=
  (Matrix.toLin' (CSSPhysicalCone.delta (grade A ev mode tw) (q A ev hn mode tw) j)).restrictScalars 𝔹

def filling (j : ℤ) : (Q (j+1) → 𝔽) →ₗ[𝔹] (Q j → 𝔽) :=
  (Matrix.toLin' (CSSPhysicalCone.filling (grade A ev mode tw) (H A ev hn mode tw) j)).restrictScalars 𝔹

theorem delta_zero (j : ℤ) (v : Q j → 𝔽) :
    delta A ev hn mode tw (j+1) (delta A ev hn mode tw j v)=0 := by
  change Matrix.toLin' _ (Matrix.toLin' _ v)=0
  rw [← LinearMap.comp_apply,← Matrix.toLin'_mul,
    CSSPhysicalCone.delta_square _ _ (q_degree A ev hn mode tw) (q_square A ev hn mode tw),map_zero,LinearMap.zero_apply]

theorem identity_four (v : Q 4 → 𝔽) :
    Add.add (α:=Q 4 → 𝔽) (delta A ev hn mode tw 3 (filling A ev hn mode tw 3 v))
      (filling A ev hn mode tw 4 (delta A ev hn mode tw 4 v))=v := by
  have t := CSSPhysicalCone.split_identity (grade A ev mode tw) _ _ (q_degree A ev hn mode tw)
    (H_degree A ev hn mode tw) (contracts A ev hn mode tw) 4
  have u := congrArg (fun M : Matrix (Q 4) (Q 4) 𝔽 => Matrix.toLin' M) t
  dsimp only at u
  rw [map_add,Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_one] at u
  exact DFunLike.congr_fun u v

omit [Fintype (Table A ev n)] in
theorem no_six (x : Q 6) : False := by
  rcases x with ⟨a,h⟩
  cases a with
  | inl b =>
    change 4-(rank A ev b.1 : ℤ)=6 at h
    omega
  | inr a =>
    change (rank A ev a.1 : ℤ)+1=6 at h
    have u : rank A ev a.1≤4 := rank_bound A ev a.1
    omega

theorem onto_top (v : Q 5 → 𝔽) :
    delta A ev hn mode tw 4 (filling A ev hn mode tw 4 v)=v := by
  have t := CSSPhysicalCone.split_identity (grade A ev mode tw) _ _ (q_degree A ev hn mode tw)
    (H_degree A ev hn mode tw) (contracts A ev hn mode tw) 5
  have z : CSSPhysicalCone.delta (grade A ev mode tw) (q A ev hn mode tw) 5=0 := by
    ext x y
    exact (no_six A ev mode tw x).elim
  rw [z,Matrix.mul_zero,add_zero] at t
  change Matrix.toLin' _ (Matrix.toLin' _ v)=v
  rw [← LinearMap.comp_apply,← Matrix.toLin'_mul]
  exact DFunLike.congr_fun ((congrArg Matrix.toLin' t).trans Matrix.toLin'_one) v

/-- The actual cone at the measured degree supplies every block
required by the residual coordinate isomorphism of S13.5. -/
def residualSplit :
    (↥(LinearMap.ker (delta A ev hn mode tw 3)) × (Q 4 → 𝔽)) ≃ₗ[𝔹]
      ((Q 3 → 𝔽) × (Q 5 → 𝔽)) :=
  CSSCylinderResidual.residualSplit (delta A ev hn mode tw 3) (delta A ev hn mode tw 4)
    (filling A ev hn mode tw 3) (filling A ev hn mode tw 4)
    (delta_zero A ev hn mode tw 3) (onto_top A ev hn mode tw) (identity_four A ev hn mode tw)

local notation "aI" => AI A ev (n:=n) mode tw
local notation "bI" => BI A ev (n:=n) mode tw
local notation "aG" => aGrade A ev (n:=n) mode tw
local notation "bG" => bGrade A ev (n:=n) mode tw
local notation "aD" => GJMixedTransfer.physical A ev (n:=n) mode tw
local notation "bD" => GJMixedTransfer.dualMatrix A ev hn mode tw

/-- Reindexing the actual cone by its two face layers makes the
shifted differential explicit, including the zero cross block. -/
theorem cone_blocks (j : ℤ) :
    (slice (q A ev hn mode tw) (grade A ev mode tw) (grade A ev mode tw) j (j+1)).submatrix
      (layerEquiv A ev mode tw j).symm (layerEquiv A ev mode tw (j+1)).symm =
      fromBlocks (slice bD bG bG j (j+1))
        (slice (forward A ev hn mode tw) bG aG j ((j+1)-1)) 0
        (slice aD aG aG (j-1) ((j+1)-1)) := by
  ext i l
  rcases i with (⟨i,hi⟩|⟨i,hi⟩) <;> rcases l with (⟨l,hl⟩|⟨l,hl⟩) <;> rfl

def reverse2 : ChainMap (GJMixedHomology.dualWindow A ev hn mode tw 2)
    (GJMixedHomology.physicalWindow A ev hn mode tw 2) :=
  matrixChain bG aG 2 bD aD (backward A ev hn mode tw)
    (dual_degree A ev hn mode tw) (physical_degree A ev mode tw) (backward_degree A ev hn mode tw)
    (GJMixedTransfer.dual_square A ev hn mode tw) (GJMixedTransfer.physical_square A ev hn mode tw)
    (transfer_equations A ev hn mode tw).2.1

def hSlice (j : ℤ) : (aI j → 𝔽) →ₗ[𝔽] (aI (j+1) → 𝔽) :=
  Matrix.toLin' (slice (homA A ev hn mode tw) aG aG (j+1) j)

theorem hSlice_relation :
    let U := (GJMixedHomology.physicalWindow A ev hn mode tw 2)
    let f := GJPhysicalCylinder.transfer2 A ev hn mode tw
    Add.add (α:= (aI 2 → 𝔽) →ₗ[𝔽] (aI 2 → 𝔽)) (U.up.comp (hSlice A ev hn mode tw 2))
      ((hSlice A ev hn mode tw 1).comp U.down) =
      LinearMap.id + (reverse2 A ev hn mode tw).mid.comp f.mid := by
  have e := slice_homotopy aG bG 2 aD (homA A ev hn mode tw) (forward A ev hn mode tw)
    (backward A ev hn mode tw) (physical_degree A ev mode tw) (homA_degree A ev hn mode tw)
    (forward_degree A ev hn mode tw) (transfer_equations A ev hn mode tw).2.2.1
  have u := congrArg (fun T : Matrix (aI 2) (aI 2) 𝔽 => Matrix.toLin' T) e
  dsimp only at u
  rw [map_add,Matrix.toLin'_mul,Matrix.toLin'_mul,map_add,Matrix.toLin'_one,Matrix.toLin'_mul] at u
  exact u

/-- The degree-three physical matrix in A coordinates has precisely
the A boundary, the reindexed actual cone block, and the identity disk. -/
theorem actual_upward_split (a : aI 3 → 𝔽) (b : bI 3 → 𝔽) (t : aI 2 → 𝔽)
    (e : GJPhysicalCylinder.Disk A ev (n:=n) mode tw → 𝔽) :
    let aS := GJMixedHomology.physicalWindow A ev hn mode tw 2
    let bS := GJMixedHomology.dualWindow A ev hn mode tw 2
    let f := GJPhysicalCylinder.transfer2 A ev hn mode tw
    let g := reverse2 A ev hn mode tw
    let h₃ := hSlice A ev hn mode tw 2
    let h₂ := hSlice A ev hn mode tw 1
    CSSPhysicalCylinder.aShear g.mid h₂ ((GJPhysicalCylinder.productWindow A ev hn mode tw).up (a,b,t,e)) =
      (aS.up (Add.add (α:=aI 3 → 𝔽) (Add.add (α:=aI 3 → 𝔽) a (g.plus b)) (h₃ t)),bS.up b+f.mid t,aS.down t,e) :=
  CSSPhysicalCylinder.upward_split _ _ _ _ (hSlice_relation A ev hn mode tw) a b t e

theorem identity_three (v : Q 3 → 𝔽) :
    Add.add (α:=Q 3 → 𝔽) (delta A ev hn mode tw 2 (filling A ev hn mode tw 2 v))
      (filling A ev hn mode tw 3 (delta A ev hn mode tw 3 v))=v := by
  have t := CSSPhysicalCone.split_identity (grade A ev mode tw) _ _ (q_degree A ev hn mode tw)
    (H_degree A ev hn mode tw) (contracts A ev hn mode tw) 3
  have u := congrArg (fun M : Matrix (Q 3) (Q 3) 𝔽 => Matrix.toLin' M) t
  dsimp only at u
  rw [map_add,Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_one] at u
  exact DFunLike.congr_fun u v

theorem residual_onto (z : (Q 3 → 𝔽) × (Q 5 → 𝔽)) :
    ∃ t : Q 2 → 𝔽, ∃ e : Q 4 → 𝔽,
      residualSplit A ev hn mode tw (⟨delta A ev hn mode tw 2 t,delta_zero A ev hn mode tw 2 t⟩,e)=z :=
  CSSCylinderResidual.residual_lift (delta A ev hn mode tw 3) (delta A ev hn mode tw 4)
    (filling A ev hn mode tw 3) (filling A ev hn mode tw 4)
    (delta_zero A ev hn mode tw 3) (onto_top A ev hn mode tw) (identity_four A ev hn mode tw)
    (delta A ev hn mode tw 2) (filling A ev hn mode tw 2) (delta_zero A ev hn mode tw 2)
    (identity_three A ev hn mode tw) z

def aCoboundary : (aI 2 → 𝔽) →ₗ[𝔹] (aI 3 → 𝔽) :=
  (Matrix.toLin' (slice aD aG aG 2 3)ᵀ).restrictScalars 𝔹

def splitReadout : ((aI 2 → 𝔽) × (Q 2 → 𝔽) × (Q 4 → 𝔽)) →ₗ[𝔹]
    ((aI 3 → 𝔽) × (Q 3 → 𝔽) × (Q 5 → 𝔽)) :=
  let c := (delta A ev hn mode tw 2).codRestrict (LinearMap.ker (delta A ev hn mode tw 3))
    (delta_zero A ev hn mode tw 2)
  ((aCoboundary A ev mode tw).comp (fst 𝔹 _ _)).prod
    ((residualSplit A ev hn mode tw).toLinearMap.comp ((c.prodMap LinearMap.id).comp (snd 𝔹 _ _)))

/-- The S13.7 change of rows preserves the raw split kernel. -/
theorem splitReadout_kernel (a : aI 2 → 𝔽) (t : Q 2 → 𝔽) (e : Q 4 → 𝔽) :
    splitReadout A ev hn mode tw (a,t,e)=0 ↔
      (aCoboundary A ev mode tw a,delta A ev hn mode tw 2 t,e)=(0,0,0) := by
  change (aCoboundary A ev mode tw a,
    residualSplit A ev hn mode tw (⟨delta A ev hn mode tw 2 t,delta_zero A ev hn mode tw 2 t⟩,e))=0 ↔ _
  constructor
  · intro z
    have hu := congrArg Prod.fst z
    have hv := (residualSplit A ev hn mode tw).injective
      ((congrArg Prod.snd z).trans (map_zero (residualSplit A ev hn mode tw)).symm)
    have ht : delta A ev hn mode tw 2 t=0 := congrArg (fun g => g.1.val) hv
    have he : e=0 := congrArg Prod.snd hv
    exact Prod.ext hu (Prod.ext ht he)
  · intro z
    have ha : aCoboundary A ev mode tw a=0 := congrArg Prod.fst z
    have ht : delta A ev hn mode tw 2 t=0 := congrArg (fun p => p.2.1) z
    have he : e=0 := congrArg (fun p => p.2.2) z
    have pair : (⟨delta A ev hn mode tw 2 t,delta_zero A ev hn mode tw 2 t⟩,e) =
        (0 : ↥(LinearMap.ker (delta A ev hn mode tw 3)) × (Q 4 → 𝔽)) :=
      Prod.ext (Subtype.ext ht) he
    rw [ha,pair,map_zero]
    rfl

end
end MemoryProofs.GJPhysicalCone

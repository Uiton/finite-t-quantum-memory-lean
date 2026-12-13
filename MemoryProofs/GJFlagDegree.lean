import MemoryProofs.GJLocalFlagDegree
import MemoryProofs.GJFlagHomology

namespace MemoryProofs.GJFlagDegree
open Matrix NumberField CSSMatrixDegree CSSFlagContraction
open GJFaces GJFaceGeometry GJHorizontalMaps GJVerticalMatrix GJCoefficients GJAnchoredFibers
open GJLocalFlagDegree
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

local notation "S" => StalkIndex A ev (n:=n) tw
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

def aGrade (x : BA) : ℤ := rank A ev x.1

def bGrade (x : BB) : ℤ := 4-(rank A ev x.1 : ℤ)

def upperGrade (x : XA) : ℤ :=
  (rank A ev x.1 : ℤ) - GJFlagRetraction.lowerRank A ev S x

def anchorGrade (x : XB) : ℤ :=
  4-(rank A ev x.1 : ℤ)-GJVerticalRetraction.grade A ev tw x

def aRetraction := GJFlagRetraction.contraction A ev S 𝔽
def bRetraction := GJVerticalRetraction.vContract A ev hn tw

def aPerturbation := GJFlagRetraction.verticalChart A ev S 𝔽 (GJVerticalMatrix.boundary A ev tw)
def bPerturbation := GJVerticalRetraction.H A ev (n:=n) tw

def changeChart := GJFlagTransfer.toUpper A ev (n:=n) tw

omit [Fintype (Table A ev n)] in
theorem grade_change (x : XB) :
    upperGrade A ev tw (changeChart A ev tw x) = anchorGrade A ev tw x := by
  have e := GJFlagTransfer.toUpper_flag A ev tw x
  have l := congrArg (fun v : GJHorizontal.Flag A ev S => rank A ev v.val.1) e
  have u := congrArg (fun v : GJHorizontal.Flag A ev S => rank A ev v.val.2.1) e
  change GJFlagRetraction.lowerRank A ev S (changeChart A ev tw x)=rank A ev x.1 at l
  change rank A ev (changeChart A ev tw x).1=rank A ev x.2.1.val at u
  unfold upperGrade anchorGrade GJVerticalRetraction.grade
  rw [u,l]
  have bound : rank A ev x.2.1.val≤4 := rank_bound A ev _
  omega

theorem a_inclusion_degree :
    HasDegree (aRetraction A ev (n:=n) tw).i (upperGrade A ev tw) (aGrade A ev tw) 0 := by
  intro x y ne
  have h := GJHorizontalMaps.includes A ev S (F:=𝔽) x y
  have e : rank A ev (below A ev S x)=0 ∧ base A ev S x=y := by
    by_contra nn
    exact ne (h.trans (if_neg nn))
  have a := congrArg Sigma.fst e.2
  change x.1=y.1 at a
  change (rank A ev x.1 : ℤ)-GJFlagRetraction.lowerRank A ev S x=(rank A ev y.1 : ℤ)+0
  have low : GJFlagRetraction.lowerRank A ev S x=0 := e.1
  rw [a,low]
  simp

theorem a_projection_degree :
    HasDegree (aRetraction A ev (n:=n) tw).p (aGrade A ev tw) (upperGrade A ev tw) 0 := by
  intro y x ne
  have h := GJHorizontalMaps.projects A ev S (F:=𝔽) x y
  have e : x.2.1=(fun _ => some false) ∧ base A ev S x=y := by
    by_contra nn
    exact ne (h.trans (if_neg nn))
  have a := congrArg Sigma.fst e.2
  change x.1=y.1 at a
  have low : GJFlagRetraction.lowerRank A ev S x=0 := by
    unfold GJFlagRetraction.lowerRank
    apply (GJHorizontalMaps.below_rank A ev x.1 x.2.1).2
    intro i
    rw [e.1]
    exact Option.some_ne_none _
  change (rank A ev y.1 : ℤ)=(rank A ev x.1 : ℤ)-GJFlagRetraction.lowerRank A ev S x+0
  rw [a,low]
  simp

theorem a_homotopy_degree :
    HasDegree (aRetraction A ev (n:=n) tw).h (upperGrade A ev tw) (upperGrade A ev tw) 1 :=
  horizontal_global_h A ev 𝔽 S

omit [Fintype Q] in
theorem a_perturbation_degree :
    HasDegree (aPerturbation A ev (n:=n) tw) (upperGrade A ev tw) (upperGrade A ev tw) (-1) := by
  intro x y nz
  obtain ⟨l,u⟩ := GJFlagRetraction.vertical_chart_support A ev S 𝔽 (GJVerticalMatrix.boundary A ev tw)
    (boundary_support A ev tw) x y nz
  change (rank A ev x.1 : ℤ)-GJFlagRetraction.lowerRank A ev S x =
    (rank A ev y.1 : ℤ)-GJFlagRetraction.lowerRank A ev S y+(-1)
  change rank A ev y.1=rank A ev x.1+1 at u
  omega

theorem b_inclusion_degree :
    HasDegree (bRetraction A ev hn tw).i (anchorGrade A ev tw) (bGrade A ev tw) 0 := by
  rintro ⟨a,x⟩ ⟨b,y⟩ nz
  change blockDiagonal' (fun a : Q => (GJAnchorRetraction.onFiber A ev a hn tw).i) ⟨a,x⟩ ⟨b,y⟩≠0 at nz
  by_cases e : a=b
  · subst b
    have g := GJVerticalRetraction.base_grade A ev hn tw ⟨a,x⟩ ⟨a,y⟩ nz
    change 4-(rank A ev a : ℤ)-GJVerticalRetraction.grade A ev tw ⟨a,x⟩=
      4-(rank A ev a : ℤ)+0
    simp [g]
  · exact (nz (blockDiagonal'_apply_ne _ _ _ e)).elim

theorem b_projection_degree :
    HasDegree (bRetraction A ev hn tw).p (bGrade A ev tw) (anchorGrade A ev tw) 0 := by
  rintro ⟨b,y⟩ ⟨a,x⟩ nz
  change blockDiagonal' (fun a : Q => (GJAnchorRetraction.onFiber A ev a hn tw).p) ⟨b,y⟩ ⟨a,x⟩≠0 at nz
  by_cases e : b=a
  · subst b
    rw [blockDiagonal'_apply_eq] at nz
    have p := (anchored_exact A ev a tw hn).p y x nz
    change 0=(GJAnchorRetraction.gradeOnFiber A ev a hn tw x : ℤ)+0 at p
    rw [GJAnchorRetraction.grade_formula] at p
    change 4-(rank A ev a : ℤ)=4-(rank A ev a : ℤ)-((4-rank A ev x.1.val : ℕ) : ℤ)+0
    omega
  · exact (nz (blockDiagonal'_apply_ne _ _ _ e)).elim

theorem b_homotopy_degree :
    HasDegree (bRetraction A ev hn tw).h (anchorGrade A ev tw) (anchorGrade A ev tw) 1 := by
  rintro ⟨a,x⟩ ⟨b,y⟩ nz
  change blockDiagonal' (fun a : Q => (GJAnchorRetraction.onFiber A ev a hn tw).h) ⟨a,x⟩ ⟨b,y⟩≠0 at nz
  by_cases e : a=b
  · subst b
    rw [blockDiagonal'_apply_eq] at nz
    have h := (anchored_exact A ev a tw hn).h x y nz
    change (GJAnchorRetraction.gradeOnFiber A ev a hn tw x : ℤ)=
      (GJAnchorRetraction.gradeOnFiber A ev a hn tw y : ℤ)+(-1) at h
    rw [GJAnchorRetraction.grade_formula,GJAnchorRetraction.grade_formula] at h
    change 4-(rank A ev a : ℤ)-((4-rank A ev x.1.val : ℕ) : ℤ) =
      4-(rank A ev a : ℤ)-((4-rank A ev y.1.val : ℕ) : ℤ)+1
    omega
  · exact (nz (blockDiagonal'_apply_ne _ _ _ e)).elim

omit [Fintype Q] in
theorem b_perturbation_degree :
    HasDegree (bPerturbation A ev (n:=n) tw) (anchorGrade A ev tw) (anchorGrade A ev tw) (-1) := by
  intro x y nz
  obtain ⟨g,r⟩ := GJVerticalRetraction.horizontal_grade A ev tw x y nz
  change rank A ev x.1=rank A ev y.1+1 at r
  unfold anchorGrade
  omega


def seriesA : Matrix XA XA 𝔽 :=
  ∑ j ∈ Finset.range 5, (aPerturbation A ev tw * (aRetraction A ev tw).h)^j

def seriesB : Matrix XB XB 𝔽 :=
  ∑ j ∈ Finset.range 5, (bPerturbation A ev tw * (bRetraction A ev hn tw).h)^j

theorem seriesA_degree :
    HasDegree (seriesA A ev (n:=n) tw) (upperGrade A ev tw) (upperGrade A ev tw) 0 := by
  have h : HasDegree (aPerturbation A ev tw * (aRetraction A ev (n:=n) tw).h)
      (upperGrade A ev tw) (upperGrade A ev tw) 0 :=
    (a_perturbation_degree A ev tw).mul (a_homotopy_degree A ev tw)
  exact HasDegree.sum _ (fun j _ => h.pow_zero_degree j)

theorem seriesB_degree :
    HasDegree (seriesB A ev hn tw) (anchorGrade A ev tw) (anchorGrade A ev tw) 0 := by
  have h : HasDegree (bPerturbation A ev tw * (bRetraction A ev hn tw).h)
      (anchorGrade A ev tw) (anchorGrade A ev tw) 0 :=
    (b_perturbation_degree A ev tw).mul (b_homotopy_degree A ev hn tw)
  exact HasDegree.sum _ (fun j _ => h.pow_zero_degree j)

def iA : Matrix XB BA 𝔽 :=
  (aRetraction A ev tw).i.submatrix (changeChart A ev tw) (Equiv.refl BA)

def pA : Matrix BA XB 𝔽 :=
  let P : Matrix BA XA 𝔽 := (aRetraction A ev (n:=n) tw).p * seriesA A ev (n:=n) tw
  P.submatrix (Equiv.refl BA) (changeChart A ev (n:=n) tw)

def hA : Matrix XB XB 𝔽 :=
  let P : Matrix XA XA 𝔽 := (aRetraction A ev (n:=n) tw).h * seriesA A ev (n:=n) tw
  P.submatrix (changeChart A ev (n:=n) tw) (changeChart A ev (n:=n) tw)

def pB : Matrix BB XB 𝔽 := (bRetraction A ev hn tw).p * seriesB A ev hn tw

def hB : Matrix XB XB 𝔽 := (bRetraction A ev hn tw).h * seriesB A ev hn tw

theorem iA_degree : HasDegree (iA A ev (n:=n) tw) (anchorGrade A ev tw) (aGrade A ev tw) 0 := by
  intro x y nz
  have h := a_inclusion_degree A ev tw (changeChart A ev tw x) y nz
  rw [grade_change A ev tw x] at h
  exact h

theorem pA_degree : HasDegree (pA A ev (n:=n) tw) (aGrade A ev tw) (anchorGrade A ev tw) 0 := by
  intro x y nz
  have h := (a_projection_degree A ev tw).mul (seriesA_degree A ev tw) x (changeChart A ev tw y) nz
  rw [grade_change A ev tw y] at h
  exact h

theorem hA_degree : HasDegree (hA A ev (n:=n) tw) (anchorGrade A ev tw) (anchorGrade A ev tw) 1 := by
  intro x y nz
  have h := (a_homotopy_degree A ev tw).mul (seriesA_degree A ev tw)
    (changeChart A ev tw x) (changeChart A ev tw y) nz
  rw [grade_change A ev tw x,grade_change A ev tw y] at h
  exact h

theorem pB_degree : HasDegree (pB A ev hn tw) (bGrade A ev tw) (anchorGrade A ev tw) 0 :=
  (b_projection_degree A ev hn tw).mul (seriesB_degree A ev hn tw)

theorem hB_degree : HasDegree (hB A ev hn tw) (anchorGrade A ev tw) (anchorGrade A ev tw) 1 :=
  (b_homotopy_degree A ev hn tw).mul (seriesB_degree A ev hn tw)

def forward : Matrix BB BA 𝔽 := pB A ev hn tw * iA A ev tw
def backward : Matrix BA BB 𝔽 := pA A ev tw * (bRetraction A ev hn tw).i
def homA : Matrix BA BA 𝔽 := pA A ev tw * hB A ev hn tw * iA A ev tw
def homB : Matrix BB BB 𝔽 := pB A ev hn tw * hA A ev tw * (bRetraction A ev hn tw).i

theorem forward_degree : HasDegree (forward A ev hn tw) (bGrade A ev tw) (aGrade A ev tw) 0 :=
  (pB_degree A ev hn tw).mul (iA_degree A ev tw)

theorem backward_degree : HasDegree (backward A ev hn tw) (aGrade A ev tw) (bGrade A ev tw) 0 :=
  (pA_degree A ev tw).mul (b_inclusion_degree A ev hn tw)

theorem homA_degree : HasDegree (homA A ev hn tw) (aGrade A ev tw) (aGrade A ev tw) 1 :=
  ((pA_degree A ev tw).mul (hB_degree A ev hn tw)).mul (iA_degree A ev tw)

theorem homB_degree : HasDegree (homB A ev hn tw) (bGrade A ev tw) (bGrade A ev tw) 1 :=
  ((pB_degree A ev hn tw).mul (hA_degree A ev tw)).mul (b_inclusion_degree A ev hn tw)

theorem forward_complement (a : BB) (q : BA) (h : forward A ev hn tw a q≠0) :
    rank A ev q.1=4-rank A ev a.1 := by
  have h := forward_degree A ev hn tw a q h
  change (4:ℤ)-rank A ev a.1=(rank A ev q.1 : ℤ)+0 at h
  omega

theorem backward_complement (q : BA) (a : BB) (h : backward A ev hn tw q a≠0) :
    rank A ev q.1=4-rank A ev a.1 := by
  have h := backward_degree A ev hn tw q a h
  change (rank A ev q.1 : ℤ)=(4:ℤ)-rank A ev a.1+0 at h
  omega

/-- The four matrices just graded are the original transfers and
homotopies, with the actual physical and dual-stalk differentials. -/
theorem transfer_equations :
    let a := GJFlagHomology.physical A ev (n:=n) tw
    let b := GJDualStalk.bMatrix A ev hn tw
    let f := forward A ev hn tw
    let g := backward A ev hn tw
    let h := homA A ev hn tw
    let k := homB A ev hn tw
    b*f=f*a ∧ a*g=g*b ∧ a*h+h*a=1+g*f ∧ b*k+k*b=1+f*g := by
  have P := GJFlagTransfer.actual_pair A ev hn tw
  let a₀ := (aRetraction A ev (n:=n) tw).p * aPerturbation A ev tw * (aRetraction A ev tw).i
  have eq : a₀=GJFlagHomology.physical A ev (n:=n) tw := GJHorizontalMaps.physical_boundary A ev tw
  change GJDualStalk.bMatrix A ev hn tw * forward A ev hn tw=forward A ev hn tw*a₀ ∧
    a₀*backward A ev hn tw=backward A ev hn tw*GJDualStalk.bMatrix A ev hn tw ∧
    a₀*homA A ev hn tw+homA A ev hn tw*a₀=1+backward A ev hn tw*forward A ev hn tw ∧
    GJDualStalk.bMatrix A ev hn tw*homB A ev hn tw+homB A ev hn tw*GJDualStalk.bMatrix A ev hn tw=
      1+forward A ev hn tw*backward A ev hn tw at P
  rw [eq] at P
  exact P

omit [Fintype Q] in
theorem physical_degree :
    HasDegree (GJFlagHomology.physical A ev (n:=n) tw) (aGrade A ev tw) (aGrade A ev tw) (-1) := by
  intro x y nz
  have h := boundary_support A ev tw _ _ nz
  have g : rank A ev y.1=rank A ev x.1+1 := rank_step A ev h
  unfold aGrade
  omega

theorem dual_degree :
    HasDegree (GJDualStalk.bMatrix A ev hn tw) (bGrade A ev tw) (bGrade A ev tw) (-1) := by
  rintro ⟨b,x⟩ ⟨a,y⟩ nz
  have e : Step A ev a b := by
    by_contra ne
    exact nz (congrFun (congrFun (GJDualStalk.b_block_nonincident A ev hn tw b a ne) x) y)
  have h := rank_step A ev e
  change (4:ℤ)-rank A ev b=(4:ℤ)-rank A ev a+(-1)
  omega

end
end MemoryProofs.GJFlagDegree

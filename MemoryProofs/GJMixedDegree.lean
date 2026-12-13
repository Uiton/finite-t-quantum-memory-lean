import MemoryProofs.GJMixedTransfer

namespace MemoryProofs.GJMixedDegree
open Matrix NumberField CSSMatrixDegree CSSFlagContraction
open GJFaces GJFaceGeometry GJHorizontalMaps GJMixedActual GJCoefficients GJAnchoredFibers
open GJLocalFlagDegree
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1 ≤ n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

local notation "S" => StalkIndex A ev (n:=n) mode tw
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

def aGrade (x : BA) : ℤ := rank A ev x.1

def bGrade (x : BB) : ℤ := 4-(rank A ev x.1 : ℤ)

def upperGrade (x : XA) : ℤ :=
  (rank A ev x.1 : ℤ) - GJFlagRetraction.lowerRank A ev S x

def anchorGrade (x : XB) : ℤ :=
  4-(rank A ev x.1 : ℤ)-GJMixedVertical.grade A ev mode tw x

def aRetraction := GJFlagRetraction.contraction A ev S 𝔽
def bRetraction := GJMixedVertical.vContract A ev hn mode tw

def aPerturbation := GJFlagRetraction.verticalChart A ev S 𝔽 (GJMixedActual.boundary A ev mode tw)
def bPerturbation := GJMixedVertical.H A ev (n:=n) mode tw

def changeChart := GJMixedTransfer.toUpper A ev (n:=n) mode tw

omit [Fintype (Table A ev n)] in
theorem grade_change (x : XB) :
    upperGrade A ev mode tw (changeChart A ev mode tw x) = anchorGrade A ev mode tw x := by
  have e := GJMixedTransfer.toUpper_flag A ev mode tw x
  have l := congrArg (fun v : GJHorizontal.Flag A ev S => rank A ev v.val.1) e
  have u := congrArg (fun v : GJHorizontal.Flag A ev S => rank A ev v.val.2.1) e
  change GJFlagRetraction.lowerRank A ev S (changeChart A ev mode tw x)=rank A ev x.1 at l
  change rank A ev (changeChart A ev mode tw x).1=rank A ev x.2.1.val at u
  unfold upperGrade anchorGrade GJMixedVertical.grade
  rw [u,l]
  have bound : rank A ev x.2.1.val≤4 := rank_bound A ev _
  omega

theorem a_inclusion_degree :
    HasDegree (aRetraction A ev (n:=n) mode tw).i (upperGrade A ev mode tw) (aGrade A ev mode tw) 0 := by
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
    HasDegree (aRetraction A ev (n:=n) mode tw).p (aGrade A ev mode tw) (upperGrade A ev mode tw) 0 := by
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
    HasDegree (aRetraction A ev (n:=n) mode tw).h (upperGrade A ev mode tw) (upperGrade A ev mode tw) 1 :=
  horizontal_global_h A ev 𝔽 S

omit [Fintype Q] in
theorem a_perturbation_degree :
    HasDegree (aPerturbation A ev (n:=n) mode tw) (upperGrade A ev mode tw) (upperGrade A ev mode tw) (-1) := by
  intro x y nz
  obtain ⟨l,u⟩ := GJFlagRetraction.vertical_chart_support A ev S 𝔽 (GJMixedActual.boundary A ev mode tw)
    (boundary_support A ev mode tw) x y nz
  change (rank A ev x.1 : ℤ)-GJFlagRetraction.lowerRank A ev S x =
    (rank A ev y.1 : ℤ)-GJFlagRetraction.lowerRank A ev S y+(-1)
  change rank A ev y.1=rank A ev x.1+1 at u
  omega

theorem b_inclusion_degree :
    HasDegree (bRetraction A ev hn mode tw).i (anchorGrade A ev mode tw) (bGrade A ev mode tw) 0 := by
  rintro ⟨a,x⟩ ⟨b,y⟩ nz
  change blockDiagonal' (fun a : Q => (GJMixedRetraction.onFiber A ev a hn mode tw).i) ⟨a,x⟩ ⟨b,y⟩≠0 at nz
  by_cases e : a=b
  · subst b
    have g := GJMixedVertical.base_grade A ev hn mode tw ⟨a,x⟩ ⟨a,y⟩ nz
    change 4-(rank A ev a : ℤ)-GJMixedVertical.grade A ev mode tw ⟨a,x⟩=
      4-(rank A ev a : ℤ)+0
    simp [g]
  · exact (nz (blockDiagonal'_apply_ne _ _ _ e)).elim

theorem b_projection_degree :
    HasDegree (bRetraction A ev hn mode tw).p (bGrade A ev mode tw) (anchorGrade A ev mode tw) 0 := by
  rintro ⟨b,y⟩ ⟨a,x⟩ nz
  change blockDiagonal' (fun a : Q => (GJMixedRetraction.onFiber A ev a hn mode tw).p) ⟨b,y⟩ ⟨a,x⟩≠0 at nz
  by_cases e : b=a
  · subst b
    rw [blockDiagonal'_apply_eq] at nz
    have p := (GJMixedRetraction.anchored_exact A ev a hn mode tw).p y x nz
    change 0=(GJMixedRetraction.gradeOnFiber A ev a hn mode tw x : ℤ)+0 at p
    rw [GJMixedRetraction.grade_formula] at p
    change 4-(rank A ev a : ℤ)=4-(rank A ev a : ℤ)-((4-rank A ev x.1.val : ℕ) : ℤ)+0
    omega
  · exact (nz (blockDiagonal'_apply_ne _ _ _ e)).elim

theorem b_homotopy_degree :
    HasDegree (bRetraction A ev hn mode tw).h (anchorGrade A ev mode tw) (anchorGrade A ev mode tw) 1 := by
  rintro ⟨a,x⟩ ⟨b,y⟩ nz
  change blockDiagonal' (fun a : Q => (GJMixedRetraction.onFiber A ev a hn mode tw).h) ⟨a,x⟩ ⟨b,y⟩≠0 at nz
  by_cases e : a=b
  · subst b
    rw [blockDiagonal'_apply_eq] at nz
    have h := (GJMixedRetraction.anchored_exact A ev a hn mode tw).h x y nz
    change (GJMixedRetraction.gradeOnFiber A ev a hn mode tw x : ℤ)=
      (GJMixedRetraction.gradeOnFiber A ev a hn mode tw y : ℤ)+(-1) at h
    rw [GJMixedRetraction.grade_formula,GJMixedRetraction.grade_formula] at h
    change 4-(rank A ev a : ℤ)-((4-rank A ev x.1.val : ℕ) : ℤ) =
      4-(rank A ev a : ℤ)-((4-rank A ev y.1.val : ℕ) : ℤ)+1
    omega
  · exact (nz (blockDiagonal'_apply_ne _ _ _ e)).elim

omit [Fintype Q] in
theorem b_perturbation_degree :
    HasDegree (bPerturbation A ev (n:=n) mode tw) (anchorGrade A ev mode tw) (anchorGrade A ev mode tw) (-1) := by
  intro x y nz
  obtain ⟨g,r⟩ := GJMixedVertical.horizontal_grade A ev mode tw x y nz
  change rank A ev x.1=rank A ev y.1+1 at r
  unfold anchorGrade
  omega


def seriesA : Matrix XA XA 𝔽 :=
  ∑ j ∈ Finset.range 5, (aPerturbation A ev mode tw * (aRetraction A ev mode tw).h)^j

def seriesB : Matrix XB XB 𝔽 :=
  ∑ j ∈ Finset.range 5, (bPerturbation A ev mode tw * (bRetraction A ev hn mode tw).h)^j

theorem seriesA_degree :
    HasDegree (seriesA A ev (n:=n) mode tw) (upperGrade A ev mode tw) (upperGrade A ev mode tw) 0 := by
  have h : HasDegree (aPerturbation A ev mode tw * (aRetraction A ev (n:=n) mode tw).h)
      (upperGrade A ev mode tw) (upperGrade A ev mode tw) 0 :=
    (a_perturbation_degree A ev mode tw).mul (a_homotopy_degree A ev mode tw)
  exact HasDegree.sum _ (fun j _ => h.pow_zero_degree j)

theorem seriesB_degree :
    HasDegree (seriesB A ev hn mode tw) (anchorGrade A ev mode tw) (anchorGrade A ev mode tw) 0 := by
  have h : HasDegree (bPerturbation A ev mode tw * (bRetraction A ev hn mode tw).h)
      (anchorGrade A ev mode tw) (anchorGrade A ev mode tw) 0 :=
    (b_perturbation_degree A ev mode tw).mul (b_homotopy_degree A ev hn mode tw)
  exact HasDegree.sum _ (fun j _ => h.pow_zero_degree j)

def iA : Matrix XB BA 𝔽 :=
  (aRetraction A ev mode tw).i.submatrix (changeChart A ev mode tw) (Equiv.refl BA)

def pA : Matrix BA XB 𝔽 :=
  let P : Matrix BA XA 𝔽 := (aRetraction A ev (n:=n) mode tw).p * seriesA A ev (n:=n) mode tw
  P.submatrix (Equiv.refl BA) (changeChart A ev (n:=n) mode tw)

def hA : Matrix XB XB 𝔽 :=
  let P : Matrix XA XA 𝔽 := (aRetraction A ev (n:=n) mode tw).h * seriesA A ev (n:=n) mode tw
  P.submatrix (changeChart A ev (n:=n) mode tw) (changeChart A ev (n:=n) mode tw)

def pB : Matrix BB XB 𝔽 := (bRetraction A ev hn mode tw).p * seriesB A ev hn mode tw

def hB : Matrix XB XB 𝔽 := (bRetraction A ev hn mode tw).h * seriesB A ev hn mode tw

theorem iA_degree : HasDegree (iA A ev (n:=n) mode tw) (anchorGrade A ev mode tw) (aGrade A ev mode tw) 0 := by
  intro x y nz
  have h := a_inclusion_degree A ev mode tw (changeChart A ev mode tw x) y nz
  rw [grade_change A ev mode tw x] at h
  exact h

theorem pA_degree : HasDegree (pA A ev (n:=n) mode tw) (aGrade A ev mode tw) (anchorGrade A ev mode tw) 0 := by
  intro x y nz
  have h := (a_projection_degree A ev mode tw).mul (seriesA_degree A ev mode tw) x (changeChart A ev mode tw y) nz
  rw [grade_change A ev mode tw y] at h
  exact h

theorem hA_degree : HasDegree (hA A ev (n:=n) mode tw) (anchorGrade A ev mode tw) (anchorGrade A ev mode tw) 1 := by
  intro x y nz
  have h := (a_homotopy_degree A ev mode tw).mul (seriesA_degree A ev mode tw)
    (changeChart A ev mode tw x) (changeChart A ev mode tw y) nz
  rw [grade_change A ev mode tw x,grade_change A ev mode tw y] at h
  exact h

theorem pB_degree : HasDegree (pB A ev hn mode tw) (bGrade A ev mode tw) (anchorGrade A ev mode tw) 0 :=
  (b_projection_degree A ev hn mode tw).mul (seriesB_degree A ev hn mode tw)

theorem hB_degree : HasDegree (hB A ev hn mode tw) (anchorGrade A ev mode tw) (anchorGrade A ev mode tw) 1 :=
  (b_homotopy_degree A ev hn mode tw).mul (seriesB_degree A ev hn mode tw)

def forward : Matrix BB BA 𝔽 := pB A ev hn mode tw * iA A ev mode tw
def backward : Matrix BA BB 𝔽 := pA A ev mode tw * (bRetraction A ev hn mode tw).i
def homA : Matrix BA BA 𝔽 := pA A ev mode tw * hB A ev hn mode tw * iA A ev mode tw
def homB : Matrix BB BB 𝔽 := pB A ev hn mode tw * hA A ev mode tw * (bRetraction A ev hn mode tw).i

theorem forward_degree : HasDegree (forward A ev hn mode tw) (bGrade A ev mode tw) (aGrade A ev mode tw) 0 :=
  (pB_degree A ev hn mode tw).mul (iA_degree A ev mode tw)

theorem backward_degree : HasDegree (backward A ev hn mode tw) (aGrade A ev mode tw) (bGrade A ev mode tw) 0 :=
  (pA_degree A ev mode tw).mul (b_inclusion_degree A ev hn mode tw)

theorem homA_degree : HasDegree (homA A ev hn mode tw) (aGrade A ev mode tw) (aGrade A ev mode tw) 1 :=
  ((pA_degree A ev mode tw).mul (hB_degree A ev hn mode tw)).mul (iA_degree A ev mode tw)

theorem homB_degree : HasDegree (homB A ev hn mode tw) (bGrade A ev mode tw) (bGrade A ev mode tw) 1 :=
  ((pB_degree A ev hn mode tw).mul (hA_degree A ev mode tw)).mul (b_inclusion_degree A ev hn mode tw)

theorem forward_complement (a : BB) (q : BA) (h : forward A ev hn mode tw a q≠0) :
    rank A ev q.1=4-rank A ev a.1 := by
  have h := forward_degree A ev hn mode tw a q h
  change (4:ℤ)-rank A ev a.1=(rank A ev q.1 : ℤ)+0 at h
  omega

theorem backward_complement (q : BA) (a : BB) (h : backward A ev hn mode tw q a≠0) :
    rank A ev q.1=4-rank A ev a.1 := by
  have h := backward_degree A ev hn mode tw q a h
  change (rank A ev q.1 : ℤ)=(4:ℤ)-rank A ev a.1+0 at h
  omega

/-- The four matrices just graded are the original transfers and
homotopies, with the actual physical and dual-stalk differentials. -/
theorem transfer_equations :
    let a := GJMixedTransfer.physical A ev (n:=n) mode tw
    let b := GJMixedTransfer.dualMatrix A ev hn mode tw
    let f := forward A ev hn mode tw
    let g := backward A ev hn mode tw
    let h := homA A ev hn mode tw
    let k := homB A ev hn mode tw
    b*f=f*a ∧ a*g=g*b ∧ a*h+h*a=1+g*f ∧ b*k+k*b=1+f*g := by
  have P := GJMixedTransfer.actual_pair A ev hn mode tw
  let a₀ := (aRetraction A ev (n:=n) mode tw).p * aPerturbation A ev mode tw * (aRetraction A ev mode tw).i
  have eq : a₀=GJMixedTransfer.physical A ev (n:=n) mode tw := GJMixedTransfer.physical_boundary A ev mode tw
  change GJMixedTransfer.dualMatrix A ev hn mode tw * forward A ev hn mode tw=forward A ev hn mode tw*a₀ ∧
    a₀*backward A ev hn mode tw=backward A ev hn mode tw*GJMixedTransfer.dualMatrix A ev hn mode tw ∧
    a₀*homA A ev hn mode tw+homA A ev hn mode tw*a₀=1+backward A ev hn mode tw*forward A ev hn mode tw ∧
    GJMixedTransfer.dualMatrix A ev hn mode tw*homB A ev hn mode tw+homB A ev hn mode tw*GJMixedTransfer.dualMatrix A ev hn mode tw=
      1+forward A ev hn mode tw*backward A ev hn mode tw at P
  rw [eq] at P
  exact P

omit [Fintype Q] in
theorem physical_degree :
    HasDegree (GJMixedTransfer.physical A ev (n:=n) mode tw) (aGrade A ev mode tw) (aGrade A ev mode tw) (-1) := by
  intro x y nz
  have h := boundary_support A ev mode tw _ _ nz
  have g : rank A ev y.1=rank A ev x.1+1 := rank_step A ev h
  unfold aGrade
  omega

theorem dual_degree :
    HasDegree (GJMixedTransfer.dualMatrix A ev hn mode tw)
      (bGrade A ev mode tw) (bGrade A ev mode tw) (-1) :=
  ((b_projection_degree A ev hn mode tw).mul (b_perturbation_degree A ev mode tw)).mul
    (b_inclusion_degree A ev hn mode tw)

end
end MemoryProofs.GJMixedDegree

import MemoryProofs.GJHorizontalFiber

namespace MemoryProofs.GJFlagRetraction
open GJBase GJFaces GJFaceGeometry GJFaceFlags GJHorizontal GJHorizontalFiber GJCubical
open Matrix NumberField CSSFlagContraction CSSFlagGeometry
open scoped BigOperators Classical Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000

universe u w v
variable {K : Type u} {I : Type w} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}

theorem rank_chart (q : Table A ev n) (s : Free A ev q → Option Bool) :
    rank A ev (subface A ev q s).val = ∑ i : Free A ev q, edgeGrade (s i) := by
  let p := (subface A ev q s).val
  have eq : shape A ev p=combine (shape A ev q) (extend A ev q s) := shape_lower A ev _ _
  have tests (j : I) :
      shape A ev p j=none ↔ ∃ h : shape A ev q j=none, s ⟨j,h⟩=none := by
    rw [eq]
    by_cases h : shape A ev q j=none
    · simp [combine,extend,h]
    · have hz : combine (shape A ev q) (extend A ev q s) j≠none := by
        cases e : shape A ev q j with
        | none => exact (h e).elim
        | some b => simp [combine,e]
      exact ⟨fun h => (hz h).elim,fun ⟨h',_⟩ => (h h').elim⟩
  let b : Free A ev p ≃ {i : Free A ev q // s i=none} :=
    { toFun := fun x =>
        let hx := (tests x.val).mp x.property
        ⟨⟨x.val,hx.choose⟩,hx.choose_spec⟩
      invFun := fun x => ⟨x.val.val,(tests x.val.val).mpr ⟨x.val.property,x.property⟩⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (Subtype.ext rfl) }
  have h : rank A ev p=Fintype.card (Free A ev p) := by
    simp only [rank,directions,Fintype.card_subtype]
  change rank A ev p=_
  rw [h,Fintype.card_congr b,Fintype.card_subtype,Finset.card_filter]
  rfl


variable (S : Table A ev n → Type v)

def Coords : Type (max u w v) := @Sigma (Table A ev n) (fun q : Table A ev n => Coordinates A ev (n:=n) q (S q))
def Retained : Type (max u w v) := @Sigma (Table A ev n) (fun q : Table A ev n => Fin 1 × S q)

def flags : Coords A ev (n:=n) S ≃ Flag A ev (n:=n) S where
  toFun x :=
    ⟨((subface A ev x.1 x.2.1).val,⟨x.1,x.2.2⟩),(subface A ev x.1 x.2.1).property⟩
  invFun x :=
    ⟨x.val.2.1,(subfaceChart A ev x.val.2.1).symm ⟨x.val.1,x.property⟩,x.val.2.2⟩
  left_inv := by
    rintro ⟨q,s,a⟩
    have h := (subfaceChart A ev q).symm_apply_apply s
    exact congrArg (fun t => (⟨q,t,a⟩ : Coords A ev (n:=n) S)) h
  right_inv := by
    rintro ⟨⟨p,q,a⟩,hp⟩
    have h := (subfaceChart A ev q).apply_symm_apply ⟨p,hp⟩
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h) rfl)

variable (F : Type*) [Field F] [CharP F 2]
variable [Fintype (Table A ev n)] [∀ q, Fintype (S q)]

local instance coordsFintype : Fintype (Coords A ev (n:=n) S) :=
  inferInstanceAs (Fintype (Σ q : Table A ev n, Coordinates A ev (n:=n) q (S q)))

local instance coordsDecidableEq : DecidableEq (Coords A ev (n:=n) S) :=
  inferInstanceAs (DecidableEq (Σ q : Table A ev n, Coordinates A ev (n:=n) q (S q)))

local instance retainedDecidableEq : DecidableEq (Retained A ev (n:=n) S) :=
  inferInstanceAs (DecidableEq (Σ q : Table A ev n, Fin 1 × S q))

local instance retainedFintype : Fintype (Retained A ev (n:=n) S) := inferInstanceAs (Fintype (Σ q : Table A ev n, Fin 1 × S q))

def contraction : CSSFlagContraction.Data F (Coords A ev (n:=n) S) (Retained A ev (n:=n) S) :=
  assemble (T:=Table A ev n) (P:=fun q : Table A ev n => Coordinates A ev (n:=n) q (S q))
    (Q:=fun q : Table A ev n => Fin 1 × S q) (fun q : Table A ev n => atFace A ev (n:=n) q F (S q))

theorem differential :
    (contraction A ev S F).d =
      (horizontal A ev F (n:=n) (S:=S)).submatrix (flags A ev (n:=n) S) (flags A ev S) := by
  ext x y
  rcases x with ⟨q,s,a⟩
  rcases y with ⟨r,t,b⟩
  change blockDiagonal' (fun q : Table A ev n => (atFace A ev q F (S q)).d) ⟨q,s,a⟩ ⟨r,t,b⟩ =
    horizontal A ev F (n:=n) (S:=S) (flags A ev S ⟨q,s,a⟩) (flags A ev S ⟨r,t,b⟩)
  by_cases hr : q=r
  · subst r
    rw [blockDiagonal'_apply_eq,entries,horizontal_entry]
    simp [flags]
  · rw [blockDiagonal'_apply_ne _ _ _ hr,horizontal_entry]
    have nz : (⟨q,a⟩ : Sigma S)≠⟨r,b⟩ := fun e => hr (congrArg Sigma.fst e)
    change _ = if _ ∧ (⟨q,a⟩ : Sigma S)=⟨r,b⟩ then _ else _
    simp [nz]

theorem retained_count : Fintype.card (Retained A ev (n:=n) S)=∑ q, Fintype.card (S q) := by
  change Fintype.card (Σ q : Table A ev n, Fin 1 × S q)=_
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,one_mul]

def lowerRank (x : Coords A ev (n:=n) S) : ℕ :=
  rank A ev (subface A ev x.1 x.2.1).val

def upperRank (x : Coords A ev (n:=n) S) : ℕ :=
  rank A ev x.1

theorem hom_support (x y : Coords A ev (n:=n) S)
    (nz : (contraction A ev S F).h x y≠0) :
    lowerRank A ev S x < lowerRank A ev S y ∧ upperRank A ev S x=upperRank A ev S y := by
  rcases x with ⟨p,s,a⟩
  rcases y with ⟨q,t,b⟩
  change blockDiagonal' (fun x : Table A ev n => (atFace A ev x F (S x)).h)
    ⟨p,s,a⟩ ⟨q,t,b⟩ ≠ 0 at nz
  by_cases eq : p=q
  · subst q
    rw [blockDiagonal'_apply_eq] at nz
    have h := (GJHorizontalFiber.graded A ev p F (S p)).hom (s,a) (t,b) nz
    exact ⟨by simpa only [lowerRank,rank_chart] using h,rfl⟩
  · exact (nz (blockDiagonal'_apply_ne _ _ _ eq)).elim

theorem retraction_support (x : Coords A ev (n:=n) S) (y : Retained A ev (n:=n) S)
    (nz : (contraction A ev S F).i x y≠0) :
    lowerRank A ev S x=0 := by
  rcases x with ⟨p,s,a⟩
  rcases y with ⟨q,b⟩
  change blockDiagonal' (fun x : Table A ev n => (atFace A ev x F (S x)).i)
    ⟨p,s,a⟩ ⟨q,b⟩ ≠ 0 at nz
  by_cases eq : p=q
  · subst q
    rw [blockDiagonal'_apply_eq] at nz
    have h := (GJHorizontalFiber.graded A ev p F (S p)).base (s,a) b nz
    simpa only [lowerRank,rank_chart] using h
  · exact (nz (blockDiagonal'_apply_ne _ _ _ eq)).elim

/-- The quotient-wide horizontal contraction is graded by the actual
lower rank and its homotopy stays over each fixed upper face. -/
theorem graded : Graded (contraction A ev S F) (lowerRank A ev S) :=
  ⟨fun x y h => (hom_support A ev S F x y h).1,retraction_support A ev S F⟩

def verticalChart (D : Matrix (Sigma S) (Sigma S) F) :
    Matrix (Coords A ev (n:=n) S) (Coords A ev (n:=n) S) F :=
  (vertical A ev F D).submatrix (flags A ev S) (flags A ev S)

omit [CharP F 2] [Fintype (Table A ev n)] [∀ q, Fintype (S q)] in
theorem vertical_chart_support (D : Matrix (Sigma S) (Sigma S) F)
    (support : ∀ i j, D i j≠0 → Step A ev i.1 j.1)
    (x y : Coords A ev (n:=n) S) (nz : verticalChart A ev S F D x y≠0) :
    lowerRank A ev S x=lowerRank A ev S y ∧ upperRank A ev S y=upperRank A ev S x+1 := by
  have h := vertical_support A ev F D support (flags A ev S x) (flags A ev S y) nz
  exact ⟨congrArg (rank A ev) h.1,h.2⟩

/-- The upper-face rank bounds the finite perturbation on quotient flags.
For four directions the inverse runs over five powers. -/
theorem induced (D : Matrix (Sigma S) (Sigma S) F)
    (square : D*D=0) (support : ∀ i j, D i j≠0 → Step A ev i.1 j.1)
    [Nonempty (Coords A ev (n:=n) S)] :
    let x := contraction A ev S F
    let V := verticalChart A ev S F D
    let b := x.p*V*x.i
    let W := ∑ j ∈ Finset.range (Fintype.card I+1), (V*x.h)^j
    let P := x.p*W
    let J := x.h*W
    let D' := x.d+V
    b*b=0 ∧ P*x.i=1 ∧ D'*x.i=x.i*b ∧ P*D'=b*P ∧ D'*J+J*D'=1+x.i*P := by
  obtain ⟨_,vv,hv⟩ := flag_equations A ev F D square support
  have d2 : verticalChart A ev S F D * verticalChart A ev S F D=0 := by
    simp only [verticalChart,submatrix_mul_equiv,vv,Matrix.submatrix_zero]
    rfl
  have comm : (contraction A ev S F).d * verticalChart A ev S F D=
      verticalChart A ev S F D * (contraction A ev S F).d := by
    rw [differential]
    simp only [verticalChart,submatrix_mul_equiv,hv]
  refine CSSFlagGeometry.induced (contraction A ev S F) (verticalChart A ev S F D)
    d2 comm (lowerRank A ev S) (upperRank A ev S) (Fintype.card I)
    (fun x => rank_bound A ev x.1) ?_ (hom_support A ev S F) (retraction_support A ev S F)
  intro x y nz
  obtain ⟨g,e⟩ := vertical_chart_support A ev S F D support x y nz
  exact ⟨g,by omega⟩

omit [Fintype (Table A ev n)] in
/-- The retained horizontal coordinates carry one copy of each
tensor stalk on the positive congruence quotient. -/
theorem retained_gj (hn : 1 ≤ n) (h : I → ℕ) :
    letI := tableFintype A ev hn
    Fintype.card (Retained A ev (fun q : Table A ev n => FaceIndex A ev q h)) =
      ∑ q : Table A ev n, ∏ i, (faceDegree A ev q h i+1) := by
  letI := tableFintype A ev hn
  rw [retained_count]
  simp only [faceIndex_card]

end
end MemoryProofs.GJFlagRetraction

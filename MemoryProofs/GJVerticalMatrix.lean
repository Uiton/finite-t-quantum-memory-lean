import MemoryProofs.GJStalkBlocks

namespace MemoryProofs.GJVerticalMatrix
open Matrix NumberField MulAction
open GJBase GJLocal GJActual GJTree GJDescent GJFaces GJFaceGeometry GJRows GJTransport
open GJStalkBlocks GJCoefficients GJStalk GJThree GJQuaternion
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I] {d : I → ℕ}
  (A : Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}

local notation "P" => GJActual.places A ev

def frame (q : Table A ev n) : Frames A := q.out.property.choose

omit [DecidableEq I] in
theorem frame_face (q : Table A ev n) :
    q.out=make A ev (frame A ev q) (shape A ev q) := by
  obtain ⟨m,hm⟩ := q.out.property.choose_spec
  have e : q.out=make A ev (frame A ev q) m := Subtype.ext hm
  have e' : shape A ev q=m := by
    rw [← q.out_eq]
    change liftShape A ev q.out=m
    rw [e,liftShape_make]
  rw [e',← e]

def displacement (q : Table A ev n) (m : Mask I) (i : I) :=
  changeFrame (frame A ev (lower A ev m q) i).val
    (loc (group A) (P i) n (shift A ev q m)) (frame A ev q i).val

omit [DecidableEq I] in
theorem fits (q : Table A ev n) (m : Mask I) (i : I) :
    Fits (P i) (displacement A ev q m i)
      (shape A ev (lower A ev m q) i) (shape A ev q i) := by
  let s := lower A ev m q
  have sh := congrFun (shape_lower A ev m q) i
  refine ⟨?_,det_change (group A) (P i) _ _ _,?_⟩
  · rw [sh]
    cases a : shape A ev q i <;> simp [combine,a]
  · intro c hc
    apply chart_fixed
    let b : I → Bool := fun _ => c
    have e := congrFun (congrArg Subtype.val (shift_spec A ev q m)) b
    change shift A ev q m • (lower A ev m q).out.val b =
      (restrict A ev m q.out).val b at e
    change _ = _ at e
    rw [show (lower A ev m q).out=make A ev (frame A ev s) (shape A ev s) from frame_face A ev s,
      frame_face A ev q,restrict_make] at e
    have u := congrFun e i
    change (shift A ev q m) • endpoint (P i) (frame A ev s i)
        (pin (shape A ev s) b i) =
      endpoint (P i) (frame A ev q i) (pin (combine (shape A ev q) m) b i) at u
    rw [show pin (shape A ev s) b i=c from hc,
      show pin (combine (shape A ev q) m) b i=c from by unfold pin; rw [← sh]; exact hc] at u
    exact carries (group A) (P i) _ _ _ _ u

abbrev Fib (h : I → ℕ) (q : Table A ev n) (i : I) :=
  BasisIndex (F:=fieldAt A i) (h i) (shape A ev q i)

abbrev StalkIndex (h : I → ℕ) (q : Table A ev n) := ∀ i, Fib A ev h q i

def blockAt (h : I → ℕ) (p q : Table A ev n) (g : (GJActual.group A).Gamma n) :
    Matrix (StalkIndex A ev h q) (StalkIndex A ev h p) (Coeff d) :=
  GJTensor.tensor (fun i => block (P i) (reduceAt A ev i) (residueEmbedding A i)
    (h i) (changeFrame (frame A ev p i).val (loc (group A) (P i) n g) (frame A ev q i).val)
    (shape A ev p i) (shape A ev q i))

theorem blockAt_comp (h : I → ℕ) (p q r : Table A ev n)
    (g j : (GJActual.group A).Gamma n)
    (hg : ∀ i, Fits (P i) (changeFrame (frame A ev p i).val (loc (group A) (P i) n g)
      (frame A ev q i).val) (shape A ev p i) (shape A ev q i))
    (hj : ∀ i, Fits (P i) (changeFrame (frame A ev q i).val (loc (group A) (P i) n j)
      (frame A ev r i).val) (shape A ev q i) (shape A ev r i)) :
    blockAt A ev h q r j * blockAt A ev h p q g = blockAt A ev h p r (j*g) := by
  unfold blockAt
  rw [GJTensor.tensor_mul]
  apply congrArg GJTensor.tensor
  funext i
  rw [block_comp (P i) (reduceAt A ev i) (residueEmbedding A i) (h i)
    (kill A ev i) _ _ _ _ _ (hg i) (hj i)]
  unfold changeFrame
  rw [map_mul]
  group

omit [DecidableEq I] in
theorem diagram_same (q : Table A ev n) (m l : Mask I)
    (e : lower A ev m q=lower A ev l q) :
    GJFaces.restrict A ev m q.out=GJFaces.restrict A ev l q.out := by
  have sh := congrArg (shape A ev) e
  rw [shape_lower,shape_lower] at sh
  rw [frame_face A ev q]
  rw [restrict_make,restrict_make,sh]

omit [DecidableEq I] in
theorem shift_same (hn : 1 ≤ n) (q : Table A ev n) (m l : Mask I)
    (e : lower A ev m q=lower A ev l q) :
    shift A ev q m=shift A ev q l := by
  apply shift_unique A ev hn
  rw [← e,shift_spec,diagram_same A ev q m l e]

def quotientBlock (h : I → ℕ) (p q : Table A ev n) (hp : Below A ev p q) :
    Matrix (StalkIndex A ev h q) (StalkIndex A ev h p) (Coeff d) :=
  blockAt A ev h p q (shift A ev q hp.choose)

omit [DecidableEq I] in
theorem quotientBlock_mask (hn : 1 ≤ n) (h : I → ℕ) (p q : Table A ev n)
    (hp : Below A ev p q) (m : Mask I) (e : p=lower A ev m q) :
    quotientBlock A ev h p q hp=blockAt A ev h p q (shift A ev q m) := by
  unfold quotientBlock
  rw [shift_same A ev hn q _ m (hp.choose_spec.symm.trans e)]

theorem quotientBlock_comp (hn : 1 ≤ n) (h : I → ℕ) (p q r : Table A ev n)
    (a : Below A ev p q) (b : Below A ev q r) (c : Below A ev p r) :
    quotientBlock A ev h q r b * quotientBlock A ev h p q a =
      quotientBlock A ev h p r c := by
  obtain ⟨m,eq⟩ := b
  subst q
  obtain ⟨l,ep⟩ := a
  subst p
  rw [quotientBlock_mask A ev hn h _ _ _ m rfl,quotientBlock_mask A ev hn h _ _ _ l rfl,
    blockAt_comp A ev h _ _ _ _ _ (fits A ev _ l) (fits A ev _ m),shift_comp A ev hn,
    quotientBlock_mask A ev hn h _ _ c (combine m l) (compose A ev m l r)]

section Differential

open GJHorizontal GJHorizontalFiber
local notation "Q" => Table A ev n
variable (hn : 1 ≤ n) (h : I → ℕ)

def coboundary : Matrix (Σ q : Q, StalkIndex A ev h q) (Σ q : Q, StalkIndex A ev h q) (Coeff d) :=
  fun q p => if e : Step A ev p.1 q.1 then
    quotientBlock A ev h p.1 q.1 (step_below A ev e) q.2 p.2 else 0

omit [DecidableEq I] in
theorem coboundary_support (q p : Σ q : Q, StalkIndex A ev h q)
    (ne : coboundary A ev h q p ≠ 0) : Step A ev p.1 q.1 := by
  by_contra! e
  apply ne
  exact dif_neg e

theorem coboundary_square (hn : 1 ≤ n) [Fintype Q] :
    coboundary A ev (n:=n) h * coboundary A ev h=0 := by
  ext r p
  rw [Matrix.mul_apply,Matrix.zero_apply,Fintype.sum_sigma]
  let val (q : Q) := ∑ t : StalkIndex A ev h q,
    coboundary A ev h r ⟨q,t⟩ * coboundary A ev h ⟨q,t⟩ p
  change ∑ q, val q=0
  have zero (q : Q) (e : ¬ (Step A ev p.1 q ∧ Step A ev q r.1)) : val q=0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_contra! nz
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
    exact e ⟨coboundary_support A ev h _ _ b,coboundary_support A ev h _ _ a⟩
  have path (q : Q) (e : Step A ev p.1 q) (f : Step A ev q r.1)
      (c : Below A ev p.1 r.1) : val q=quotientBlock A ev h p.1 r.1 c r.2 p.2 := by
    unfold val coboundary
    simp only [dif_pos e,dif_pos f]
    exact congrFun (congrFun
      (quotientBlock_comp A ev hn h p.1 q r.1 (step_below A ev e) (step_below A ev f) c)
      r.2) p.2
  by_cases yes : ∃ q : Q, Step A ev p.1 q ∧ Step A ev q r.1
  · obtain ⟨q,a,b⟩ := yes
    obtain ⟨s,ne,cs,ds,all⟩ := diamond A ev a b
    let c := below_trans A ev (step_below A ev a) (step_below A ev b)
    rw [← Finset.sum_subset (Finset.subset_univ ({s,q} : Finset Q)),Finset.sum_pair ne]
    · rw [path s cs ds c,path q a b c,← two_mul,show (2:Coeff d)=0 from CharP.cast_eq_zero _ 2,zero_mul]
    · intro t _ ht
      exact zero t (fun e => ht (by simpa [or_comm] using all t e.1 e.2))
  · exact Finset.sum_eq_zero (fun q _ => zero q (fun e => yes ⟨q,e⟩))

def boundary : Matrix (Σ q : Q, StalkIndex A ev h q) (Σ q : Q, StalkIndex A ev h q) (Coeff d) :=
  (coboundary A ev h)ᵀ

theorem boundary_square (hn : 1 ≤ n) [Fintype Q] :
    boundary A ev (n:=n) h * boundary A ev h=0 := by
  simp only [boundary,← Matrix.transpose_mul,coboundary_square A ev h hn,Matrix.transpose_zero]

omit [DecidableEq I] in
theorem boundary_support (q p : Σ q : Q, StalkIndex A ev h q)
    (ne : boundary A ev h q p≠0) : Step A ev q.1 p.1 :=
  coboundary_support A ev h p q ne

def indexEquiv (q : Q) (i : I) :
    Fib A ev h q i ≃ Fin (faceDegree A ev q h i+1) := by
  unfold Fib faceDegree
  generalize shape A ev q i=z
  cases z
  · exact Equiv.ofUnique Unit (Fin 1)
  · exact Equiv.refl _

def sameCoordinates (q : Q) : StalkIndex A ev h q ≃ FaceIndex A ev q h :=
  Equiv.piCongrRight (indexEquiv A ev h q)

end Differential

section TotalFlags

open GJFlagRetraction
open GJHorizontal (tableFintype)
attribute [local instance] GJFlagRetraction.coordsFintype GJFlagRetraction.retainedFintype
  GJFlagRetraction.coordsDecidableEq GJFlagRetraction.retainedDecidableEq
variable (h : I → ℕ)
variable [Fintype (Table A ev n)]

local notation "S" => fun q : Table A ev n => StalkIndex A ev h q
local notation "Q" => Table A ev n

omit [Fintype (Table A ev n)] in
/-- The local type used for the actual block and the horizontal tensor
stalk basis have equal cardinalities at every quotient face. -/
theorem local_card (q : Q) :
    Fintype.card (StalkIndex A ev h q)=∏ i, (GJHorizontalFiber.faceDegree A ev q h i+1) :=
  calc
    _ = Nat.card (GJHorizontalFiber.FaceIndex A ev q h) :=
      (Nat.card_eq_fintype_card.symm).trans (Nat.card_congr (sameCoordinates A ev h q))
    _ = _ := by
      rw [Nat.card_pi]
      apply Finset.prod_congr rfl
      intro i _
      rw [Nat.card_eq_fintype_card,Fintype.card_fin]

omit [DecidableEq I] in
instance stalkNonempty (h : I → ℕ) (q : Table A ev n) (i : I) :
    Nonempty (Fib A ev h q i) := by
  unfold Fib
  cases shape A ev q i with
  | none => exact ⟨()⟩
  | some b => exact ⟨(0 : Fin (degree (Fintype.card (fieldAt A i)) (h i) b+1))⟩

omit [DecidableEq I] in
theorem has_face (ev : ∀ i, Even (d i)) (n : ℕ) :
    Nonempty (Table A ev n) := by
  let e : Frames A := fun _ => ⟨1,by simp⟩
  exact ⟨GJDeck.orbit (group A) n (make A ev e (fun _ => none))⟩

open GJFlagRetraction

omit [DecidableEq I] in
instance coordsNonempty (h : I → ℕ) :
    Nonempty (Coords A ev (n:=n) (StalkIndex A ev h)) := by
  obtain ⟨q⟩ := has_face A ev n
  exact ⟨⟨q,fun _ => none,fun i => Classical.choice (stalkNonempty A ev h q i)⟩⟩

theorem total_square (hn : 1 ≤ n) (h : I → ℕ) :
    let T₀ := StalkIndex A ev (n:=n) h
    let x := contraction A ev T₀ (Coeff d)
    let V := verticalChart A ev T₀ (Coeff d) (boundary A ev h)
    (x.d + V) * (x.d + V) = 0 := by
  intro T₀ x V
  obtain ⟨_,vv,hv⟩ := GJHorizontal.flag_equations A ev (Coeff d)
    (boundary A ev h) (boundary_square A ev h hn) (boundary_support A ev h)
  have d2 : V*V=0 := by
    simp only [V,verticalChart,submatrix_mul_equiv,vv,Matrix.submatrix_zero]
    rfl
  have comm : x.d*V=V*x.d := by
    rw [show x.d=(contraction A ev T₀ (Coeff d)).d from rfl,differential]
    simp only [V,verticalChart,submatrix_mul_equiv,hv]
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,x.square,d2,zero_add,add_zero,comm]
  ext i j
  rw [Matrix.add_apply,← two_mul,show (2:Coeff d)=0 from CharP.cast_eq_zero _ 2,zero_mul]
  rfl

omit [Fintype (Table A ev n)] in
theorem retained_count_actual (hn : 1 ≤ n) (h : I → ℕ) :
    letI := GJHorizontal.tableFintype A ev (n:=n) hn
    Fintype.card (Retained A ev (n:=n) (StalkIndex A ev (n:=n) h)) =
      ∑ q : Table A ev n, ∏ i, (GJHorizontalFiber.faceDegree A ev q h i+1) := by
  letI := GJHorizontal.tableFintype A ev hn
  rw [retained_count]
  simp only [local_card]

/-- The actual transposed stalk restrictions meet both premises of the
flag perturbation theorem. The number of terms is five for four places. -/
theorem actual_induced (hn : 1 ≤ n) :
    let x := contraction A ev S (Coeff d)
    let V := verticalChart A ev S (Coeff d) (boundary A ev h)
    let b := x.p*V*x.i
    let W := ∑ j ∈ Finset.range (Fintype.card I+1), (V*x.h)^j
    let D := x.d+V
    b*b=0 ∧ (x.p*W)*x.i=1 ∧ D*x.i=x.i*b ∧ (x.p*W)*D=b*(x.p*W) ∧
      D*(x.h*W)+(x.h*W)*D=1+x.i*(x.p*W) :=
  GJFlagRetraction.induced A ev S (Coeff d) _ (boundary_square A ev h hn)
    (boundary_support A ev h)

end TotalFlags

end
end MemoryProofs.GJVerticalMatrix

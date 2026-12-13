import MemoryProofs.GJAnchorFrames

namespace MemoryProofs.GJAnchorTensor
open Matrix NumberField
open GJFaces GJFaceGeometry GJBase GJStalkBlocks GJStalk GJAnchorFrames
open GJAnchoredFaces GJAnchoredFibers GJVerticalMatrix GJAnchoredBlocks GJCoefficients
open GJRows GJActual GJTensor GJDescent
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

universe u w
variable {K : Type u} {I : Type w} [Field K] [NumberField K] [Fintype I] [DecidableEq I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (a : Table A ev n) (hn : 1 ≤ n) (tw : I → ℕ)

local notation "P" => GJActual.places A ev

abbrev At (i : I) :=
  Σ f : Factor A ev a i, BasisIndex (F:=fieldAt A i) (tw i) (factorShape A ev i f.val)

def chart : Fiber A ev (StalkIndex A ev tw) a ≃ (∀ i, At A ev a tw i) := by
  let e := upperProduct A ev hn a
  let T (i : I) (f : Factor A ev a i) :=
    BasisIndex (F:=fieldAt A i) (tw i) (factorShape A ev i f.val)
  let S := fun q : Upper A ev a => StalkIndex A ev tw q.val
  let D := fun g : (∀ i, Factor A ev a i) => ∀ i, T i (g i)
  have tr (s : Upper A ev a) : S s ≃ D (e s) :=
    Equiv.piCongrRight (fun i => Equiv.cast (congrArg (BasisIndex (F:=fieldAt A i) (tw i))
      (part_shape A ev a hn s i).symm))
  change (Σ q : Upper A ev a, S q) ≃ _
  refine (Equiv.sigmaCongr e tr).trans ?_
  exact
    { toFun := fun x i => ⟨x.1 i,x.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1,fun i => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [DecidableEq I] in
theorem chart_apply (p : Fiber A ev (StalkIndex A ev tw) a) (i : I) :
    chart A ev a hn tw p i=⟨part A ev a hn p.1 i,
      cast (congrArg (BasisIndex (F:=fieldAt A i) (tw i)) (part_shape A ev a hn p.1 i).symm) (p.2 i)⟩ :=
  rfl

instance atFinite (i : I) : Fintype (At A ev a tw i) := by
  let j := chartIndex A ev a i (t:=tw i)
  haveI : Finite (Choices (fieldAt A i) (tw i) (shape A ev a i)) := by
    cases shape A ev a i <;> unfold Choices <;> infer_instance
  letI := Fintype.ofFinite (Choices (fieldAt A i) (tw i) (shape A ev a i))
  exact Fintype.ofEquiv _ j.symm

def FactorStep {i : I} (f g : Factor A ev a i) : Prop :=
  factorShape A ev i f.val≠none ∧ factorShape A ev i g.val=none

def axisDiff (i : I) : Matrix (At A ev a tw i) (At A ev a tw i) (Coeff d) :=
  fun x y => if FactorStep A ev a x.1 y.1 then
    (block (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
      ((normalized A ev a i x.1).val⁻¹*(normalized A ev a i y.1).val)
      (factorShape A ev i x.1.val) (factorShape A ev i y.1.val))ᵀ x.2 y.2 else 0

omit [DecidableEq I] in
theorem topology_step (p q : Upper A ev a) :
    Step A ev p.val q.val ↔ ∃ j,
      FactorStep A ev a (part A ev a hn p j) (part A ev a hn q j) ∧
      ∀ i, i≠j → part A ev a hn p i=part A ev a hn q i := by
  constructor
  · rintro ⟨i,b,hq,he⟩
    let p' : Upper A ev a := ⟨lower A ev (GJFaceGeometry.one i b) q.val,he ▸ p.property⟩
    have eq : p=p' := Subtype.ext he
    refine ⟨i,⟨?_,(part_shape A ev a hn q i).trans hq⟩,?_⟩
    · rw [part_shape,he,shape_one A ev q.val i b hq,Function.update_self]
      exact Option.some_ne_none _
    · intro j hj
      rw [eq]
      exact Subtype.ext (lifted_unchanged A ev hn a q i j hj b p'.property)
  · rintro ⟨i,⟨hp,hq⟩,other⟩
    rw [part_shape A ev a hn p i] at hp
    rw [part_shape A ev a hn q i] at hq
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hp
    let l := GJFaceGeometry.one i b
    let s := (anchorChart A ev hn a).symm q
    let t := (anchorChart A ev hn a).symm p
    have eq : restrict A ev l s.val=t.val := by
      rw [frame_lifts A ev hn a q,frame_lifts A ev hn a p,restrict_make]
      apply Subtype.ext
      funext c j
      by_cases hj : j=i
      · subst j
        -- A pinned factor above the anchor is its unique anchored vertex.
        have ha : shape A ev a i=some b := by
          have h := congrFun (shape_lower A ev (shape A ev a) p.val) i
          rw [anchor_restriction A ev a p] at h
          simpa [combine,hb] using h
        have ep := (part A ev a hn p i).property.2 b
        have eqQ := (part A ev a hn q i).property.2 b
        simp only [ha,Option.getD_some] at ep eqQ
        change endpoint (P i) (liftedFrame A ev a q i)
          (pin (combine (shape A ev q.val) l) c i)=
          endpoint (P i) (liftedFrame A ev a p i) (pin (shape A ev p.val) c i)
        have H := eqQ.trans ep.symm
        rw [part_lifted A ev a hn p i,part_lifted A ev a hn q i] at H
        simpa [l,GJFaceGeometry.one,pin,combine,hq,hb,factorFace] using H
      · have E := congrFun (congrArg Subtype.val (other j hj)) (c j)
        rw [part_lifted A ev a hn p j,part_lifted A ev a hn q j] at E
        change endpoint (P j) (liftedFrame A ev a q j)
          (pin (combine (shape A ev q.val) l) c j)=
          endpoint (P j) (liftedFrame A ev a p j) (pin (shape A ev p.val) c j)
        cases e : shape A ev q.val j <;> simpa [pin,combine,l,GJFaceGeometry.one,hj,e,factorFace] using E.symm
    refine ⟨i,b,hq,?_⟩
    have e₁ : GJDeck.orbit (GJActual.group A) n t.val=p.val :=
      congrArg Subtype.val ((anchorChart A ev hn a).apply_symm_apply p)
    have e₂ : GJDeck.orbit (GJActual.group A) n s.val=q.val :=
      congrArg Subtype.val ((anchorChart A ev hn a).apply_symm_apply q)
    rw [← e₁,← e₂,restriction,eq]

def atomBlock {i : I} (f g : Factor A ev a i) :
    Matrix (BasisIndex (F:=fieldAt A i) (tw i) (factorShape A ev i f.val))
      (BasisIndex (F:=fieldAt A i) (tw i) (factorShape A ev i g.val)) (Coeff d) :=
  (block (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
      ((normalized A ev a i f).val⁻¹*(normalized A ev a i g).val)
      (factorShape A ev i f.val) (factorShape A ev i g.val))ᵀ

def atomEntry {i : I} (f g : At A ev a tw i) : Coeff d :=
  atomBlock A ev a tw f.1 g.1 f.2 g.2

omit [DecidableEq I] in
theorem atomEntry_same {i : I} (f g : At A ev a tw i) (h : f.1=g.1) :
    atomEntry A ev a tw f g = (1 : Matrix (At A ev a tw i) (At A ev a tw i) (Coeff d)) f g := by
  rcases f with ⟨f,x⟩
  rcases g with ⟨g,y⟩
  change f=g at h
  subst g
  unfold atomEntry atomBlock
  simp only [inv_mul_cancel,identity,Matrix.transpose_one]
  simp [Matrix.one_apply,Sigma.mk.inj_iff]

omit [DecidableEq I] in
theorem axis_value {i : I} (f g : At A ev a tw i) :
    axisDiff A ev a tw i f g=if FactorStep A ev a f.1 g.1 then atomEntry A ev a tw f g else 0 := rfl

omit [DecidableEq I] in
theorem entry_cast {i : I} (f g : Factor A ev a i) (s t : Option Bool)
    (hs : factorShape A ev i f.val=s) (ht : factorShape A ev i g.val=t)
    (x : BasisIndex (F:=fieldAt A i) (tw i) s)
    (y : BasisIndex (F:=fieldAt A i) (tw i) t) :
    (block (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
      ((normalized A ev a i f).val⁻¹*(normalized A ev a i g).val) s t)ᵀ x y =
      atomEntry A ev a tw
        ⟨f,cast (congrArg (BasisIndex (F:=fieldAt A i) (tw i)) hs.symm) x⟩
        ⟨g,cast (congrArg (BasisIndex (F:=fieldAt A i) (tw i)) ht.symm) y⟩ := by
  subst s
  subst t
  rfl

omit [DecidableEq I] in
theorem normalized_entry (p q : Fiber A ev (StalkIndex A ev tw) a) :
    normalBlock A ev a hn tw p.1 q.1 p.2 q.2 =
      ∏ i, atomEntry A ev a tw (chart A ev a hn tw p i) (chart A ev a hn tw q i) := by
  apply Finset.prod_congr rfl
  intro i _
  rw [chart_apply,chart_apply]
  exact entry_cast A ev a tw _ _ _ _ (part_shape A ev a hn p.1 i)
    (part_shape A ev a hn q.1 i) (p.2 i) (q.2 i)

def axesSum : Matrix (∀ i, At A ev a tw i) (∀ i, At A ev a tw i) (Coeff d) :=
  ∑ i, oneAxis (axisDiff A ev a tw) i

theorem sum_normalized (p q : Fiber A ev (StalkIndex A ev tw) a) :
    axesSum A ev a tw (chart A ev a hn tw p) (chart A ev a hn tw q) =
      if Step A ev p.1.val q.1.val then normalBlock A ev a hn tw p.1 q.1 p.2 q.2 else 0 := by
  let x := chart A ev a hn tw p
  let y := chart A ev a hn tw q
  have xp (i : I) : (x i).1=part A ev a hn p.1 i := congrArg Sigma.fst (chart_apply A ev a hn tw p i)
  have yq (i : I) : (y i).1=part A ev a hn q.1 i := congrArg Sigma.fst (chart_apply A ev a hn tw q i)
  have support (j : I) (ne : oneAxis (axisDiff A ev a tw) j x y≠0) :
      FactorStep A ev a (x j).1 (y j).1 ∧ ∀ i, i≠j → x i=y i := by
    have nonzero := Finset.prod_ne_zero_iff.mp ne
    have zj := nonzero j (Finset.mem_univ j)
    have hs : FactorStep A ev a (x j).1 (y j).1 := by
      change (if j=j then axisDiff A ev a tw j else 1) (x j) (y j)≠0 at zj
      rw [if_pos rfl,axis_value] at zj
      split at zj
      · assumption
      · exact (zj rfl).elim
    refine ⟨hs,fun i hi => ?_⟩
    have zz := nonzero i (Finset.mem_univ i)
    change (if i=j then axisDiff A ev a tw i else 1) (x i) (y i)≠0 at zz
    rw [if_neg hi] at zz
    by_contra hn
    exact zz (Matrix.one_apply_ne hn)
  have step : Step A ev p.1.val q.1.val ↔
      ∃ i, FactorStep A ev a (x i).1 (y i).1 ∧ ∀ j, j≠i → (x j).1=(y j).1 := by
    simpa only [xp,yq] using topology_step A ev a hn p.1 q.1
  unfold axesSum
  rw [Matrix.sum_apply]
  by_cases e : Step A ev p.1.val q.1.val
  · rw [if_pos e,normalized_entry]
    obtain ⟨i,hi,others⟩ := step.mp e
    rw [Finset.sum_eq_single i]
    · apply Finset.prod_congr rfl
      intro j _
      change (if j=i then axisDiff A ev a tw j else 1) (x j) (y j)=_
      by_cases h : j=i
      · subst j
        rw [if_pos rfl,axis_value,if_pos hi]
      · rw [if_neg h,atomEntry_same A ev a tw _ _ (others j h)]
    · intro j _ hj
      by_contra nz
      have h := (support j nz).1
      rw [others j hj] at h
      exact h.1 h.2
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [if_neg e]
    apply Finset.sum_eq_zero
    intro j _
    by_contra nz
    obtain ⟨h,eq⟩ := support j nz
    exact e (step.mpr ⟨j,h,fun i hi => congrArg Sigma.fst (eq i hi)⟩)

section FiberConjugation

variable [Fintype (Table A ev n)]

local instance upperFT : Fintype (Upper A ev a) :=
  inferInstanceAs (Fintype {q : Table A ev n // Below A ev a q})

local instance tensorFiberFT : Fintype (Fiber A ev (StalkIndex A ev tw) a) :=
  inferInstanceAs (Fintype (Σ q : Upper A ev a, StalkIndex A ev tw q.val))

def matrixOf (inv : Bool) : Matrix (Fiber A ev (StalkIndex A ev tw) a)
    (Fiber A ev (StalkIndex A ev tw) a) (Coeff d) :=
  blockDiagonal' (fun q : Upper A ev a => transportFrame A ev a hn tw q inv)

theorem matrix_inverse :
    matrixOf A ev a hn tw true * matrixOf A ev a hn tw false=1 ∧
      matrixOf A ev a hn tw false * matrixOf A ev a hn tw true=1 := by
  unfold matrixOf
  rw [← blockDiagonal'_mul,← blockDiagonal'_mul]
  have h (inv : Bool) :
      (fun q : Upper A ev a => transportFrame A ev a hn tw q inv *
        transportFrame A ev a hn tw q (!inv))=1 := by
    funext q
    cases inv
    · exact (transport_inverse A ev a hn tw q).1
    · exact (transport_inverse A ev a hn tw q).2
  change blockDiagonal' (fun q => _) = _ ∧ blockDiagonal' (fun q => _) = _
  rw [show (fun q : Upper A ev a => transportFrame A ev a hn tw q true *
      transportFrame A ev a hn tw q false)=1 from h true,
    show (fun q : Upper A ev a => transportFrame A ev a hn tw q false *
      transportFrame A ev a hn tw q true)=1 from h false,blockDiagonal'_one]
  constructor <;> ext i j <;> simp [Matrix.one_apply]

theorem mul_left (D : Matrix (Fiber A ev (StalkIndex A ev tw) a)
      (Fiber A ev (StalkIndex A ev tw) a) (Coeff d))
    (p q : Fiber A ev (StalkIndex A ev tw) a) (inv : Bool) :
    (matrixOf A ev a hn tw inv * D) p q =
      ∑ j : StalkIndex A ev tw p.1.val, transportFrame A ev a hn tw p.1 inv p.2 j * D ⟨p.1,j⟩ q := by
  -- The finite sum can be taken in the quotient's dependent sum.
  rw [Matrix.mul_apply]
  change (∑ x : Σ t : Upper A ev a, StalkIndex A ev tw t.val,
    blockDiagonal' (fun t => transportFrame A ev a hn tw t inv) ⟨p.1,p.2⟩ x * D x q)=_
  rw [Fintype.sum_sigma,Finset.sum_eq_single p.1]
  · apply Finset.sum_congr rfl
    intro x _
    rw [blockDiagonal'_apply_eq]
  · intro t _ ne
    apply Finset.sum_eq_zero
    intro x _
    rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm ne),zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem mul_right (D : Matrix (Fiber A ev (StalkIndex A ev tw) a)
      (Fiber A ev (StalkIndex A ev tw) a) (Coeff d))
    (p q : Fiber A ev (StalkIndex A ev tw) a) (inv : Bool) :
    (D * matrixOf A ev a hn tw inv) p q =
      ∑ j : StalkIndex A ev tw q.1.val, D p ⟨q.1,j⟩ * transportFrame A ev a hn tw q.1 inv j q.2 := by
  rw [Matrix.mul_apply]
  change (∑ x : Σ t : Upper A ev a, StalkIndex A ev tw t.val,
    D p x * blockDiagonal' (fun t => transportFrame A ev a hn tw t inv) x ⟨q.1,q.2⟩)=_
  rw [Fintype.sum_sigma,Finset.sum_eq_single q.1]
  · apply Finset.sum_congr rfl
    intro x _
    rw [blockDiagonal'_apply_eq]
  · intro t _ ne
    apply Finset.sum_eq_zero
    intro x _
    rw [blockDiagonal'_apply_ne _ _ _ ne,mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The block diagonal inverse-transpose transport works for the
entire anchored boundary, including pairs outside the incidence. -/
theorem conjugation :
    let D := anchored A ev (StalkIndex A ev tw) a (GJVerticalMatrix.boundary A ev tw)
    let N := (axesSum A ev a tw).submatrix (chart A ev a hn tw) (chart A ev a hn tw)
    matrixOf A ev a hn tw true * D = N * matrixOf A ev a hn tw true := by
  intro D N
  ext p q
  rw [mul_left A ev a hn tw,mul_right A ev a hn tw]
  by_cases h : Step A ev p.1.val q.1.val
  · have l (j : StalkIndex A ev tw p.1.val) : D ⟨p.1,j⟩ q =
        (pulledBlock A ev tw a p.1 q.1)ᵀ j q.2 := by
      simp only [D,actual_entry A ev tw hn,if_pos h]
    have r (j : StalkIndex A ev tw q.1.val) : N p ⟨q.1,j⟩ =
        normalBlock A ev a hn tw p.1 q.1 p.2 j := by
      exact (sum_normalized A ev a hn tw p ⟨q.1,j⟩).trans (if_pos h)
    simp only [l,r,← Matrix.mul_apply]
    exact congrFun (congrFun (conjugates_block A ev a hn tw p.1 q.1 (step_below A ev h)) p.2) q.2
  · have l (j : StalkIndex A ev tw p.1.val) : D ⟨p.1,j⟩ q=0 := by
      simp only [D,actual_entry A ev tw hn,if_neg h]
    have r (j : StalkIndex A ev tw q.1.val) : N p ⟨q.1,j⟩=0 :=
      (sum_normalized A ev a hn tw p ⟨q.1,j⟩).trans (if_neg h)
    simp only [l,r,Matrix.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero]

theorem conjugation_eq :
    let D := anchored A ev (StalkIndex A ev tw) a (GJVerticalMatrix.boundary A ev tw)
    let N := (axesSum A ev a tw).submatrix (chart A ev a hn tw) (chart A ev a hn tw)
    matrixOf A ev a hn tw true * D * matrixOf A ev a hn tw false = N := by
  dsimp only
  rw [conjugation A ev a hn tw,Matrix.mul_assoc,(matrix_inverse A ev a hn tw).1,Matrix.mul_one]

end FiberConjugation

end
end MemoryProofs.GJAnchorTensor

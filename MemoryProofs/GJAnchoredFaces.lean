import MemoryProofs.GJVerticalMatrix

namespace MemoryProofs.GJAnchoredFaces
open NumberField MulAction
open GJBase GJActual GJThree GJFaces GJFaceGeometry GJDeck
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 130000

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}

local notation "G" => GJActual.group A

def Upper (a : Table A ev n) := {q : Table A ev n // Below A ev a q}

def Lifted (a : Table A ev n) :=
  {s : diagrams A ev // restrict A ev (shape A ev a) s=a.out}

theorem liftShape_restrict (s : diagrams A ev) (m : Mask I) :
    liftShape A ev (restrict A ev m s)=combine (liftShape A ev s) m := by
  obtain ⟨e,l,he⟩ := s.property
  have eu : s=make A ev e l := Subtype.ext he
  rw [eu,restrict_make,liftShape_make,liftShape_make]

/-- An upstairs face determines its subface by the target parity mask.
Any two restriction descriptions with the same resulting shape agree. -/
theorem restrict_by_shape (s : diagrams A ev) (m : Mask I) :
    restrict A ev (liftShape A ev (restrict A ev m s)) s=restrict A ev m s := by
  rw [liftShape_restrict]
  obtain ⟨e,l,he⟩ := s.property
  have eu : s=make A ev e l := Subtype.ext he
  rw [eu,liftShape_make,restrict_make,restrict_make]
  congr 1
  funext i
  cases h : l i <;> simp [combine,h]

theorem shape_out (q : Table A ev n) : liftShape A ev q.out=shape A ev q := by
  conv_rhs => rw [← q.out_eq]
  rfl

theorem orbit_restrict {n : ℕ} (m : Mask I) (s : diagrams A ev) :
    GJDeck.orbit G n (restrict A ev m s)=lower A ev m (GJDeck.orbit G n s) :=
  (restriction A ev m s).symm

def project (a : Table A ev n) (s : Lifted A ev a) : Upper A ev a :=
  ⟨GJDeck.orbit G n s.val,⟨shape A ev a,
    a.out_eq.symm.trans ((congrArg (GJDeck.orbit G n) s.property.symm).trans
      (orbit_restrict A ev _ _))⟩⟩

/-- Over a fixed arithmetic lower face each upper face orbit is lifted
once. The only group element fixing the chosen anchor is the identity. -/
theorem project_bijective (hn : 1 ≤ n) (a : Table A ev n) :
    Function.Bijective (project A ev a) := by
  constructor
  · intro s t eq
    obtain ⟨g,e⟩ := orbitRel_apply.mp (Quotient.exact (congrArg Subtype.val eq))
    change g • t.val=s.val at e
    have fix : g • a.out=a.out := by
      calc
        g • a.out = g • restrict A ev (shape A ev a) t.val := congrArg (g • ·) t.property.symm
        _ = restrict A ev (shape A ev a) s.val := by rw [← restrict_translate,e]
        _ = a.out := s.property
    have g1 : g=1 := by
      apply congrArg Prod.snd ((reps A ev n hn).2.injective
        (show g • a.out=(1 : (GJActual.group A).Gamma n) • a.out by rw [one_smul,fix]) :
          (a,g)=(a,1))
    rw [g1,one_smul] at e
    exact Subtype.ext e.symm
  · intro q
    obtain ⟨m,hm⟩ := q.property
    let g := shift A ev q.val m
    have he : restrict A ev m q.val.out=g • a.out := by
      exact (shift_spec A ev q.val m).symm.trans
        (congrArg (fun t : Table A ev n => g • t.out) hm.symm)
    have hshape : liftShape A ev (restrict A ev m q.val.out)=shape A ev a := by
      rw [he,liftShape_translate,shape_out]
    have actual : restrict A ev (shape A ev a) q.val.out=g • a.out := by
      rw [← hshape,restrict_by_shape,he]
    let s : Lifted A ev a := ⟨g⁻¹ • q.val.out,by rw [restrict_translate,actual,inv_smul_smul]⟩
    refine ⟨s,Subtype.ext ?_⟩
    change GJDeck.orbit G n (g⁻¹ • q.val.out)=q.val
    exact (Quotient.sound (orbitRel_apply.mpr ⟨g⁻¹,rfl⟩)).trans q.val.out_eq

def anchorChart (hn : 1 ≤ n) (a : Table A ev n) : Lifted A ev a ≃ Upper A ev a :=
  Equiv.ofBijective _ (project_bijective A ev hn a)

section Product

open GJTree GJTransport GJDescent GJStar GJVerticalMatrix GJLocal
local notation "P" => GJActual.places A ev

def anchorAt (a : Table A ev n) (i : I) (c : Bool) : (P i).Vertex :=
  endpoint (P i) (frame A ev a i) ((shape A ev a i).getD c)

def factorFace (i : I) (e : Frame (L (A.dyadic (some i)))) (m : Option Bool) :
    Bool → (P i).Vertex :=
  fun c => endpoint (P i) e (m.getD c)

/-- An admissible factor is an edge or a vertex whose restriction at
the anchor parity is exactly the corresponding factor of the anchor. -/
def Factor (a : Table A ev n) (i : I) :=
  { f : Bool → (P i).Vertex // (∃ e m, f=factorFace A ev i e m) ∧
    ∀ c, f ((shape A ev a i).getD c)=anchorAt A ev a i c }

def factorAt (a : Table A ev n) (s : Lifted A ev a) (i : I) : Factor A ev a i := by
  let pick (c : Bool) : I → Bool := fun _ => c
  refine ⟨fun c => s.val.val (pick c) i,?_,?_⟩
  · obtain ⟨e,m,he⟩ := s.val.property
    exact ⟨e i,m i,funext fun c => congrFun (congrFun he (pick c)) i⟩
  · intro c
    have e := congrFun (congrArg Subtype.val s.property) (pick c)
    have ex := congrFun e i
    obtain ⟨u,m,h⟩ := s.val.property
    have fEq := congrFun (congrFun (congrArg Subtype.val (frame_face A ev a)) (pick c)) i
    have full := ex.trans fEq
    change s.val.val (pin (shape A ev a) (pick c)) i=
      (make A ev (frame A ev a) (shape A ev a)).val (pick c) i at full
    rw [h]
    rw [h] at full
    exact full

theorem factorAt_bijective (a : Table A ev n) : Function.Bijective (factorAt A ev a) := by
  constructor
  · intro s t eq
    obtain ⟨e,m,he⟩ := s.val.property
    obtain ⟨f,l,hf⟩ := t.val.property
    apply Subtype.ext
    apply Subtype.ext
    funext c i
    have z := congrFun (congrArg (fun r : ∀ k, Factor A ev a k => (r i).val) eq) (c i)
    change s.val.val (fun _ => c i) i=t.val.val (fun _ => c i) i at z
    rw [he,hf] at z ⊢
    exact z
  · intro f
    choose e m he using fun i => (f i).property.1
    let s := make A ev e m
    have h : restrict A ev (shape A ev a) s=a.out := by
      apply Subtype.ext
      funext c i
      rw [frame_face A ev a]
      exact (congrFun (he i) ((shape A ev a i).getD (c i))).symm.trans ((f i).property.2 (c i))
    refine ⟨⟨s,h⟩,funext fun i => Subtype.ext (funext fun c => ?_)⟩
    exact (congrFun (he i) c).symm

def upperProduct (hn : 1 ≤ n) (a : Table A ev n) :
    Upper A ev a ≃ (∀ i, Factor A ev a i) :=
  (anchorChart A ev hn a).symm.trans (Equiv.ofBijective _ (factorAt_bijective A ev a))

theorem fixed_edge (a : Table A ev n) (i : I) (h : shape A ev a i=none)
    (f : Factor A ev a i) : f.val=factorFace A ev i (frame A ev a i) none := by
  funext c
  simpa [h,anchorAt,factorFace] using f.property.2 c

theorem fixed_vertex (a : Table A ev n) (i : I) (b : Bool) (h : shape A ev a i=some b)
    (f : Factor A ev a i) :
    f.val=(fun _ => endpoint (P i) (frame A ev a i) b) ∨
      ∃ e : Frame (L (A.dyadic (some i))), endpoint (P i) e b=endpoint (P i) (frame A ev a i) b ∧
        f.val=factorFace A ev i e none := by
  obtain ⟨e,m,eq⟩ := f.property.1
  have hb := f.property.2 b
  rw [eq] at hb
  cases m with
  | none => right; exact ⟨e,by simpa [h,anchorAt,factorFace] using hb,eq⟩
  | some k =>
    left
    funext c
    rw [eq]
    simpa [h,anchorAt,factorFace] using hb

end Product

section Pinned

open GJTree GJTransport GJDescent GJStar GJVerticalMatrix GJLocal GJRows
local notation "P" => GJActual.places A ev

theorem bool_ext {X : Type*} {f g : Bool → X} (b : Bool) (h : f b=g b) (k : f (!b)=g (!b)) : f=g := by
  funext c
  cases b <;> cases c <;> assumption

def pinnedVertex (a : Table A ev n) (i : I) (b : Bool) :=
  endpoint (P i) (frame A ev a i) b

def pinnedFactors (a : Table A ev n) (i : I) (b : Bool) (h : shape A ev a i=some b)
    (l : Option (Neighbors (P i) (pinnedVertex A ev a i b))) : Factor A ev a i := by
  cases l with
  | none =>
    refine ⟨fun _ => pinnedVertex A ev a i b,⟨frame A ev a i,some b,rfl⟩,?_⟩
    intro c
    simp [pinnedVertex,anchorAt,h]
  | some w =>
    let e := w.property.choose
    have he := w.property.choose_spec.1
    refine ⟨factorFace A ev i e none,⟨e,none,rfl⟩,?_⟩
    intro c
    simpa [pinnedVertex,anchorAt,h,factorFace] using he

theorem pinned_some (a : Table A ev n) (i : I) (b : Bool) (h : shape A ev a i=some b)
    (w : Neighbors (P i) (pinnedVertex A ev a i b)) :
    (pinnedFactors A ev a i b h (some w)).val b=pinnedVertex A ev a i b ∧
      (pinnedFactors A ev a i b h (some w)).val (!b)=w.val :=
  w.property.choose_spec

theorem pinned_bijective (a : Table A ev n) (i : I) (b : Bool) (h : shape A ev a i=some b) :
    Function.Bijective (pinnedFactors A ev a i b h) := by
  have parity (w : Neighbors (P i) (pinnedVertex A ev a i b)) :
      w.val.val.1= !b := by
    obtain ⟨e,_,hw⟩ := w.property
    exact congrArg (fun v : (P i).Vertex => v.val.1) hw.symm
  constructor
  · intro l m eq
    have he := congrFun (congrArg Subtype.val eq) (!b)
    cases l with
    | none =>
      cases m with
      | none => rfl
      | some w =>
        rw [(pinned_some A ev a i b h w).2] at he
        have z : b=(!b) := (congrArg (fun v : (P i).Vertex => v.val.1) he).trans (parity w)
        cases b <;> contradiction
    | some u =>
      cases m with
      | none =>
        rw [(pinned_some A ev a i b h u).2] at he
        have z : (!b)=b := (parity u).symm.trans (congrArg (fun v : (P i).Vertex => v.val.1) he)
        cases b <;> contradiction
      | some w =>
        rw [(pinned_some A ev a i b h u).2,(pinned_some A ev a i b h w).2] at he
        exact congrArg some (Subtype.ext he)
  · intro f
    rcases fixed_vertex A ev a i b h f with hv | ⟨e,he,eq⟩
    · exact ⟨none,Subtype.ext hv.symm⟩
    · let w : Neighbors (P i) (pinnedVertex A ev a i b) := ⟨endpoint (P i) e (!b),e,he,rfl⟩
      refine ⟨some w,Subtype.ext (bool_ext b ?_ ?_)⟩
      · exact (pinned_some A ev a i b h w).1.trans (by rw [eq]; exact he.symm)
      · exact (pinned_some A ev a i b h w).2.trans (by rw [eq]; rfl)

def pinnedChart (a : Table A ev n) (i : I) (b : Bool) (h : shape A ev a i=some b) :
    Factor A ev a i ≃ Option (Option (fieldAt A i)) := by
  let e := (GJStar.actual_chart A ev i (frame A ev a i) b).choose
  exact (Equiv.ofBijective _ (pinned_bijective A ev a i b h)).symm.trans (Equiv.optionCongr e)

end Pinned

section AllDirections

open GJTree GJVerticalMatrix GJRows GJStalkBlocks GJCoefficients GJStar
local notation "P" => GJActual.places A ev

def factorShape (i : I) (f : Bool → (P i).Vertex) : Option Bool :=
  if (f false).val.1 then some true else if (f true).val.1 then none else some false

theorem factorShape_frame (i : I) (e : GJDescent.Frame (GJLocal.L (A.dyadic (some i))))
    (m : Option Bool) : factorShape A ev i (factorFace A ev i e m)=m := by
  cases m with
  | none => rfl
  | some b => cases b <;> rfl

theorem factor_triangle (a : Table A ev n) (s : Lifted A ev a) (i : I) :
    factorShape A ev i (factorAt A ev a s i).val=shape A ev (project A ev a s).val i := rfl

universe z
def Choices (F : Type z) [Field F] [Fintype F] (h : ℕ) : Option Bool → Type z
  | none => PUnit
  | some b => BasisIndex (F:=F) h (some b) ⊕ Option F

def chartIndex {t : ℕ} (a : Table A ev n) (i : I) :
    (Σ f : Factor A ev a i, BasisIndex (F:=fieldAt A i) t (factorShape A ev i f.val)) ≃
      Choices (fieldAt A i) t (shape A ev a i) := by
  by_cases h : shape A ev a i=none
  · have one : Subsingleton (Factor A ev a i) :=
      ⟨fun f g => Subtype.ext ((fixed_edge A ev a i h f).trans (fixed_edge A ev a i h g).symm)⟩
    letI := one
    let g : Factor A ev a i :=
      ⟨factorFace A ev i (frame A ev a i) none,⟨_,none,rfl⟩,by intro c; simp [anchorAt,h,factorFace]⟩
    have eg : factorShape A ev i g.val=none := factorShape_frame A ev i _ _
    have target : Unit ≃ Choices (fieldAt A i) t (shape A ev a i) :=
      h.symm ▸ Equiv.ofUnique Unit PUnit
    apply Equiv.trans _ target
    refine Equiv.ofBijective (fun _ => ()) ⟨?_,?_⟩
    · rintro ⟨f,j⟩ ⟨f',j'⟩ _
      have eq : f=f' := Subsingleton.elim _ _
      subst f'
      have z : factorShape A ev i f.val=none := congrArg (fun x : Factor A ev a i => factorShape A ev i x.val)
        (Subsingleton.elim f g) |>.trans eg
      have sub : Subsingleton (BasisIndex (F:=fieldAt A i) t (factorShape A ev i f.val)) :=
        z.symm ▸ (inferInstance : Subsingleton Unit)
      exact congrArg (Sigma.mk f) (sub.elim j j')
    · intro u
      exact ⟨⟨g,eg.symm ▸ ()⟩,Subsingleton.elim _ _⟩
  · let b := (Option.ne_none_iff_exists'.mp h).choose
    have hb : shape A ev a i=some b := (Option.ne_none_iff_exists'.mp h).choose_spec
    let V := Neighbors (P i) (pinnedVertex A ev a i b)
    let e : Option V ≃ Factor A ev a i :=
      Equiv.ofBijective _ (pinned_bijective A ev a i b hb)
    let bchart := (GJStar.actual_chart A ev i (frame A ev a i) b).choose
    have proof (s : Option V) : factorShape A ev i (e s).val=(if s.isSome then none else some b) := by
      cases s with
      | none =>
        change factorShape A ev i (factorFace A ev i (frame A ev a i) (some b))=some b
        exact factorShape_frame A ev i _ _
      | some w =>
        change factorShape A ev i (factorFace A ev i w.property.choose none)=none
        exact factorShape_frame A ev i _ _
    let k (s : Option V) :
        BasisIndex (F:=fieldAt A i) t (factorShape A ev i (e s).val) ≃
          (match s with | none => BasisIndex (F:=fieldAt A i) t (some b) | some _ => Unit) := by
      have p := proof s
      cases s <;> rw [p] <;> exact Equiv.refl _
    let outer : (Σ s : Option V, match s with
          | none => BasisIndex (F:=fieldAt A i) t (some b) | some _ => Unit) ≃
        BasisIndex (F:=fieldAt A i) t (some b) ⊕ Option (fieldAt A i) :=
      { toFun := fun x => match x with
          | ⟨none,z⟩ => Sum.inl z
          | ⟨some z,_⟩ => Sum.inr (bchart z)
        invFun := fun x => match x with
          | Sum.inl z => ⟨none,z⟩
          | Sum.inr z => ⟨some (bchart.symm z),()⟩
        left_inv := by
          rintro ⟨x,y⟩
          cases x with
          | none => rfl
          | some z =>
            cases y
            change (⟨some (bchart.symm (bchart z)),()⟩ :
              Σ s : Option V, match s with
                | none => BasisIndex (F:=fieldAt A i) t (some b) | some _ => Unit)=⟨some z,()⟩
            rw [bchart.symm_apply_apply]
        right_inv := by
          intro x
          cases x with
          | inl x => rfl
          | inr x => exact congrArg Sum.inr (bchart.apply_symm_apply x) }
    exact ((Equiv.sigmaCongrLeft (β:=fun f : Factor A ev a i => BasisIndex (F:=fieldAt A i) t (factorShape A ev i f.val)) e).symm.trans
      ((Equiv.sigmaCongrRight k).trans outer)).trans (hb.symm ▸ Equiv.refl _)

end AllDirections

section LiftFormula

open GJVerticalMatrix GJTree GJDescent GJQuaternion GJTransport
local notation "P" => GJActual.places A ev

theorem anchor_restriction (a : Table A ev n) (q : Upper A ev a) :
    lower A ev (shape A ev a) q.val=a := by
  obtain ⟨m,he⟩ := q.property
  calc
    lower A ev (shape A ev a) q.val =
        lower A ev (liftShape A ev (restrict A ev m q.val.out)) q.val := by
      have hm := congrArg (shape A ev) he
      exact congrArg (fun l => lower A ev l q.val) hm
    _ = lower A ev m q.val := congrArg (GJDeck.orbit G n) (restrict_by_shape A ev q.val.out m)
    _ = a := he.symm

def anchorShift (a : Table A ev n) (q : Upper A ev a) : (GJActual.group A).Gamma n :=
  shift A ev q.val (shape A ev a)

theorem anchor_shift_spec (a : Table A ev n) (q : Upper A ev a) :
    anchorShift A ev a q • a.out=restrict A ev (shape A ev a) q.val.out := by
  exact (congrArg (fun t : Table A ev n => anchorShift A ev a q • t.out)
    (anchor_restriction A ev a q).symm).trans (shift_spec A ev q.val _)

theorem lift_equals (hn : 1 ≤ n) (a : Table A ev n) (q : Upper A ev a) :
    ((anchorChart A ev hn a).symm q).val=(anchorShift A ev a q)⁻¹ • q.val.out := by
  let g := anchorShift A ev a q
  let z : Lifted A ev a := ⟨g⁻¹ • q.val.out,by
    rw [restrict_translate,← anchor_shift_spec A ev a q,inv_smul_smul]⟩
  have eq : anchorChart A ev hn a z=q := by
    apply Subtype.ext
    exact (Quotient.sound (orbitRel_apply.mpr ⟨g⁻¹,rfl⟩)).trans q.val.out_eq
  conv_lhs => rw [← eq,(anchorChart A ev hn a).symm_apply_apply]

/-- If two upper faces are incident above the same anchor, their
individual anchor shifts and the quotient incidence shift compose. -/
theorem anchor_shift_comp (hn : 1 ≤ n) (a : Table A ev n) (q : Upper A ev a)
    (m : Mask I) (hp : Below A ev a (lower A ev m q.val)) :
    shift A ev q.val m * anchorShift A ev a ⟨lower A ev m q.val,hp⟩=anchorShift A ev a q := by
  change shift A ev q.val m * shift A ev (lower A ev m q.val) (shape A ev a)=_
  rw [shift_comp A ev hn]
  apply shift_same A ev hn
  rw [← compose,anchor_restriction A ev a ⟨lower A ev m q.val,hp⟩,anchor_restriction A ev a q]

theorem lift_restrict (hn : 1 ≤ n) (a : Table A ev n) (q : Upper A ev a) (m : Mask I)
    (hp : Below A ev a (lower A ev m q.val)) :
    restrict A ev m ((anchorChart A ev hn a).symm q).val =
      ((anchorChart A ev hn a).symm ⟨lower A ev m q.val,hp⟩).val := by
  rw [lift_equals,lift_equals,restrict_translate,← shift_spec,← mul_smul]
  have e := anchor_shift_comp A ev hn a q m hp
  congr 1
  calc
    (anchorShift A ev a q)⁻¹ * shift A ev q.val m =
        (shift A ev q.val m * anchorShift A ev a ⟨lower A ev m q.val,hp⟩)⁻¹ *
          shift A ev q.val m := congrArg (fun g => g⁻¹ * shift A ev q.val m) e.symm
    _ = (anchorShift A ev a ⟨lower A ev m q.val,hp⟩)⁻¹ := by group

/-- Each lifted elementary incidence is constant outside its own factor. -/
theorem lifted_unchanged (hn : 1 ≤ n) (a : Table A ev n) (q : Upper A ev a)
    (i j : I) (ne : j≠i) (b : Bool)
    (ha : Below A ev a (lower A ev (one i b) q.val)) :
    (upperProduct A ev hn a ⟨lower A ev (one i b) q.val,ha⟩ j).val =
      (upperProduct A ev hn a q j).val := by
  let u := (anchorChart A ev hn a).symm q
  let l := (anchorChart A ev hn a).symm (⟨lower A ev (one i b) q.val,ha⟩ : Upper A ev a)
  have e : restrict A ev (one i b) u.val=l.val := lift_restrict A ev hn a q _ ha
  funext c
  change l.val.val (fun _ => c) j=u.val.val (fun _ => c) j
  rw [← e]
  obtain ⟨v,m,hv⟩ := u.val.property
  rw [show u.val=make A ev v m from Subtype.ext hv,restrict_make]
  change endpoint (P j) (v j) (pin (combine m (one i b)) (fun _ => c) j) =
    endpoint (P j) (v j) (pin m (fun _ => c) j)
  cases hm : m j <;> simp [pin,combine,one,ne,hm]

end LiftFormula

end
end MemoryProofs.GJAnchoredFaces

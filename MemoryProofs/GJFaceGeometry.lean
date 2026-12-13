import MemoryProofs.GJVerticalFlags

namespace MemoryProofs.GJFaceGeometry

open GJBase GJActual GJTree GJFaces GJTransport GJDescent GJDeck
open GJThree GJQuaternion MulAction NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 2200000

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : Data I d K) (ev : ∀ i, Even (d i))

local notation "P" => GJActual.places A ev
local notation "G" => GJActual.group A

/-- The shape records whether each direction is free or fixed to one
parity. It is read from the diagram and so requires no frame choices. -/
def liftShape (s : diagrams A ev) : Mask I := fun i =>
  if (s.val (fun _ => false) i).val.1 then some true
  else if (s.val (fun _ => true) i).val.1 then none else some false

theorem liftShape_make (e : Frames A) (m : Mask I) :
    liftShape A ev (make A ev e m)=m := by
  funext i
  change (if pin m (fun _ => false) i then some true else
    if pin m (fun _ => true) i then none else some false)=m i
  unfold pin
  cases h : m i with
  | none => rfl
  | some b => cases b <;> rfl

theorem liftShape_translate {n : ℕ} (g : (GJActual.group A).Gamma n) (s : diagrams A ev) :
    liftShape A ev (g • s)=liftShape A ev s := rfl

def shape {n : ℕ} (q : Table A ev n) : Mask I :=
  Quotient.lift (liftShape A ev) (by
    intro s t eq
    obtain ⟨g,h⟩ := orbitRel_apply.mp eq
    exact (congrArg (liftShape A ev) h).symm.trans (liftShape_translate A ev g t)) q

theorem shape_mk {n : ℕ} (s : diagrams A ev) :
    shape A ev (GJDeck.orbit G n s)=liftShape A ev s := rfl

theorem restrict_make (e : Frames A) (m l : Mask I) :
    restrict A ev l (make A ev e m)=make A ev e (combine m l) := by
  apply Subtype.ext
  funext b
  change corner P e (pin m (pin l b))=corner P e (pin (combine m l) b)
  rw [pin_comp]

theorem shape_lower {n : ℕ} (m : Mask I) (q : Table A ev n) :
    shape A ev (lower A ev m q)=combine (shape A ev q) m := by
  obtain ⟨e,l,h⟩ := q.out.property
  have eq : q.out=make A ev e l := Subtype.ext h
  have p : shape A ev q=l := by
    rw [← q.out_eq]
    change liftShape A ev q.out=l
    rw [eq,liftShape_make]
  rw [lower,shape_mk,eq,restrict_make,liftShape_make,p]

theorem lower_same {n : ℕ} (q : Table A ev n) (m l : Mask I)
    (e : combine (shape A ev q) m=combine (shape A ev q) l) :
    lower A ev m q=lower A ev l q := by
  obtain ⟨x,k,h⟩ := q.out.property
  have eq : q.out=make A ev x k := Subtype.ext h
  have p : shape A ev q=k := by
    rw [← q.out_eq]
    change liftShape A ev q.out=k
    rw [eq,liftShape_make]
  rw [p] at e
  rw [lower,lower,eq,restrict_make,restrict_make,e]

def one (i : I) (c : Bool) : Mask I := fun j => if j=i then some c else none

omit [Fintype I] in
theorem combine_one (m : Mask I) (i : I) (b : Bool) (hi : m i=none) :
    combine m (one i b)=Function.update m i (some b) := by
  funext j
  by_cases h : j=i
  · subst j
    simp [combine,one,hi]
  · simp [combine,one,h,Function.update_of_ne]

omit [Fintype I] in
theorem one_commutes {i j : I} (ne : i≠j) (a b : Bool) :
    combine (one i a) (one j b)=combine (one j b) (one i a) := by
  funext k
  by_cases h : k=i
  · subst k
    simp [combine,one,ne]
  · by_cases l : k=j <;> simp [combine,one,h,l,Ne.symm ne]

def Step {n : ℕ} (p q : Table A ev n) : Prop :=
  ∃ i b, shape A ev q i=none ∧ p=lower A ev (one i b) q

def Below {n : ℕ} (p q : Table A ev n) : Prop :=
  ∃ l : Mask I, p=lower A ev l q

theorem below_refl {n : ℕ} (q : Table A ev n) : Below A ev q q := by
  refine ⟨fun _ => none,?_⟩
  unfold lower
  have e : restrict A ev (fun _ => none) q.out=q.out := by
    apply Subtype.ext
    rfl
  rw [e]
  exact q.out_eq.symm

theorem below_trans {n : ℕ} {p q r : Table A ev n}
    (a : Below A ev p q) (b : Below A ev q r) : Below A ev p r := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨combine t s,compose A ev _ _ _⟩

theorem step_below {n : ℕ} {p q : Table A ev n} (h : Step A ev p q) : Below A ev p q := by
  obtain ⟨i,b,_,he⟩ := h
  exact ⟨one i b,he⟩

def directions (m : Mask I) : Finset I := Finset.univ.filter (fun i => m i=none)

theorem rank_one (m : Mask I) (i : I) (b : Bool) (hi : m i=none) :
    (directions m).card=(directions (combine m (one i b))).card+1 := by
  have eq : directions (combine m (one i b))=(directions m).erase i := by
    ext j
    by_cases h : j=i
    · subst j
      simp [directions,combine,one,hi]
    · simp [directions,combine,one,h]
  rw [eq,Finset.card_erase_add_one]
  simp [directions,hi]

def rank {n : ℕ} (q : Table A ev n) : ℕ := (directions (shape A ev q)).card

theorem rank_step {n : ℕ} {p q : Table A ev n} (h : Step A ev p q) :
    rank A ev q=rank A ev p+1 := by
  obtain ⟨i,b,hi,rfl⟩ := h
  unfold rank
  rw [shape_lower]
  exact rank_one _ _ _ hi

theorem rank_bound {n : ℕ} (q : Table A ev n) : rank A ev q ≤ Fintype.card I :=
  Finset.card_le_univ _

theorem shape_one {n : ℕ} (q : Table A ev n) (i : I) (c : Bool)
    (h : shape A ev q i=none) :
    shape A ev (lower A ev (one i c) q)=Function.update (shape A ev q) i (some c) := by
  rw [shape_lower,combine_one _ _ _ h]

theorem shape_two {n : ℕ} (q : Table A ev n) {i j : I} (ne : i≠j)
    (c e : Bool) (hi : shape A ev q i=none) (hj : shape A ev q j=none) :
    shape A ev (lower A ev (one j e) (lower A ev (one i c) q)) =
      Function.update (Function.update (shape A ev q) i (some c)) j (some e) := by
  have h : shape A ev (lower A ev (one i c) q) j=none := by
    rw [shape_one A ev q i c hi,Function.update_of_ne ne.symm,hj]
  rw [shape_one A ev _ j e h,shape_one A ev q i c hi]

/-- Each composable pair of elementary face steps determines a unique
other intermediate face, with the directions taken in reverse order. -/
theorem diamond {n : ℕ} {p q r : Table A ev n}
    (h : Step A ev p q) (k : Step A ev q r) :
    ∃ s, s≠q ∧ Step A ev p s ∧ Step A ev s r ∧
      ∀ t, Step A ev p t → Step A ev t r → t=q ∨ t=s := by
  obtain ⟨i,a,hi,rfl⟩ := k
  obtain ⟨j,b,hj,rfl⟩ := h
  rw [shape_one A ev r i a hi] at hj
  have ne : i≠j := by rintro rfl; simp at hj
  rw [Function.update_of_ne ne.symm] at hj
  let s := lower A ev (one j b) r
  have si : shape A ev s i=none := by
    rw [shape_one A ev r j b hj,Function.update_of_ne ne,hi]
  have shapeq : shape A ev (lower A ev (one i a) r) i=some a := by
    rw [shape_one A ev r i a hi,Function.update_self]
  refine ⟨s,fun e => Option.noConfusion (si.symm.trans
    ((congrArg (fun t => shape A ev t i) e).trans shapeq)),?_,⟨j,b,hj,rfl⟩,?_⟩
  · refine ⟨i,a,si,?_⟩
    dsimp [s]
    rw [compose,compose,one_commutes ne]
  · intro t hp ht
    obtain ⟨l,c,hl,rfl⟩ := ht
    obtain ⟨m,e,hm,hp⟩ := hp
    rw [shape_one A ev r l c hl] at hm
    have lm : l≠m := by rintro rfl; simp at hm
    rw [Function.update_of_ne lm.symm] at hm
    have eq := congrArg (shape A ev) hp
    rw [shape_two A ev r ne a b hi hj,shape_two A ev r lm c e hl hm] at eq
    have atL := congrFun eq l
    rw [Function.update_of_ne lm,Function.update_self] at atL
    by_cases li : l=i
    · subst l
      rw [Function.update_of_ne ne,Function.update_self] at atL
      cases atL
      exact Or.inl rfl
    · by_cases lj : l=j
      · subst l
        rw [Function.update_self] at atL
        cases atL
        exact Or.inr rfl
      · rw [Function.update_of_ne lj,Function.update_of_ne li,hl] at atL
        cases atL

/-- A lower mask acts on an actual diagram before taking the level-n
quotient, and commutes with the rational action. -/
theorem restrict_translate {n : ℕ} (g : (GJActual.group A).Gamma n)
    (m : Mask I) (s : diagrams A ev) :
    restrict A ev m (g • s)=g • restrict A ev m s := rfl

theorem restrict_comp (m l : Mask I) (s : diagrams A ev) :
    restrict A ev l (restrict A ev m s)=restrict A ev (combine m l) s := by
  apply Subtype.ext
  funext c
  change s.val (pin m (pin l c))=s.val (pin (combine m l) c)
  rw [pin_comp]

theorem exists_shift {n : ℕ} (q : Table A ev n) (m : Mask I) :
    ∃ δ : (GJActual.group A).Gamma n, δ • (lower A ev m q).out=restrict A ev m q.out :=
  orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (lower A ev m q)).symm)

def shift {n : ℕ} (q : Table A ev n) (m : Mask I) : (GJActual.group A).Gamma n :=
  (exists_shift A ev q m).choose

theorem shift_spec {n : ℕ} (q : Table A ev n) (m : Mask I) :
    shift A ev q m • (lower A ev m q).out=restrict A ev m q.out :=
  (exists_shift A ev q m).choose_spec

theorem shift_unique {n : ℕ} (hn : 1 ≤ n) (q : Table A ev n) (m : Mask I)
    (g : (GJActual.group A).Gamma n) (h : g • (lower A ev m q).out=restrict A ev m q.out) :
    g=shift A ev q m := by
  exact congrArg Prod.snd ((reps A ev n hn).2.injective (h.trans (shift_spec A ev q m).symm) :
    (lower A ev m q,g)=(lower A ev m q,shift A ev q m))

theorem shift_comp {n : ℕ} (hn : 1 ≤ n) (q : Table A ev n) (m l : Mask I) :
    shift A ev q m * shift A ev (lower A ev m q) l = shift A ev q (combine m l) := by
  apply shift_unique A ev hn q (combine m l)
  rw [← compose A ev m l q,mul_smul,shift_spec,← restrict_translate,shift_spec,restrict_comp]

theorem square_shift {n : ℕ} (hn : 1 ≤ n) (q : Table A ev n) {i j : I} (ne : i≠j) (a b : Bool) :
    shift A ev q (one i a) * shift A ev (lower A ev (one i a) q) (one j b) =
      shift A ev q (one j b) * shift A ev (lower A ev (one j b) q) (one i a) := by
  rw [shift_comp A ev hn,shift_comp A ev hn,one_commutes ne]

end
end MemoryProofs.GJFaceGeometry

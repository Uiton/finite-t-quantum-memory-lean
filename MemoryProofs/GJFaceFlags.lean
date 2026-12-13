import MemoryProofs.GJFaceGeometry

namespace MemoryProofs.GJFaceFlags
open GJBase GJActual GJFaces GJFaceGeometry GJVertexStalk GJCoefficients
open NumberField
open scoped BigOperators Classical Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 140000

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}

abbrev Free (q : Table A ev n) := {i : I // shape A ev q i=none}

def extend (q : Table A ev n) (s : Free A ev q → Option Bool) : Mask I := fun i =>
  if h : shape A ev q i=none then s ⟨i,h⟩ else none

theorem extend_apply (q : Table A ev n) (s : Free A ev q → Option Bool) (i : Free A ev q) :
    extend A ev q s i.val=s i := dif_pos i.property

def subface (q : Table A ev n) (s : Free A ev q → Option Bool) :
    {p : Table A ev n // Below A ev p q} :=
  ⟨lower A ev (extend A ev q s) q,⟨_,rfl⟩⟩

theorem subface_bijective (q : Table A ev n) : Function.Bijective (subface A ev q) := by
  constructor
  · intro s t h
    funext i
    have he := congrFun (congrArg (fun x => shape A ev x.val) h) i.val
    change shape A ev (lower A ev (extend A ev q s) q) i.val =
      shape A ev (lower A ev (extend A ev q t) q) i.val at he
    rw [shape_lower,shape_lower] at he
    simpa only [combine,i.property,Option.none_or,extend_apply] using he
  · rintro ⟨p,⟨m,rfl⟩⟩
    refine ⟨fun i => m i.val,Subtype.ext ?_⟩
    apply lower_same
    funext i
    by_cases h : shape A ev q i=none
    · simp [extend,combine,h]
    · cases e : shape A ev q i with
      | none => exact (h e).elim
      | some b => simp [combine,e]

def subfaceChart (q : Table A ev n) :
    (Free A ev q → Option Bool) ≃ {p : Table A ev n // Below A ev p q} :=
  Equiv.ofBijective _ (subface_bijective A ev q)

theorem subface_count (q : Table A ev n) :
    Nat.card {p : Table A ev n // Below A ev p q}=3^(rank A ev q) := by
  have h : Fintype.card (Free A ev q)=rank A ev q := by
    simp only [rank,directions,Fintype.card_subtype]
  rw [Nat.card_congr (subfaceChart A ev q).symm, Nat.card_eq_fintype_card,
    Fintype.card_fun,h]
  simp

/-- In a chart over a fixed upper face, pinning a direction means
changing the corresponding interval coordinate from none to a parity. -/
theorem subface_step (q : Table A ev n) (s t : Free A ev q → Option Bool) :
    Step A ev (subface A ev q s).val (subface A ev q t).val ↔
      ∃ i b, t i=none ∧ s=Function.update t i (some b) := by
  have shap (x : Free A ev q → Option Bool) :
      shape A ev (subface A ev q x).val=combine (shape A ev q) (extend A ev q x) :=
    shape_lower A ev _ _
  have relative (i : Free A ev q) (b : Bool) (ht : t i=none) :
      lower A ev (one i.val b) (subface A ev q t).val =
        (subface A ev q (Function.update t i (some b))).val := by
    change lower A ev _ (lower A ev (extend A ev q t) q)=lower A ev _ q
    rw [compose]
    apply lower_same
    funext j
    by_cases h : shape A ev q j=none
    · let u : Free A ev q := ⟨j,h⟩
      have p : (u=i) ↔ j=i.val := Subtype.ext_iff
      by_cases hj : j=i.val
      · subst j
        simp [extend,combine,one,i.property,Function.update_self,ht]
      · have ne : u≠i := fun e => hj (p.mp e)
        have e₁ : combine (shape A ev q) (combine (extend A ev q t) (one i.val b)) j=t u := by
          simp [combine,extend,one,h,hj,u]
        have e₂ : combine (shape A ev q) (extend A ev q (Function.update t i (some b))) j=t u := by
          simp only [combine,h,Option.none_or]
          change extend A ev q (Function.update t i (some b)) u.val=t u
          rw [extend_apply,Function.update_of_ne ne]
        exact e₁.trans e₂.symm
    · cases e : shape A ev q j with
      | none => exact (h e).elim
      | some b => simp [combine,e]
  constructor
  · rintro ⟨i,b,hi,e⟩
    rw [shap] at hi
    have h : shape A ev q i=none := by
      have hx := hi
      cases hr : shape A ev q i with
      | none => rfl
      | some a => simp [combine,hr] at hx
    let j : Free A ev q := ⟨i,h⟩
    have hj : t j=none := by simpa [combine,extend,h,j] using hi
    refine ⟨j,b,hj,(subface_bijective A ev q).injective (Subtype.ext (e.trans (relative j b hj)))⟩
  · rintro ⟨i,b,hi,rfl⟩
    refine ⟨i.val,b,?_,(relative i b hi).symm⟩
    rw [shap]
    simpa [combine,extend,i.property] using hi

end
end MemoryProofs.GJFaceFlags

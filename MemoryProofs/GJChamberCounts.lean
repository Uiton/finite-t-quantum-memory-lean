import MemoryProofs.GJGradedHomology

namespace MemoryProofs.GJChamberCounts
open NumberField GJBase GJFaces GJFaceGeometry GJAnchoredFaces GJRows GJCoefficients GJVerticalMatrix
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 160000

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}

local notation "Q" => Table A ev n
local notation "P" => GJActual.places A ev

abbrev FaceOf (m : Mask I) := {a : Q // shape A ev a=m}
abbrev Chamber := FaceOf A ev (n:=n) (fun _ => none)
abbrev TopOver (a : Q) := {q : Upper A ev a // shape A ev q.val=(fun _ => none)}
abbrev TopFactor (a : Q) (i : I) := {f : Factor A ev a i // factorShape A ev i f.val=none}

def starSize (d : I → ℕ) (m : Mask I) : ℕ :=
  ∏ i, match m i with
    | none => 1
    | some _ => 2^d i+1

theorem top_factor_card (a : Q) (i : I) :
    Nat.card (TopFactor A ev a i) = match shape A ev a i with
      | none => 1
      | some _ => 2^d i+1 := by
  cases h : shape A ev a i with
  | none =>
    let f : Factor A ev a i := ⟨factorFace A ev i (frame A ev a i) none,
      ⟨_,none,rfl⟩,fun c => by simp [anchorAt,h,factorFace]⟩
    letI : Unique (TopFactor A ev a i) :=
      { default := ⟨f,factorShape_frame A ev i _ _⟩
        uniq := fun g => Subtype.ext (Subtype.ext (fixed_edge A ev a i h g.val)) }
    exact Nat.card_unique
  | some c =>
    let V := GJStar.Neighbors (P i) (pinnedVertex A ev a i c)
    let p : V → TopFactor A ev a i := fun v =>
      ⟨pinnedFactors A ev a i c h (some v),factorShape_frame A ev i _ _⟩
    have bij : Function.Bijective p := by
      constructor
      · intro v w e
        exact Option.some.inj ((pinned_bijective A ev a i c h).1 (congrArg Subtype.val e))
      · intro t
        obtain ⟨o,eq⟩ := (pinned_bijective A ev a i c h).2 t.val
        cases o with
        | none =>
          have z : factorShape A ev i (pinnedFactors A ev a i c h none).val=some c := by
            change factorShape A ev i (factorFace A ev i (frame A ev a i) (some c))=some c
            exact factorShape_frame A ev i _ _
          rw [eq,t.property] at z
          cases z
        | some v => exact ⟨v,Subtype.ext eq⟩
    let e := Equiv.ofBijective p bij
    let f := (GJStar.actual_chart A ev i (frame A ev a i) c).choose
    rw [Nat.card_congr (e.symm.trans f),Nat.card_eq_fintype_card,Fintype.card_option,residue_card]

/-- Count the upper chambers of one quotient face by multiplying its
independent directions. The lift uses injectivity at positive level. -/
theorem top_over_card (hn : 1 ≤ n) (a : Q) :
    Nat.card (TopOver A ev a)=starSize d (shape A ev a) := by
  let E := upperProduct A ev hn a
  have e (q : Upper A ev a) :
      shape A ev q.val=(fun _ => none) ↔ ∀ i, factorShape A ev i (E q i).val=none := by
    constructor
    · intro h i
      have g := factor_triangle A ev a ((anchorChart A ev hn a).symm q) i
      change factorShape A ev i (E q i).val=
        shape A ev ((anchorChart A ev hn a) ((anchorChart A ev hn a).symm q)).val i at g
      rw [Equiv.apply_symm_apply,h] at g
      exact g
    · intro h
      funext i
      have g := factor_triangle A ev a ((anchorChart A ev hn a).symm q) i
      change factorShape A ev i (E q i).val=
        shape A ev ((anchorChart A ev hn a) ((anchorChart A ev hn a).symm q)).val i at g
      rw [Equiv.apply_symm_apply] at g
      exact g.symm.trans (h i)
  let F := (E.subtypeEquiv (p:=fun q => shape A ev q.val=(fun _ => none))
    (q:=fun x => ∀ i, factorShape A ev i (x i).val=none) e).trans
      (Equiv.subtypePiEquivPi (p:=fun i (f : Factor A ev a i) => factorShape A ev i f.val=none))
  letI (i : I) : Finite (TopFactor A ev a i) := Nat.finite_of_card_ne_zero (by
    rw [top_factor_card A ev a i]
    cases shape A ev a i <;> positivity)
  exact (Nat.card_congr F).trans (Nat.card_pi.trans (Finset.prod_congr rfl
    (fun i _ => top_factor_card A ev a i)))

def restrictTop (m : Mask I) (q : Chamber A ev (n:=n)) : FaceOf A ev (n:=n) m :=
  ⟨lower A ev m q.val,by rw [shape_lower,q.property]; rfl⟩

/-- A chamber has exactly one lower face of each specified shape. -/
def topFlags (m : Mask I) : Chamber A ev (n:=n) ≃
    (Σ a : FaceOf A ev (n:=n) m, TopOver A ev a.val) where
  toFun q := ⟨restrictTop A ev m q,⟨⟨q.val,⟨m,rfl⟩⟩,q.property⟩⟩
  invFun f := ⟨f.2.val.val,f.2.property⟩
  left_inv q := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨a,ha⟩,⟨⟨q,hq⟩,ht⟩⟩
    have e : lower A ev m q=a := by
      rw [← ha]
      exact anchor_restriction A ev a ⟨q,hq⟩
    apply Sigma.ext
    · exact Subtype.ext e
    · cases e
      rfl

/-- The type count of any parity mask is fixed by the top-chamber count
and its actual star size. -/
theorem face_count (hn : 1 ≤ n) (m : Mask I) [Finite Q] :
    Nat.card (FaceOf A ev (n:=n) m)*starSize d m=Nat.card (Chamber A ev (n:=n)) := by
  letI := Fintype.ofFinite (FaceOf A ev (n:=n) m)
  letI (a : FaceOf A ev (n:=n) m) : Finite (TopOver A ev a.val) :=
    Finite.of_injective (fun q : TopOver A ev a.val => q.val.val)
      (fun _ _ e => Subtype.ext (Subtype.ext e))
  have eq := Nat.card_congr (topFlags A ev (n:=n) m)
  rw [Nat.card_sigma] at eq
  rw [eq,Nat.card_eq_fintype_card]
  symm
  calc
    _ = ∑ _a : FaceOf A ev (n:=n) m, starSize d m := by
      apply Finset.sum_congr rfl
      intro a _
      rw [top_over_card A ev hn,a.property]
    _ = _ := by simp [nsmul_eq_mul]

end
end MemoryProofs.GJChamberCounts

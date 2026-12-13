import MemoryProofs.GJStar
import Mathlib.Data.Finite.Card

namespace MemoryProofs.GJChambers

open GJBase GJLocal GJActual GJStar GJRows GJTree GJDescent GJFaces GJDeck GJTransport GJQuaternion MulAction NumberField
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000

variable {T I : Type*} [Field T] [NumberField T] [Fintype I] {d : I → ℕ}
  (A : Data I d T) (ev : ∀ i, Even (d i))

local notation "P" => GJActual.places A ev
local notation "H" => group A

def emptyMask : Mask I := fun _ => none

def whole (e : Frames A) := GJFaces.make A ev e emptyMask

def IsChamber (s : diagrams A ev) : Prop := ∃ e : Frames A, s=whole A ev e

theorem translate (g : (group A).group) (e : Frames A) :
    ∃ e' : Frames A, g • whole A ev e=whole A ev e' := by
  let e' : Frames A := fun i => ⟨localMatrix H (P i) g * (e i).val,by
    rw [Units.val_mul,Matrix.det_mul,special,(e i).property,one_mul]⟩
  refine ⟨e',Subtype.ext (funext fun c => funext fun i => ?_)⟩
  exact Subtype.ext (Prod.ext rfl (move_mul _ _ _).symm)

def color (v : Vertices P) (i : I) := (v i).val.1

def Star (v : Vertices P) :=
  {s : diagrams A ev // IsChamber A ev s ∧ s.val (color A ev v)=v}

open scoped Classical in
def flip (c : I → Bool) (i : I) (j : I) := if j=i then !(c j) else c j

def neighborAt {v : Vertices P} (s : Star A ev v) (i : I) :
    Neighbors (P i) (v i) := by
  classical
  refine ⟨s.val.val (flip (color A ev v) i) i,?_⟩
  obtain ⟨e,he⟩ := s.property.1
  have hv := congrFun s.property.2 i
  rw [he] at hv ⊢
  change endpoint (P i) (e i) (color A ev v i)=v i at hv
  exact ⟨e i,hv,by simp [whole,make,face,corner,pin,emptyMask,flip,color]⟩

theorem local_product (v : Vertices P) :
    Function.Bijective (neighborAt A ev (v:=v)) := by
  classical
  constructor
  · intro s t eq
    obtain ⟨e,he⟩ := s.property.1
    obtain ⟨f,hf⟩ := t.property.1
    apply Subtype.ext
    apply Subtype.ext
    funext c i
    have hv := congrFun s.property.2 i
    have hw := congrFun t.property.2 i
    have hn := congrArg (fun N : ∀ i, Neighbors (P i) (v i) => (N i).val) eq
    change (s.val.val (flip (color A ev v) i) i)=(t.val.val (flip (color A ev v) i) i) at hn
    rw [he] at hv hn ⊢
    rw [hf] at hw hn ⊢
    change endpoint (P i) (e i) (c i)=endpoint (P i) (f i) (c i)
    by_cases hc : c i=color A ev v i
    · rw [hc]
      exact hv.trans hw.symm
    · have hc' : c i= !(color A ev v i) := by
        cases h : color A ev v i <;> cases h' : c i <;> simp_all
      rw [hc']
      simpa [whole,make,face,corner,pin,emptyMask,flip] using hn
  · intro p
    let u : Frames A := fun i => (p i).property.choose
    have hv : (whole A ev u).val (color A ev v)=v :=
      funext fun i => (p i).property.choose_spec.1
    refine ⟨⟨whole A ev u,⟨u,rfl⟩,hv⟩,?_⟩
    funext i
    apply Subtype.ext
    change endpoint (P i) (u i) (flip (color A ev v) i i)=(p i).val
    simpa only [flip,if_pos rfl] using (p i).property.choose_spec.2

def orbitAt (n : ℕ) (c : I → Bool) (q : Table A ev n) :
    orbitRel.Quotient ((group A).Gamma n) (Vertices P) :=
  Quotient.lift (fun s : diagrams A ev => GJDeck.orbit H n (s.val c))
    (by
      intro s t h
      obtain ⟨g,hg⟩ := orbitRel_apply.mp h
      exact Quotient.sound (orbitRel_apply.mpr ⟨g,congrFun (congrArg Subtype.val hg) c⟩)) q

def StarTable (n : ℕ) (v : Vertices P) :=
  {q : Table A ev n // (∃ e, GJDeck.orbit H n (whole A ev e)=q) ∧
    orbitAt A ev n (color A ev v) q=GJDeck.orbit H n v}

def projection (n : ℕ) {v : Vertices P} (s : Star A ev v) : StarTable A ev n v where
  val := GJDeck.orbit H n s.val
  property := by
    obtain ⟨e,he⟩ := s.property.1
    exact ⟨⟨e,congrArg (GJDeck.orbit H n) he.symm⟩,congrArg (GJDeck.orbit H n) s.property.2⟩

theorem quotient_star {n : ℕ} (hn : 1 ≤ n) (v : Vertices P) :
    Function.Bijective (projection A ev n (v:=v)) := by
  constructor
  · intro s t eq
    have h := Quotient.exact (congrArg Subtype.val eq)
    obtain ⟨g,hg⟩ := orbitRel_apply.mp h
    have hx := congrFun (congrArg Subtype.val hg) (color A ev v)
    change g.val • t.val.val (color A ev v)=s.val.val (color A ev v) at hx
    rw [s.property.2,t.property.2] at hx
    letI := GJLocal.pid A.three
    have u : g.val=1 := GJFixed.fixed A ev v g.val hx
      (GJThree.level_le (group A).atThree hn g.property)
    have g1 : g=1 := Subtype.ext u
    change g • t.val=s.val at hg
    rw [g1,one_smul] at hg
    exact Subtype.ext hg.symm
  · intro q
    obtain ⟨e,he⟩ := q.property.1
    have hx := q.property.2
    rw [← he] at hx
    change GJDeck.orbit H n ((whole A ev e).val (color A ev v))=GJDeck.orbit H n v at hx
    obtain ⟨g,hg⟩ := orbitRel_apply.mp (Quotient.exact hx.symm)
    have h : IsChamber A ev (g • whole A ev e) := translate A ev g.val e
    let s : Star A ev v := ⟨g • whole A ev e,h,hg⟩
    refine ⟨s,Subtype.ext (?_ : GJDeck.orbit H n s.val=q.val)⟩
    rw [← he]
    exact Quotient.sound (orbitRel_apply.mpr ⟨g,rfl⟩)

/-- The chart orders upper chambers at a fixed lifted vertex by one
projective coordinate per place. Its inverse lifts the chamber through
that vertex before reading its endpoints. -/
theorem quotient_coordinates {n : ℕ} (hn : 1 ≤ n) (v : Vertices P) :
    ∃ b : StarTable A ev n v ≃ (∀ i, Option (fieldAt A i)),
      ∀ s : Star A ev v, ∀ (e : Frames A) (_ : s.val=whole A ev e), ∀ i,
        b (projection A ev n s) i =
          label (P i) (reduceAt A ev i) (chooseFrame P i (v i)) (e i) (color A ev v i) := by
  classical
  let w : Frames A := fun i => chooseFrame P i (v i)
  have hw (i : I) : endpoint (P i) (w i) (color A ev v i)=v i :=
    congrFun (recover_corner P v) i
  have cchart (i : I) : ∃ b : Neighbors (P i) (v i) ≃ Option (fieldAt A i),
      ∀ (e : Frame (L (A.dyadic (some i)))) (h : endpoint (P i) e (color A ev v i)=v i),
        b ⟨endpoint (P i) e (!(color A ev v i)),e,h,rfl⟩ =
          label (P i) (reduceAt A ev i) (w i) e (color A ev v i) := by
    let c := color A ev v i
    have transfer (z : (P i).Vertex) (hz : endpoint (P i) (w i) c=z) (hc : z.val.1=c) :
        ∃ b : Neighbors (P i) z ≃ Option (fieldAt A i),
          ∀ (e : Frame (L (A.dyadic (some i)))) (h : endpoint (P i) e c=z),
            b ⟨endpoint (P i) e (!c),e,by rw [hc]; exact h,by rw [hc]⟩ =
              label (P i) (reduceAt A ev i) (w i) e c := by
      subst z
      exact actual_chart A ev i (w i) c
    exact transfer (v i) (hw i) rfl
  choose cs hcs using cchart
  let lifts := Equiv.ofBijective _ (quotient_star A ev hn v)
  let chart := Equiv.ofBijective _ (local_product A ev v)
  refine ⟨lifts.symm.trans (chart.trans (Equiv.piCongrRight cs)),?_⟩
  intro s e he i
  change cs i (neighborAt A ev (lifts.symm (lifts s)) i)=_
  rw [Equiv.symm_apply_apply]
  have h : endpoint (P i) (e i) (color A ev v i)=v i := by
    have hx := congrFun s.property.2 i
    rwa [he] at hx
  rw [← hcs i (e i) h]
  apply congrArg (cs i)
  apply Subtype.ext
  change s.val.val (flip (color A ev v) i) i=endpoint (P i) (e i) (!(color A ev v i))
  simp [he,whole,make,face,corner,pin,emptyMask,flip]

theorem count {n : ℕ} (hn : 1 ≤ n) (v : Vertices P) :
    Nat.card (StarTable A ev n v)=∏ i, (2^d i+1) := by
  classical
  obtain ⟨e,_⟩ := quotient_coordinates A ev hn v
  rw [Nat.card_congr e,Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  letI : Finite (fieldAt A i) := Nat.finite_of_card_ne_zero (by rw [field_card]; positivity)
  rw [Finite.card_option,field_card]

/-- The adelic quotient, order compatibility and chamber charts hold
on the same four-place field and order. -/
theorem four_places_stars (r : ℕ) (hr : 2 ≤ r) :
    ∃ T : Type, ∃ _ : Field T, ∃ _ : NumberField T,
    ∃ A : Data (Fin 4) (GJBase.sizes r) T,
      CompactSpace (Quotient (GJWitness.rational T)) ∧
      ∃ ev : ∀ i, Even (GJBase.sizes r i),
        GJWitness.Compatible A ev ∧ GJWitness.Incidence A ev ∧
        ∀ n : ℕ, 1 ≤ n → ∀ v : Vertices (GJActual.places A ev),
          Nat.card (StarTable A ev n v)=∏ i, (2^GJBase.sizes r i+1) := by
  obtain ⟨T,ft,nt,A,_,_,_,_,_,_,_,_,Q,ev,comp,_,_,inc⟩ := GJWitness.four_places r hr
  exact ⟨T,ft,nt,A,Q,ev,comp,inc,fun _ hn v => count A ev hn v⟩

/-- The incident row in the chosen vertex frame uses exactly the
coordinate of its chamber orbit and a nonzero edge multiplier. -/
theorem rows_on_star {n : ℕ} (hn : 1 ≤ n) (v : Vertices P) (i : I)
    {k : Type*} [Field k] [Fintype (fieldAt A i)] [CharP (fieldAt A i) 2]
    (φ : fieldAt A i →+* k) (h : ℕ) :
    ∃ b : StarTable A ev n v ≃ (∀ j, Option (fieldAt A j)),
      ∀ (s : Star A ev v) (e : Frames A), s.val=whole A ev e →
        let c := color A ev v i
        let u := chooseFrame P i (v i)
        let d := GJStalk.degree (Fintype.card (fieldAt A i)) h c
        ∃ z : k, z≠0 ∧ ∀ j, GJStalk.restrict (P i) (reduceAt A ev i) φ h c u.val (e i).val () j =
          z * CSSProjectiveStalk.encoder φ (GJStalk.twist h c) d (b (projection A ev n s) i) j := by
  obtain ⟨b,hb⟩ := quotient_coordinates A ev hn v
  refine ⟨b,?_⟩
  intro s e he c u d
  have hc := congrFun s.property.2 i
  rw [he] at hc
  have hv := congrFun (recover_corner P v) i
  have inc : endpoint (P i) (e i) c=endpoint (P i) u c := hc.trans hv.symm
  have ⟨nz,eq⟩ := restriction_row (P i) (reduceAt A ev i) φ h u (e i) c inc
  exact ⟨_,nz,by rw [hb s e he i]; exact eq⟩

end
end MemoryProofs.GJChambers

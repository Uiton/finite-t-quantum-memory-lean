import MemoryProofs.GJAnchoredFibers

namespace MemoryProofs.GJAnchorFrames
open NumberField Matrix
open GJFaces GJFaceGeometry GJAnchoredFaces GJAnchoredBlocks GJBase GJLocal GJActual
open GJTree GJDescent GJVerticalMatrix GJStalkBlocks GJStalk GJStar GJRows GJCoefficients
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (a : Table A ev n)

local notation "P" => GJActual.places A ev

theorem pinned_shape (i : I) (b : Bool) (h : shape A ev a i=some b)
    (f : Factor A ev a i) : factorShape A ev i f.val=none ∨ factorShape A ev i f.val=some b := by
  rcases fixed_vertex A ev a i b h f with e|⟨u,_,e⟩
  · right
    rw [e]
    cases b <;> rfl
  · left
    rw [e,factorShape_frame]

def edgeAt (i : I) (f : Factor A ev a i) (b : Bool)
    (hb : shape A ev a i=some b) (he : factorShape A ev i f.val=none) :
    Edges A ev a i b := by
  refine ⟨f.val (!b),?_⟩
  rcases fixed_vertex A ev a i b hb f with e|⟨u,hu,e⟩
  · have z : factorShape A ev i f.val=some b := by rw [e]; cases b <;> rfl
    cases he.symm.trans z
  · exact ⟨u,hu,(congrFun e (!b)).symm⟩

theorem edgeAt_face (i : I) (f : Factor A ev a i) (b : Bool)
    (hb : shape A ev a i=some b) (he : factorShape A ev i f.val=none) :
    f.val=factorFace A ev i (edgeAt A ev a i f b hb he).property.choose none := by
  let w := edgeAt A ev a i f b hb he
  apply bool_ext b
  · have h := f.property.2 b
    simp only [hb,Option.getD_some,anchorAt] at h
    exact h.trans w.property.choose_spec.1.symm
  · exact w.property.choose_spec.2.symm

def normalized (i : I) (f : Factor A ev a i) : Frame (L (A.dyadic (some i))) :=
  if hz : factorShape A ev i f.val=none ∧ shape A ev a i≠none then
    let b := (Option.ne_none_iff_exists'.mp hz.2).choose
    let hb := (Option.ne_none_iff_exists'.mp hz.2).choose_spec
    (edgeAt A ev a i f b hb hz.1).property.choose
  else frame A ev a i

theorem normalized_vertex (i : I) (f : Factor A ev a i) (b : Bool)
    (hp : factorShape A ev i f.val=some b) :
    normalized A ev a i f=frame A ev a i :=
  dif_neg (fun h => Option.noConfusion (hp.symm.trans h.1))

theorem normalized_edge (i : I) (f : Factor A ev a i) (b : Bool)
    (hb : shape A ev a i=some b) (he : factorShape A ev i f.val=none) :
    normalized A ev a i f=(edgeAt A ev a i f b hb he).property.choose := by
  have hz : factorShape A ev i f.val=none ∧ shape A ev a i≠none :=
    ⟨he,fun h => Option.noConfusion (hb.symm.trans h)⟩
  rw [normalized,dif_pos hz]
  have e : (Option.ne_none_iff_exists'.mp hz.2).choose=b :=
    Option.some.inj ((Option.ne_none_iff_exists'.mp hz.2).choose_spec.symm.trans hb)
  have same (c : Bool) (hc : shape A ev a i=some c) (ec : c=b) :
      (edgeAt A ev a i f c hc he).property.choose=(edgeAt A ev a i f b hb he).property.choose := by
    subst c
    rfl
  exact same _ _ e

theorem normalized_face (i : I) (f : Factor A ev a i) :
    f.val=factorFace A ev i (normalized A ev a i f) (factorShape A ev i f.val) := by
  by_cases hb : shape A ev a i=none
  · have h := fixed_edge A ev a i hb f
    have he : factorShape A ev i f.val=none := h ▸ factorShape_frame A ev i _ _
    rw [he,normalized,dif_neg (fun z => z.2 hb)]
    exact h
  · obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hb
    rcases pinned_shape A ev a i b hb f with h|h
    · rw [h,normalized_edge A ev a i f b hb h]
      exact edgeAt_face A ev a i f b hb h
    · rw [h,normalized_vertex A ev a i f b h]
      rcases fixed_vertex A ev a i b hb f with e|⟨u,_,e⟩
      · exact e
      · have he : factorShape A ev i f.val=none := e ▸ factorShape_frame A ev i _ _
        cases he.symm.trans h

section Quotient

open GJThree GJQuaternion
variable (hn : 1 ≤ n)

def part (q : Upper A ev a) (i : I) : Factor A ev a i := upperProduct A ev hn a q i

theorem part_shape (q : Upper A ev a) (i : I) :
    factorShape A ev i (part A ev a hn q i).val=shape A ev q.val i := by
  let s := (anchorChart A ev hn a).symm q
  have e : project A ev a s=q := (anchorChart A ev hn a).apply_symm_apply q
  exact (factor_triangle A ev a s i).trans (congrArg (fun q : Upper A ev a => shape A ev q.val i) e)

def basisFrame (q : Upper A ev a) (i : I) := normalized A ev a i (part A ev a hn q i)

theorem part_lifted (q : Upper A ev a) (i : I) :
    (part A ev a hn q i).val=factorFace A ev i (liftedFrame A ev a q i) (shape A ev q.val i) := by
  funext c
  exact congrFun (congrFun (congrArg Subtype.val (frame_lifts A ev hn a q)) (fun _ => c)) i

theorem part_normalized (q : Upper A ev a) (i : I) :
    (part A ev a hn q i).val=factorFace A ev i (basisFrame A ev a hn q i) (shape A ev q.val i) := by
  simpa only [part_shape A ev a hn q i] using normalized_face A ev a i (part A ev a hn q i)

theorem endpoint_eq (q : Upper A ev a) (i : I) (c : Bool)
    (hc : (shape A ev q.val i).getD c=c) :
    endpoint (P i) (liftedFrame A ev a q i) c=endpoint (P i) (basisFrame A ev a hn q i) c := by
  have e := congrFun ((part_lifted A ev a hn q i).symm.trans (part_normalized A ev a hn q i)) c
  simpa only [factorFace,hc] using e

def change (q : Upper A ev a) (i : I) :=
  (liftedFrame A ev a q i).val⁻¹ * (basisFrame A ev a hn q i).val

theorem det_relative {i : I} (x y : Frame (L (A.dyadic (some i)))) :
    (x.val⁻¹*y.val).val.det=1 :=
  GJStar.relative_det x y

theorem change_fits (q : Upper A ev a) (i : I) :
    Fits (P i) (change A ev a hn q i) (shape A ev q.val i) (shape A ev q.val i) := by
  refine ⟨by cases shape A ev q.val i <;> rfl,det_relative A _ _,fun c hc => ?_⟩
  apply GJStalk.same_point
  exact congrArg (fun v => v.val.2) (endpoint_eq A ev a hn q i c hc)

def normDisp (p q : Upper A ev a) (i : I) :=
  (basisFrame A ev a hn p i).val⁻¹ * (basisFrame A ev a hn q i).val

def oldDisp (p q : Upper A ev a) (i : I) :=
  (liftedFrame A ev a p i).val⁻¹ * (liftedFrame A ev a q i).val

theorem displacement_eq (p q : Upper A ev a) (i : I) :
    oldDisp A ev a p q i * change A ev a hn q i =
      change A ev a hn p i * normDisp A ev a hn p q i := by
  unfold oldDisp change normDisp
  group

include hn in
theorem old_fits (p q : Upper A ev a) (e : Below A ev p.val q.val) (i : I) :
    Fits (P i) (oldDisp A ev a p q i) (shape A ev p.val i) (shape A ev q.val i) := by
  obtain ⟨m,h⟩ := e
  have hp : p=(⟨lower A ev m q.val,h ▸ p.property⟩ : Upper A ev a) := Subtype.ext h
  rw [hp,oldDisp,anchored_displacement A ev hn]
  exact fits A ev q.val m i

theorem norm_fits (p q : Upper A ev a) (e : Below A ev p.val q.val) (i : I) :
    Fits (P i) (normDisp A ev a hn p q i) (shape A ev p.val i) (shape A ev q.val i) := by
  have h := old_fits A ev a hn p q e i
  refine ⟨h.1,det_relative A _ _,fun c hc => ?_⟩
  have qhc : (shape A ev q.val i).getD c=c := by
    have k := h.1
    cases e : shape A ev q.val i with
    | none => rfl
    | some b =>
      rw [e] at k
      rw [← k] at hc
      exact hc
  have v := (change_fits A ev a hn q i).2.2 c qhc
  have eq : normDisp A ev a hn p q i =
      (change A ev a hn p i)⁻¹ * oldDisp A ev a p q i * change A ev a hn q i := by
    rw [mul_assoc,displacement_eq A ev a hn p q i,inv_mul_cancel_left]
  rw [eq,move_mul,move_mul,v,h.2.2 c hc]
  exact (inverse_fits (P i) _ _ (change_fits A ev a hn p i)).2.2 c hc

section Tensor

open GJTensor
variable [DecidableEq I] (tw : I → ℕ)

def factorChange (q : Upper A ev a) (i : I) (inv : Bool) :
    Matrix (Fib A ev tw q.val i) (Fib A ev tw q.val i) (Coeff d) :=
  (block (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
    (if inv then (change A ev a hn q i)⁻¹ else change A ev a hn q i)
    (shape A ev q.val i) (shape A ev q.val i))ᵀ

def transportFrame (q : Upper A ev a) (inv : Bool) :
    Matrix (StalkIndex A ev tw q.val) (StalkIndex A ev tw q.val) (Coeff d) :=
  tensor (fun i => factorChange A ev a hn tw q i inv)

theorem transport_inverse (q : Upper A ev a) :
    transportFrame A ev a hn tw q false * transportFrame A ev a hn tw q true=1 ∧
      transportFrame A ev a hn tw q true * transportFrame A ev a hn tw q false=1 := by
  have H (i : I) := invertible (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
    (kill A ev i) _ _ (change_fits A ev a hn q i)
  have z (i : I) : factorChange A ev a hn tw q i false * factorChange A ev a hn tw q i true=1 ∧
      factorChange A ev a hn tw q i true * factorChange A ev a hn tw q i false=1 := by
    constructor <;> simp only [factorChange,Bool.false_eq_true,if_false,if_true,
      ← transpose_mul,(H i).1,(H i).2,transpose_one]
  unfold transportFrame
  have z1 : (fun i => factorChange A ev a hn tw q i false * factorChange A ev a hn tw q i true)
      = (fun i => 1) := funext fun i => (z i).1
  have z2 : (fun i => factorChange A ev a hn tw q i true * factorChange A ev a hn tw q i false)
      = (fun i => 1) := funext fun i => (z i).2
  rw [tensor_mul,tensor_mul,z1,z2,tensor_one]
  exact ⟨rfl,rfl⟩

def normalBlock (p q : Upper A ev a) :
    Matrix (StalkIndex A ev tw p.val) (StalkIndex A ev tw q.val) (Coeff d) :=
  tensor (fun i => (block (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
    (normDisp A ev a hn p q i) (shape A ev p.val i) (shape A ev q.val i))ᵀ)

theorem conjugates_block (p q : Upper A ev a) (inc : Below A ev p.val q.val) :
    transportFrame A ev a hn tw p true * (pulledBlock A ev tw a p q)ᵀ =
      normalBlock A ev a hn tw p q * transportFrame A ev a hn tw q true := by
  unfold transportFrame normalBlock pulledBlock
  rw [tensor_transpose,tensor_mul,tensor_mul]
  apply congrArg tensor
  funext i
  exact transpose_change (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i) (kill A ev i)
      (old_fits A ev a hn p q inc i) (norm_fits A ev a hn p q inc i)
      (change_fits A ev a hn p i) (change_fits A ev a hn q i) (displacement_eq A ev a hn p q i)

omit [DecidableEq I] in
theorem untouched (q : Upper A ev a) {i j : I} (ne : j≠i) (b : Bool)
    (ha : Below A ev a (lower A ev (one i b) q.val)) :
    normDisp A ev a hn ⟨lower A ev (one i b) q.val,ha⟩ q j=1 := by
  unfold normDisp basisFrame
  have e : part A ev a hn ⟨lower A ev (one i b) q.val,ha⟩ j=part A ev a hn q j :=
    Subtype.ext (lifted_unchanged A ev hn a q i j ne b ha)
  rw [e,inv_mul_cancel]

omit [DecidableEq I] in
theorem changed_anchor (q : Upper A ev a) (i : I) (b : Bool) (hq : shape A ev q.val i=none)
    (ha : Below A ev a (lower A ev (one i b) q.val)) :
    shape A ev a i=some b := by
  let p := lower A ev (one i b) q.val
  have hp : shape A ev p i=some b := by rw [shape_one A ev q.val i b hq,Function.update_self]
  have h := congrFun (shape_lower A ev (shape A ev a) p) i
  rw [anchor_restriction A ev a ⟨p,ha⟩] at h
  simpa [combine,hp] using h

omit [DecidableEq I] in
theorem changed_displacement (q : Upper A ev a) (i : I) (b : Bool)
    (hq : shape A ev q.val i=none) (ha : Below A ev a (lower A ev (one i b) q.val)) :
    normDisp A ev a hn ⟨lower A ev (one i b) q.val,ha⟩ q i=
      (frame A ev a i).val⁻¹*(edgeAt A ev a i (part A ev a hn q i) b
        (changed_anchor A ev a q i b hq ha) ((part_shape A ev a hn q i).trans hq)).property.choose.val := by
  let p : Upper A ev a := ⟨lower A ev (one i b) q.val,ha⟩
  have hp : shape A ev p.val i=some b := by rw [shape_one A ev q.val i b hq,Function.update_self]
  unfold normDisp basisFrame
  rw [normalized_vertex A ev a _ _ b ((part_shape A ev a hn p i).trans hp),
    normalized_edge A ev a _ _ b (changed_anchor A ev a q i b hq ha) ((part_shape A ev a hn q i).trans hq)]

end Tensor

end Quotient

end
end MemoryProofs.GJAnchorFrames

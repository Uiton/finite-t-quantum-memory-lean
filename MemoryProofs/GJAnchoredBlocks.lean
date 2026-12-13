import MemoryProofs.GJAnchoredFaces

namespace MemoryProofs.GJAnchoredBlocks
open Matrix NumberField GJQuaternion GJTree GJThree GJStalk GJStalkBlocks GJDescent
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K L F k : Type*} [Field K] [Field L] [Field F] [Field k]
  [Fintype F] [CharP F 2] {a b : K}
  (P : Place a b L) (f : Reduction P.R F) (φ : F →+* k) (h : ℕ)

theorem identity (s : Option Bool) :
    block P f φ h 1 s s=1 := by
  cases s with
  | none =>
    ext i j
    cases i
    cases j
    simp [block,weight,Reduction.read_one,Matrix.one_apply]
  | some c =>
    have le : degree (Fintype.card F) h c < Fintype.card F := by
      obtain ⟨l,r,_⟩ := CSSProjectiveStalk.degrees (Fintype.card F) h Fintype.card_pos
      cases c <;> first | exact l | exact r
    have eq : sigma P f φ h c 1=1 := by
      rw [sigma,show side P c (1 : (Mat L)ˣ)=1 from by simp [side],f.read_one]
      exact CSSStalkAction.chart_one φ _ _ le
    cases c <;> ext i j <;> simp [block,eq,Matrix.one_apply]

theorem inverse_fits (x : (Mat L)ˣ) (s : Option Bool) (hx : Fits P x s s) :
    Fits P x⁻¹ s s := by
  refine ⟨by cases s <;> rfl,?_,?_⟩
  · have e := congrArg (fun g : (Mat L)ˣ => g.val.det) (inv_mul_cancel x)
    simpa only [Units.val_mul,Matrix.det_mul,Units.val_one,Matrix.det_one,hx.2.1,mul_one] using e
  · intro c hc
    conv_lhs => arg 2; rw [← hx.2.2 c hc]
    rw [← move_mul,inv_mul_cancel,move_one]

theorem invertible (kill : f.val P.π=0) (x : (Mat L)ˣ) (s : Option Bool) (hx : Fits P x s s) :
    block P f φ h x⁻¹ s s * block P f φ h x s s=1 ∧
      block P f φ h x s s * block P f φ h x⁻¹ s s=1 := by
  rw [block_comp P f φ h kill _ _ _ _ _ hx (inverse_fits P x s hx),
    block_comp P f φ h kill _ _ _ _ _ (inverse_fits P x s hx) hx,
    mul_inv_cancel,inv_mul_cancel,identity]
  exact ⟨rfl,rfl⟩

/-- If the displacement square commutes, vertex and edge changes
of frame conjugate the transposed physical block by inverse transposes. -/
theorem transpose_change (kill : f.val P.π=0)
    {s t : Option Bool} {x y u v : (Mat L)ˣ}
    (hx : Fits P x s t) (hy : Fits P y s t) (hu : Fits P u s s) (hv : Fits P v t t)
    (eq : x*v=u*y) :
    (block P f φ h u⁻¹ s s)ᵀ * (block P f φ h x s t)ᵀ =
      (block P f φ h y s t)ᵀ * (block P f φ h v⁻¹ t t)ᵀ := by
  have e : u⁻¹*x=y*v⁻¹ := by
    calc
      u⁻¹*x = u⁻¹*(x*v)*v⁻¹ := by group
      _ = u⁻¹*(u*y)*v⁻¹ := by rw [eq]
      _ = y*v⁻¹ := by group
  rw [← Matrix.transpose_mul,← Matrix.transpose_mul,
    block_comp P f φ h kill _ _ _ _ _ (inverse_fits P u s hu) hx,
    block_comp P f φ h kill _ _ _ _ _ hy (inverse_fits P v t hv),e]

section ProjectiveFiber

open GJStar
/-- The anchor-frame block on a vertex-to-edge step is the projective
row for the opposite endpoint, scaled by a unit. In the boundary
orientation this is the corresponding weighted column. -/
theorem anchored_column (p q : GJDescent.Frame L) (c : Bool)
    (e : endpoint P q c=endpoint P p c) :
    ∃ z : k, z≠0 ∧ ∀ j : GJStalk.Index F h c,
      (block P f φ h (p.val⁻¹*q.val) (some c) none)ᵀ j () =
        z*CSSProjectiveStalk.encoder φ (twist h c) (degree (Fintype.card F) h c)
          (label P f p q c) j := by
  obtain ⟨nz,eq⟩ := restriction_row P f φ h p q c e
  refine ⟨_,nz,?_⟩
  intro j
  cases c <;> exact eq j

end ProjectiveFiber

section ActualLifts

open GJBase GJActual GJVerticalMatrix GJAnchoredFaces GJFaces GJFaceGeometry GJRows GJCoefficients GJTransport
open MulAction
variable {T I : Type*} [Field T] [NumberField T] [Fintype I] [DecidableEq I] {d : I → ℕ}
  (A : GJBase.Data I d T) (ev : ∀ i, Even (d i)) {n : ℕ}
local notation "P" => GJActual.places A ev

def liftedFrame (a : Table A ev n) (q : Upper A ev a) (i : I) :
    Frame (GJLocal.L (A.dyadic (some i))) :=
  ⟨loc (group A) (P i) n ((anchorShift A ev a q)⁻¹) * (frame A ev q.val i).val,by
    change ((localMatrix (group A) (P i) ((anchorShift A ev a q)⁻¹).val * (frame A ev q.val i).val).val).det=1
    rw [Units.val_mul,det_mul,special,(frame A ev q.val i).property,one_mul]⟩

omit [DecidableEq I] in
theorem frame_lifts (hn : 1 ≤ n) (a : Table A ev n) (q : Upper A ev a) :
    ((anchorChart A ev hn a).symm q).val=make A ev (liftedFrame A ev a q) (shape A ev q.val) := by
  rw [lift_equals A ev hn a q,frame_face A ev q.val]
  apply Subtype.ext
  funext c i
  exact Subtype.ext (Prod.ext rfl (move_mul _ _ _).symm)

omit [DecidableEq I] in
theorem anchored_displacement (hn : 1 ≤ n) (a : Table A ev n) (q : Upper A ev a) (m : Mask I)
    (hp : Below A ev a (lower A ev m q.val)) (i : I) :
    (liftedFrame A ev a ⟨lower A ev m q.val,hp⟩ i).val⁻¹ *
      (liftedFrame A ev a q i).val=displacement A ev q.val m i := by
  let p : Upper A ev a := ⟨lower A ev m q.val,hp⟩
  let loc' := loc (group A) (P i) n
  have e := anchor_shift_comp A ev hn a q m hp
  have hm : loc' (anchorShift A ev a q) =
      loc' (shift A ev q.val m)*loc' (anchorShift A ev a p) := by
    rw [← map_mul]
    exact congrArg loc' e.symm
  change (loc' (anchorShift A ev a p)⁻¹*(frame A ev p.val i).val)⁻¹ *
    (loc' (anchorShift A ev a q)⁻¹*(frame A ev q.val i).val) = _
  unfold displacement changeFrame
  rw [map_inv,map_inv,hm]
  change _=(frame A ev p.val i).val⁻¹*(loc' (shift A ev q.val m))⁻¹*(frame A ev q.val i).val
  group

def pulledBlock (tw : I → ℕ) (a : Table A ev n) (p q : Upper A ev a) :
    Matrix (StalkIndex A ev tw q.val) (StalkIndex A ev tw p.val) (Coeff d) :=
  GJTensor.tensor (fun i => block (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
    ((liftedFrame A ev a p i).val⁻¹*(liftedFrame A ev a q i).val)
    (shape A ev p.val i) (shape A ev q.val i))

omit [DecidableEq I] in
/-- Simultaneous lifts through the anchor remove the arithmetic shift
from the local displacement in every factor. -/
theorem restriction_at_anchor (hn : 1 ≤ n) (tw : I → ℕ) (a : Table A ev n) (p q : Upper A ev a)
    (inc : Below A ev p.val q.val) :
    quotientBlock A ev tw p.val q.val inc=pulledBlock A ev tw a p q := by
  have hp := p.property
  obtain ⟨m,e⟩ := inc
  rw [quotientBlock_mask A ev hn tw _ _ _ m e]
  unfold blockAt pulledBlock
  apply congrArg GJTensor.tensor
  funext i
  have u := anchored_displacement A ev hn a q m (e ▸ hp) i
  have he : p=(⟨lower A ev m q.val,e ▸ hp⟩ : Upper A ev a) := Subtype.ext e
  rw [← he] at u
  show _ = _
  rw [u]
  have E : (frame A ev p.val i).val=(frame A ev (lower A ev m q.val) i).val :=
    congrArg (fun p : Table A ev n => (frame A ev p i).val) e
  unfold displacement
  rw [E]

end ActualLifts

section ActualFactor

open GJStar GJRows GJCoefficients GJBase GJActual GJVerticalMatrix GJAnchoredFaces GJFaces
variable {T I : Type*} [Field T] [NumberField T] [Fintype I] {d : I → ℕ}
  (A : GJBase.Data I d T) (ev : ∀ i, Even (d i)) {n : ℕ}
  (a : Table A ev n) (i : I) (b : Bool) (tw : ℕ)

local notation "P" => GJActual.places A ev

abbrev Edges := Neighbors (P i) (pinnedVertex A ev a i b)

def edgeChart : Edges A ev a i b ≃ Option (fieldAt A i) :=
  (GJStar.actual_chart A ev i (frame A ev a i) b).choose

local instance neighborFinite : Fintype (Edges A ev a i b) :=
  Fintype.ofEquiv _ (edgeChart A ev a i b).symm

def encoderAt :
    Matrix (Edges A ev a i b) (GJStalk.Index (fieldAt A i) tw b) (Coeff d) :=
  fun w j => block (P i) (reduceAt A ev i) (residueEmbedding A i) tw
    ((frame A ev a i).val⁻¹*w.property.choose.val) (some b) none () j

theorem encoderAt_factor :
    ∃ z : Edges A ev a i b → Coeff d, (∀ w, z w≠0) ∧
      ∀ w j, encoderAt A ev a i b tw w j =
        z w * CSSProjectiveStalk.encoder (residueEmbedding A i) (twist tw b)
          (degree (Fintype.card (fieldAt A i)) tw b) (edgeChart A ev a i b w) j := by
  have H (w : Edges A ev a i b) := anchored_column (P i) (reduceAt A ev i)
    (residueEmbedding A i) tw (frame A ev a i) w.property.choose b w.property.choose_spec.1
  choose z nz eq using H
  refine ⟨z,nz,fun w j => ?_⟩
  have labelEq := (GJStar.actual_chart A ev i (frame A ev a i) b).choose_spec
    w.property.choose w.property.choose_spec.1
  have ht : (⟨endpoint (P i) w.property.choose (!b),w.property.choose,w.property.choose_spec.1,rfl⟩ :
      Edges A ev a i b)=w := Subtype.ext w.property.choose_spec.2
  rw [ht] at labelEq
  have h : edgeChart A ev a i b w=label (P i) (reduceAt A ev i) (frame A ev a i) w.property.choose b := labelEq
  rw [h]
  exact eq w j

theorem encoderAt_injective : Function.Injective (encoderAt A ev a i b tw).mulVec := by
  obtain ⟨z,nz,eq⟩ := encoderAt_factor A ev a i b tw
  rw [Matrix.ext eq]
  apply GJTensor.weighted_pullback _ _ nz
  apply CSSProjectiveStalk.injective
  obtain ⟨l,r,_⟩ := CSSProjectiveStalk.degrees (Fintype.card (fieldAt A i)) tw Fintype.card_pos
  cases b <;> first | exact l | exact r

def contractionAt :=
  CSSAnchorSplit.vertical (encoderAt A ev a i b tw) (encoderAt_injective A ev a i b tw)

theorem contractionAt_d :
    (contractionAt A ev a i b tw).d = fromBlocks 0 (encoderAt A ev a i b tw)ᵀ 0 0 :=
  CSSAnchorSplit.vertical_matrix _ (encoderAt_injective A ev a i b tw)

end ActualFactor

end
end MemoryProofs.GJAnchoredBlocks

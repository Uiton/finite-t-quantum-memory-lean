import MemoryProofs.GJMixedActual
import MemoryProofs.GJAnchoredBlocks
import MemoryProofs.GJOrthogonal

namespace MemoryProofs.GJMixedBlocks
open Matrix NumberField GJQuaternion GJTree GJThree GJStalk GJStalkBlocks GJDescent
open GJComplement
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

section Transport
variable {K L F k : Type*} [Field K] [Field L] [Field F] [Field k]
  [Fintype F] [CharP F 2] {a b : K}
  (P : Place a b L) (f : Reduction P.R F) (φ : F →+* k) (h : ℕ)

theorem identity (s : Option Bool) (m : Bool) :
    mixed P f φ h 1 s s m=1 := by
  cases m
  · exact GJAnchoredBlocks.identity P f φ h s
  · cases s with
    | none =>
      ext i j
      cases i
      cases j
      simp [mixed,cblock,cweight,Reduction.read_one,Matrix.one_apply]
    | some c =>
      have le : cdeg (Fintype.card F) h c<Fintype.card F := by
        unfold cdeg
        have z := Fintype.card_pos (α:=F)
        omega
      have eq : csigma P f φ h c 1=1 := by
        rw [csigma,show side P c (1 : (Mat L)ˣ)=1 from by simp [side],f.read_one]
        exact CSSStalkAction.chart_one φ _ _ le
      cases c <;> ext i j <;> simp [mixed,cblock,eq,Matrix.one_apply]

theorem invertible (kill : f.val P.π=0) (x : (Mat L)ˣ) (s : Option Bool)
    (hx : Fits P x s s) (m : Bool) :
    mixed P f φ h x⁻¹ s s m * mixed P f φ h x s s m=1 ∧
    mixed P f φ h x s s m * mixed P f φ h x⁻¹ s s m=1 := by
  rw [mixed_comp P f φ h kill _ _ _ _ _ hx (GJAnchoredBlocks.inverse_fits P x s hx),
    mixed_comp P f φ h kill _ _ _ _ _ (GJAnchoredBlocks.inverse_fits P x s hx) hx,
    mul_inv_cancel,inv_mul_cancel,identity]
  exact ⟨rfl,rfl⟩

theorem transpose_change (kill : f.val P.π=0) {s t : Option Bool} {x y u v : (Mat L)ˣ}
    (hx : Fits P x s t) (hy : Fits P y s t) (hu : Fits P u s s) (hv : Fits P v t t)
    (eq : x*v=u*y) (m : Bool) :
    (mixed P f φ h u⁻¹ s s m)ᵀ * (mixed P f φ h x s t m)ᵀ =
      (mixed P f φ h y s t m)ᵀ * (mixed P f φ h v⁻¹ t t m)ᵀ := by
  have e : u⁻¹*x=y*v⁻¹ := by
    calc
      u⁻¹*x = u⁻¹*(x*v)*v⁻¹ := by group
      _ = u⁻¹*(u*y)*v⁻¹ := by rw [eq]
      _ = y*v⁻¹ := by group
  rw [← Matrix.transpose_mul,← Matrix.transpose_mul,
    mixed_comp P f φ h kill _ _ _ _ _ (GJAnchoredBlocks.inverse_fits P u s hu) hx,
    mixed_comp P f φ h kill _ _ _ _ _ hy (GJAnchoredBlocks.inverse_fits P v t hv),e]

end Transport

section WeightedRows
open GJStar GJResidue
open CSSStalkAction (scale rep)
variable {K L F k : Type*} [Field K] [Field L] [Field F] [Field k]
  [Fintype F] [CharP F 2] {a b : K}
  (P : Place a b L) (f : Reduction P.R F) (φ : F →+* k) (h : ℕ)

def edgeWeight (p q : Frame L) (c : Bool) : k :=
  φ ((scale (f.read (relative P p q c) *ᵥ rep none))^(2^(twist h c)*degree (Fintype.card F) h c))

theorem weighted_column (p q : Frame L) (c : Bool)
    (e : endpoint P q c=endpoint P p c) (m : Bool) :
    let z := edgeWeight P f φ h p q c
    let w := if m then z⁻¹ else z
    w≠0 ∧ ∀ j : basis (F:=F) h (some c) m,
      (mixed P f φ h (p.val⁻¹*q.val) (some c) none m)ᵀ j () =
        w * CSSProjectiveStalk.encoder φ (twist h c) (mixedDegree (Fintype.card F) h c m)
          (label P f p q c) j := by
  cases m
  · obtain ⟨nz,eq⟩ := restriction_row P f φ h p q c e
    refine ⟨nz,fun j => ?_⟩
    cases c <;> exact eq j
  · obtain ⟨nz,eq⟩ := crestriction_row P f φ h p q c e
    refine ⟨nz,fun j => ?_⟩
    cases c <;> exact eq j

end WeightedRows

section Quotient
open GJBase GJFaces GJFaceGeometry GJActual GJRows GJCoefficients GJAnchoredFaces
open GJAnchoredBlocks (liftedFrame anchored_displacement Edges edgeChart neighborFinite)
open GJVerticalMatrix (frame displacement)
open GJTransport
variable {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ} (mode : I → Bool) (tw : I → ℕ)
local notation "P" => GJActual.places A ev

def pulledBlock (a : Table A ev n) (p q : Upper A ev a) :
    Matrix (GJMixedActual.StalkIndex A ev mode tw q.val)
      (GJMixedActual.StalkIndex A ev mode tw p.val) (Coeff d) :=
  GJTensor.tensor (fun i => mixed (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
    ((liftedFrame A ev a p i).val⁻¹*(liftedFrame A ev a q i).val)
    (shape A ev p.val i) (shape A ev q.val i) (mode i))

omit [DecidableEq I] in
theorem restriction_at_anchor (hn : 1 ≤ n) (a : Table A ev n) (p q : Upper A ev a)
    (inc : Below A ev p.val q.val) :
    GJMixedActual.quotientMap A ev mode tw p.val q.val inc=pulledBlock A ev mode tw a p q := by
  have hp := p.property
  obtain ⟨m,e⟩ := inc
  rw [GJMixedActual.quotientMap_mask A ev mode hn tw _ _ _ m e]
  unfold GJMixedActual.mapAt pulledBlock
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

open GJStar
attribute [local instance] GJAnchoredBlocks.neighborFinite

variable (a : Table A ev n) (i : I) (b : Bool)
local notation "Ed" => Edges A ev a i b
local notation "Msg" => fun m => basis (F:=fieldAt A i) (tw i) (some b) m

def encoderAt (m : Bool) : Matrix Ed (Msg m) (Coeff d) :=
  fun w j => mixed (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
    ((frame A ev a i).val⁻¹*w.property.choose.val) (some b) none m () j

def rowWeight (w : Ed) : Coeff d :=
  edgeWeight (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
    (frame A ev a i) w.property.choose b

omit [DecidableEq I] in
theorem encoderAt_factor (m : Bool) :
    ∀ w : Ed, rowWeight A ev tw a i b w≠0 ∧ ∀ j,
      encoderAt A ev tw a i b m w j =
        (if m then (rowWeight A ev tw a i b w)⁻¹ else rowWeight A ev tw a i b w) *
          CSSProjectiveStalk.encoder (residueEmbedding A i) (twist (tw i) b)
            (mixedDegree (Fintype.card (fieldAt A i)) (tw i) b m) (edgeChart A ev a i b w) j := by
  intro w
  have H := weighted_column (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
    (frame A ev a i) w.property.choose b w.property.choose_spec.1
  have hz := (H false).1
  have labelEq := (GJStar.actual_chart A ev i (frame A ev a i) b).choose_spec
    w.property.choose w.property.choose_spec.1
  have ht : (⟨endpoint (P i) w.property.choose (!b),w.property.choose,w.property.choose_spec.1,rfl⟩ :
      Ed)=w := Subtype.ext w.property.choose_spec.2
  rw [ht] at labelEq
  have e : edgeChart A ev a i b w =
      label (P i) (reduceAt A ev i) (frame A ev a i) w.property.choose b := labelEq
  exact ⟨hz,fun j => by rw [e]; exact (H m).2 j⟩

omit [DecidableEq I] in
theorem encoderAt_injective (m : Bool) : Function.Injective (encoderAt A ev tw a i b m).mulVec := by
  rw [Matrix.ext (fun w j => (encoderAt_factor A ev tw a i b m w).2 j)]
  apply GJTensor.weighted_pullback
  · intro w
    have nz := (encoderAt_factor A ev tw a i b m w).1
    cases m <;> simpa using nz
  · cases m
    · apply CSSProjectiveStalk.injective
      obtain ⟨l,r,_⟩ := CSSProjectiveStalk.degrees (Fintype.card (fieldAt A i)) (tw i) Fintype.card_pos
      cases b <;> first | exact l | exact r
    · exact cinjective (residueEmbedding A i) (tw i) b

omit [DecidableEq I] in
theorem encoderAt_orthogonal :
    (encoderAt A ev tw a i b false)ᵀ * encoderAt A ev tw a i b true=0 := by
  let u := degree (Fintype.card (fieldAt A i)) (tw i) b
  let v := cdeg (Fintype.card (fieldAt A i)) (tw i) b
  have ht : u+v=Fintype.card (fieldAt A i)-1 := by
    obtain ⟨l,r,_⟩ := CSSProjectiveStalk.degrees (Fintype.card (fieldAt A i)) (tw i) Fintype.card_pos
    have h : u < Fintype.card (fieldAt A i) := by cases b <;> first | exact l | exact r
    unfold v cdeg
    change u+(Fintype.card (fieldAt A i)-1-u)=_
    omega
  have z := GJOrthogonal.ortho (residueEmbedding A i) (twist (tw i) b) u v ht
  ext x y
  rw [Matrix.mul_apply,Matrix.zero_apply]
  have e (w : Ed) :
      (encoderAt A ev tw a i b false)ᵀ x w * encoderAt A ev tw a i b true w y =
        CSSProjectiveStalk.encoder (residueEmbedding A i) (twist (tw i) b) u (edgeChart A ev a i b w) x *
        CSSProjectiveStalk.encoder (residueEmbedding A i) (twist (tw i) b) v (edgeChart A ev a i b w) y := by
    simp only [Matrix.transpose_apply,(encoderAt_factor A ev tw a i b false w).2,
      (encoderAt_factor A ev tw a i b true w).2,Bool.false_eq_true,if_false,if_true,mixedDegree,u,v]
    rw [mul_mul_mul_comm,mul_inv_cancel₀ (encoderAt_factor A ev tw a i b false w).1,one_mul]
    rfl
  simp only [e]
  change (∑ w, (fun t => CSSProjectiveStalk.encoder (residueEmbedding A i) (twist (tw i) b) u t x *
    CSSProjectiveStalk.encoder (residueEmbedding A i) (twist (tw i) b) v t y) (edgeChart A ev a i b w))=0
  let g (t : Option (fieldAt A i)) :=
    CSSProjectiveStalk.encoder (residueEmbedding A i) (twist (tw i) b) u t x *
    CSSProjectiveStalk.encoder (residueEmbedding A i) (twist (tw i) b) v t y
  exact ((edgeChart A ev a i b).sum_comp g).trans (congrFun (congrFun z x) y)

def contractionAt (m : Bool) :=
  CSSAnchorSplit.vertical (encoderAt A ev tw a i b m) (encoderAt_injective A ev tw a i b m)

omit [DecidableEq I] in
theorem contractionAt_d (m : Bool) :
    (contractionAt A ev tw a i b m).d=fromBlocks 0 (encoderAt A ev tw a i b m)ᵀ 0 0 :=
  CSSAnchorSplit.vertical_matrix _ (encoderAt_injective A ev tw a i b m)

end Quotient
end
end MemoryProofs.GJMixedBlocks

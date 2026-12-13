import MemoryProofs.GJWitness
import MemoryProofs.GJResidue

namespace MemoryProofs.GJStar

open Matrix IsLocalRing
open GJThree GJQuaternion GJTree GJDescent GJStalk GJResidue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K E F : Type*} [Field K] [Field E] [Field F] {a b : K}
  (P : Place a b E) (f : Reduction P.R F)

theorem exchange_reverse (g : (Mat E)ˣ) :
    P.swap*g*P.swap⁻¹=P.swap⁻¹*g*P.swap := by
  apply Units.ext
  rw [P.exchange]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Place.swap,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,P.nz] <;>
    (first | ring1 | field_simp [P.nz])

theorem swap_integral (g : (Mat E)ˣ) (det : g.val.det=1)
    (hg : move g (standard P.R)=standard P.R) :
    move (P.swap⁻¹*g*P.swap) (standard P.R)=standard P.R ↔ P.π⁻¹*g.val 1 0 ∈ P.R := by
  have ri := ((fixes _ _).mp hg).1
  have inv : g.inv 1 0 = -g.val 1 0 := by
    have h : g.val.adjugate*g.val=1 := by rw [Matrix.adjugate_mul,det,one_smul]
    rw [← Matrix.inv_eq_left_inv g.inv_val,Matrix.inv_eq_left_inv h]
    simp [Matrix.adjugate_fin_two]
  rw [fixes]
  constructor
  · intro h
    have z := h.1 0 1
    rw [P.exchange] at z
    exact z
  · intro h
    have go (m : (Mat E)ˣ) (hm : ∀ i j, m.val i j ∈ P.R) (z : P.π⁻¹*m.val 1 0 ∈ P.R) :
        ∀ i j, (P.swap⁻¹*m*P.swap).val i j ∈ P.R := by
      rw [P.exchange]
      intro i j
      fin_cases i <;> fin_cases j
      · exact hm 1 1
      · exact z
      · exact P.R.mul_mem P.mem (hm 0 1)
      · exact hm 0 0
    refine ⟨go g ri h,?_⟩
    change ∀ i j, ((P.swap⁻¹*g*P.swap)⁻¹).val i j ∈ P.R
    rw [show (P.swap⁻¹*g*P.swap)⁻¹=P.swap⁻¹*g⁻¹*P.swap by group]
    apply go g⁻¹ ((fixes _ _).mp hg).2
    change P.π⁻¹*g.inv 1 0 ∈ P.R
    rw [inv,mul_neg]
    exact P.R.neg_mem h

theorem oppose (c : Bool) (g : (Mat E)ˣ) :
    side P (!c) g=P.swap⁻¹*side P c g*P.swap := by
  cases c
  · simp [side,Place.origin]
  · simp only [Bool.not_true,side,Place.origin,ite_false,ite_true,inv_one,one_mul,mul_one]
    rw [← exchange_reverse P g]
    simp [Place.origin]
    group

theorem fixes_side (c : Bool) (g : (Mat E)ˣ) :
    move g (Base P c)=Base P c ↔ move (side P c g) (standard P.R)=standard P.R := by
  refine ⟨integral P c g,fun h => ?_⟩
  have q := congrArg (move (P.origin c)) h
  rw [← move_mul] at q
  have eq : P.origin c*side P c g=g*P.origin c := by unfold side; group
  rw [eq,move_mul] at q
  exact q

theorem side_det (c : Bool) (g : (Mat E)ˣ) (h : g.val.det=1) :
    (side P c g).val.det=1 := by
  have eq := congrArg (fun u : (Mat E)ˣ => u.val.det) (inv_mul_cancel (P.origin c))
  simp only [Units.val_mul,det_mul,Units.val_one,det_one] at eq
  simp only [side,Units.val_mul,det_mul,h,mul_one,eq]

theorem other (c : Bool) (g : (Mat E)ˣ) (det : g.val.det=1)
    (hg : move g (Base P c)=Base P c)
    (ker : ∀ x ∈ P.R, f.val x=0 ↔ P.π⁻¹*x ∈ P.R) :
    move g (Base P (!c))=Base P (!c) ↔ f.read (side P c g) 1 0=0 := by
  have ok := (fixes_side P c g).mp hg
  rw [fixes_side,oppose,swap_integral P _ (side_det P _ _ det) ok]
  exact (ker _ (((fixes _ _).mp ok).1 1 0)).symm

section Coordinates

open CSSStalkAction (coord rep scale reconstruct coord_smul scale_ne move_back)

theorem endpoint_iff (v e : Frame E) (c : Bool) :
    endpoint P e c=endpoint P v c ↔ move (v.val⁻¹*e.val) (Base P c)=Base P c := by
  constructor
  · intro h
    have eq := congrArg (fun w : P.Vertex => w.val.2) h
    change move e.val (Base P c)=move v.val (Base P c) at eq
    rw [move_mul,eq,← move_mul,inv_mul_cancel,move_one]
  · intro h
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change move e.val (Base P c)=move v.val (Base P c)
    calc
      move e.val (Base P c)=move v.val (move (v.val⁻¹*e.val) (Base P c)) := by
        rw [← move_mul,← mul_assoc,mul_inv_cancel,one_mul]
      _ = _ := by rw [h]

theorem relative_det (v e : Frame E) : (v.val⁻¹*e.val).val.det=1 := by
  have eq := congrArg (fun g : (Mat E)ˣ => g.val.det) (inv_mul_cancel v.val)
  simp only [Units.val_mul,det_mul,Units.val_one,det_one,v.property,mul_one] at eq
  simp only [Units.val_mul,det_mul,eq,e.property,mul_one]

def relative (v e : Frame E) (c : Bool) := side P c (v.val⁻¹*e.val)

theorem relative_comp (v w e : Frame E) (c : Bool) :
    relative P w e c=relative P w v c*relative P v e c := by
  unfold relative side
  group

theorem relative_inv (v w : Frame E) (c : Bool) :
    relative P w v c=(relative P v w c)⁻¹ := by
  unfold relative side
  group

theorem relative_integral (v e : Frame E) (c : Bool)
    (h : endpoint P e c=endpoint P v c) :
    move (relative P v e c) (standard P.R)=standard P.R :=
  integral P c _ ((endpoint_iff P v e c).mp h)

def label (v e : Frame E) (c : Bool) : Option F :=
  CSSStalkAction.move (f.read (relative P v e c)) none

theorem label_none (g : Mat F) : CSSStalkAction.move g none=none ↔ g 1 0=0 := by
  have eq : (g *ᵥ rep none) 1=g 1 0 := by
    simp [rep,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  simp [CSSStalkAction.move,coord,eq]

theorem label_equiv (v e w : Frame E) (c : Bool)
    (he : endpoint P e c=endpoint P v c) (hw : endpoint P w c=endpoint P v c)
    (ker : ∀ x ∈ P.R, f.val x=0 ↔ P.π⁻¹*x ∈ P.R) :
    label P f v e c=label P f v w c ↔ endpoint P e (!c)=endpoint P w (!c) := by
  let g := relative P v w c
  let h := relative P v e c
  have hg : move g (standard P.R)=standard P.R := relative_integral P v w c hw
  have hh : move h (standard P.R)=standard P.R := relative_integral P v e c he
  have hi : move g⁻¹ (standard P.R)=standard P.R := by
    conv_lhs => arg 2; rw [← hg]
    rw [← move_mul,inv_mul_cancel,move_one]
  have inv : f.read g⁻¹*f.read g=1 := by
    rw [← f.product _ _ hi hg,inv_mul_cancel,f.read_one]
  have invh : f.read h⁻¹*f.read h=1 := by
    have hj : move h⁻¹ (standard P.R)=standard P.R := by
      conv_lhs => arg 2; rw [← hh]
      rw [← move_mul,inv_mul_cancel,move_one]
    rw [← f.product _ _ hj hh,inv_mul_cancel,f.read_one]
  have mul : CSSStalkAction.move (f.read g⁻¹ * f.read h) none =
      CSSStalkAction.move (f.read g⁻¹) (label P f v e c) := by
    change coord ((f.read g⁻¹*f.read h) *ᵥ rep none)=_
    rw [← Matrix.mulVec_mulVec]
    change coord (f.read g⁻¹ *ᵥ (f.read h *ᵥ rep none))=_
    rw [reconstruct (f.read h *ᵥ rep none),Matrix.mulVec_smul,coord_smul _ (scale_ne _ _ invh _)]
    rfl
  have back := move_back _ _ inv (none : Option F)
  change CSSStalkAction.move (f.read g⁻¹) (label P f v w c)=none at back
  rw [endpoint_iff P w e,
    other P f c _ (relative_det w e) ((endpoint_iff P w e c).mp (he.trans hw.symm)) ker,
    ← label_none]
  change _ ↔ CSSStalkAction.move (f.read (relative P w e c)) none=none
  rw [relative_comp P v w e,relative_inv P v w,f.product _ _ hi hh,mul,← back]
  exact (CSSStalkAction.permutation _ _ (mul_eq_one_comm.mp inv)).injective.eq_iff.symm

end Coordinates

section LocalNeighbors

/-- The opposite endpoints of the normalized edges at a given vertex. -/
def Neighbors (v : P.Vertex) :=
  {w : P.Vertex // ∃ e : Frame E, endpoint P e v.val.1=v ∧ endpoint P e (!v.val.1)=w}

theorem lift_line (sur : Function.Surjective f.hom) (x : Option F) :
    ∃ g : (Mat E)ˣ, g.val.det=1 ∧ move g (standard P.R)=standard P.R ∧
      f.read g *ᵥ CSSStalkAction.rep none=CSSStalkAction.rep x := by
  cases x with
  | none => exact ⟨1,by simp,by simp,by rw [Reduction.read_one,one_mulVec]⟩
  | some x =>
    obtain ⟨y,hy⟩ := sur x
    refine ⟨affineLift y.val,by simp [affineLift,det_fin_two],?_,?_⟩
    · apply (fixes _ _).mpr
      constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
        simp [affineLift,P.R.one_mem,P.R.zero_mem,y.property]
    · have e := (f.on_ring y.property).trans hy
      have one := (f.on_ring P.R.one_mem).trans (map_one f.hom)
      funext i
      fin_cases i <;> simp [Reduction.read,affineLift,Matrix.mulVec,dotProduct,
        Fin.sum_univ_two,CSSStalkAction.rep,e,one]

theorem frames (sur : Function.Surjective f.hom) (v : Frame E) (c : Bool) (x : Option F) :
    ∃ e : Frame E, endpoint P e c=endpoint P v c ∧
      label P f v e c=x := by
  obtain ⟨g,det,ok,rep'⟩ := lift_line P f sur x
  let u := P.origin c
  have id : u.val.det*(u⁻¹).val.det=1 := by
    rw [← det_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,det_one]
  let e : Frame E := ⟨v.val*(u*g*u⁻¹),by
    simp only [Units.val_mul,det_mul,v.property,det,one_mul,mul_one,id]⟩
  have rel : relative P v e c=g := by unfold relative side e u; dsimp; group
  have fixed : move (relative P v e c) (standard P.R)=standard P.R := rel.symm ▸ ok
  refine ⟨e,(endpoint_iff P v e c).mpr ((fixes_side P c _).mpr fixed),?_⟩
  unfold label CSSStalkAction.move
  rw [rel,rep']
  cases x <;> simp [CSSStalkAction.coord,CSSStalkAction.rep]

theorem chart (sur : Function.Surjective f.hom) (v : Frame E) (c : Bool)
    (ker : ∀ x ∈ P.R, f.val x=0 ↔ P.π⁻¹*x ∈ P.R) :
    ∃ b : Neighbors P (endpoint P v c) ≃ Option F,
      ∀ (e : Frame E) (h : endpoint P e c=endpoint P v c),
        b ⟨endpoint P e (!c),e,h,rfl⟩=label P f v e c := by
  let t := fun w : Neighbors P (endpoint P v c) => w.property.choose
  have tc (w : Neighbors P (endpoint P v c)) : endpoint P (t w) c=endpoint P v c :=
    w.property.choose_spec.1
  have tw (w : Neighbors P (endpoint P v c)) : endpoint P (t w) (!c)=w.val :=
    w.property.choose_spec.2
  let b := fun w => label P f v (t w) c
  have eq (e : Frame E) (h : endpoint P e c=endpoint P v c) :
      b ⟨endpoint P e (!c),e,h,rfl⟩=label P f v e c := by
    let w : Neighbors P (endpoint P v c) := ⟨endpoint P e (!c),e,h,rfl⟩
    exact (label_equiv P f v _ e c (tc w) h ker).mpr (tw w)
  refine ⟨Equiv.ofBijective b ⟨?_,?_⟩,eq⟩
  · intro w z hz
    exact Subtype.ext ((tw w).symm.trans (((label_equiv P f v _ _ c (tc w) (tc z) ker).mp hz).trans (tw z)))
  · intro x
    obtain ⟨e,h,l⟩ := frames P f sur v c x
    exact ⟨⟨endpoint P e (!c),e,h,rfl⟩,(eq e h).trans l⟩

end LocalNeighbors

section LatticeNeighbors

open CSSStalkAction (rep)

def reducedVec (x : Vec E) : Vec F := fun i => f.val (x i)

theorem swap_lattice (x : Vec E) :
    x ∈ Base P true ↔ x 0 ∈ P.R ∧ P.π⁻¹*x 1 ∈ P.R := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    change ∀ i, v i ∈ P.R at hv
    have e0 : (P.swap.val *ᵥ v) 0=v 1 := by
      simp [Place.swap,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    have e1 : (P.swap.val *ᵥ v) 1=P.π*v 0 := by
      simp [Place.swap,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    rw [show (P.origin true).val=P.swap.val from rfl,e0,e1,← mul_assoc,inv_mul_cancel₀ P.nz,one_mul]
    exact ⟨hv 1,hv 0⟩
  · rintro ⟨h0,h1⟩
    refine ⟨![P.π⁻¹*x 1,x 0],?_,?_⟩
    · intro i
      fin_cases i
      · exact h1
      · exact h0
    · funext i
      fin_cases i <;> simp [Place.origin,Place.swap,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        ← mul_assoc,P.nz]

theorem in_standard_neighbor (x : Vec E)
    (ker : ∀ t ∈ P.R, f.val t=0 ↔ P.π⁻¹*t ∈ P.R) :
    x ∈ Base P true ↔ x ∈ standard P.R ∧ (reducedVec P f x) 1=0 := by
  rw [swap_lattice]
  constructor
  · rintro ⟨h0,h1⟩
    have h : x 1 ∈ P.R := by
      have k := P.R.mul_mem P.mem h1
      rwa [← mul_assoc,mul_inv_cancel₀ P.nz,one_mul] at k
    exact ⟨fun i => by fin_cases i <;> assumption,(ker _ h).2 h1⟩
  · rintro ⟨h,z⟩
    exact ⟨h 0,(ker _ (h 1)).1 z⟩

theorem reduced_move (g : (Mat E)ˣ) (hg : move g (standard P.R)=standard P.R)
    (x : Vec E) (hx : x ∈ standard P.R) :
    reducedVec P f (g.val *ᵥ x)=f.read g *ᵥ reducedVec P f x := by
  have hi := ((fixes _ _).mp hg).1
  have hz : g.val *ᵥ x ∈ standard P.R := hg ▸ ⟨x,hx,rfl⟩
  let u : Vec P.R := fun i => ⟨x i,hx i⟩
  let m : Mat P.R := fun i j => ⟨g.val i j,hi i j⟩
  funext i
  unfold reducedVec
  rw [f.on_ring (hz i)]
  change f.hom ((m *ᵥ u) i)=(f.read g *ᵥ fun j => f.val (x j)) i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul,
    show ∀ j, f.hom (u j)=f.val (x j) from fun j => (f.on_ring (hx j)).symm,
    show ∀ j, f.hom (m i j)=f.read g i j from fun j => (f.on_ring (hi i j)).symm]

/-- The usual rank-one residue condition for the normalized even vertex. -/
theorem residue_preimage (g : (Mat E)ˣ) (hg : move g (standard P.R)=standard P.R)
    (ker : ∀ t ∈ P.R, f.val t=0 ↔ P.π⁻¹*t ∈ P.R) (x : Vec E) :
    x ∈ move g (Base P true) ↔ x ∈ standard P.R ∧
      ∃ t : F, reducedVec P f x=t • (f.read g *ᵥ rep (none : Option F)) := by
  have hi : move g⁻¹ (standard P.R)=standard P.R := by
    conv_lhs => arg 2; rw [← hg]
    rw [← move_mul,inv_mul_cancel,move_one]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hs,hz⟩ := (in_standard_neighbor P f y ker).mp hy
    refine ⟨hg ▸ ⟨y,hs,rfl⟩,reducedVec P f y 0,?_⟩
    have sy : reducedVec P f y=(reducedVec P f y 0) • rep (none : Option F) := by
      funext i
      fin_cases i <;> simp [rep,hz,Pi.smul_apply,smul_eq_mul]
    rw [reduced_move P f g hg y hs]
    conv_lhs => rw [sy]
    rw [Matrix.mulVec_smul]
  · rintro ⟨hx,t,ht⟩
    let y := (g⁻¹).val *ᵥ x
    have hy : y ∈ standard P.R := hi ▸ ⟨x,hx,rfl⟩
    have inv : f.read g⁻¹*f.read g=1 := by rw [← f.product _ _ hi hg,inv_mul_cancel,f.read_one]
    have rem : reducedVec P f y=t • rep (none : Option F) := by
      rw [show y=(g⁻¹).val *ᵥ x from rfl,reduced_move P f _ hi x hx,ht,Matrix.mulVec_smul,
        Matrix.mulVec_mulVec,inv,one_mulVec]
    refine ⟨y,(in_standard_neighbor P f y ker).mpr ⟨hy,?_⟩,?_⟩
    · rw [rem]; simp [rep]
    · rw [show y=(g⁻¹).val *ᵥ x from rfl,Matrix.mulVec_mulVec,← Units.val_mul,
        mul_inv_cancel,Units.val_one,one_mulVec]

end LatticeNeighbors

section Normalization

open CSSStalkAction (rep)

def dilate (s : Set (Vec E)) := (fun x : Vec E => P.π • x) '' s

theorem dilate_move (u : (Mat E)ˣ) (s : Set (Vec E)) :
    dilate P (move u s)=move u (dilate P s) := by
  simp only [dilate,move,Set.image_image,Function.comp_def,Matrix.mulVec_smul]

theorem dilate_swap :
    dilate P (move P.swap⁻¹ (standard P.R))=Base P true := by
  have eq : P.π • (P.swap⁻¹).val=P.swap.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Place.swap,P.nz]
  unfold dilate Base move
  rw [Set.image_image]
  apply congrArg (fun h : Vec E → Vec E => h '' standard P.R)
  funext x
  exact (Matrix.smul_mulVec_assoc _ _ _).symm.trans (by rw [eq]; rfl)

/-- In the vertex frame an odd-to-even endpoint must be rescaled
by the uniformizer. Both colors then yield an integral sublattice. -/
def normalize (v : Frame E) (c : Bool) (s : Set (Vec E)) :=
  let t := move (v.val*P.origin c)⁻¹ s
  if c then dilate P t else t

theorem normalize_endpoint (v e : Frame E) (c : Bool) :
    normalize P v c (endpoint P e (!c)).val.2 =
      move (relative P v e c) (Base P true) := by
  change (if c then dilate P (move (v.val*P.origin c)⁻¹ (move e.val (Base P (!c))))
      else move (v.val*P.origin c)⁻¹ (move e.val (Base P (!c))))=_
  cases c
  · simp only [Bool.false_eq_true,if_false,Bool.not_false,← move_mul]
    simp [relative,side,Place.origin]
  · simp only [if_true,Bool.not_true,← move_mul]
    have eq : ((v.val*P.origin true)⁻¹*e.val)=relative P v e true*P.swap⁻¹ := by
      simp only [relative,side,Place.origin,if_true]
      group
    rw [eq,move_mul,dilate_move]
    simp only [Base,Place.origin,Bool.false_eq_true,if_false,move_one]
    rw [dilate_swap]
    rfl

theorem normalized_lattice (v e : Frame E) (c : Bool)
    (h : endpoint P e c=endpoint P v c)
    (ker : ∀ t ∈ P.R, f.val t=0 ↔ P.π⁻¹*t ∈ P.R) (x : Vec E) :
    x ∈ normalize P v c (endpoint P e (!c)).val.2 ↔ x ∈ standard P.R ∧
      ∃ t : F, reducedVec P f x=t • (f.read (relative P v e c) *ᵥ rep (none : Option F)) := by
  rw [normalize_endpoint]
  exact residue_preimage P f _ (relative_integral P v e c h) ker x

theorem all_lattices (sur : Function.Surjective f.hom)
    (ker : ∀ t ∈ P.R, f.val t=0 ↔ P.π⁻¹*t ∈ P.R) (v : Frame E) (c : Bool) (l : Option F) :
    ∃ e : Frame E, endpoint P e c=endpoint P v c ∧
      ∀ x : Vec E, x ∈ normalize P v c (endpoint P e (!c)).val.2 ↔
        x ∈ standard P.R ∧ ∃ t : F, reducedVec P f x=t • rep l := by
  obtain ⟨e,h,he⟩ := frames P f sur v c l
  refine ⟨e,h,fun x => ?_⟩
  rw [normalized_lattice P f v e c h ker]
  let g := relative P v e c
  let m := f.read g *ᵥ rep none
  have hg := relative_integral P v e c h
  have hi : move g⁻¹ (standard P.R)=standard P.R := by
    conv_lhs => arg 2; rw [← hg]
    rw [← move_mul,inv_mul_cancel,move_one]
  have inv : f.read g⁻¹*f.read g=1 := by rw [← f.product _ _ hi hg,inv_mul_cancel,f.read_one]
  have s := CSSStalkAction.scale_ne _ _ inv (none : Option F)
  have repr := CSSStalkAction.reconstruct m
  change m=CSSStalkAction.scale m • rep (label P f v e c) at repr
  rw [he] at repr
  change (_ ∧ ∃ t : F, reducedVec P f x=t • m) ↔ _
  constructor
  · rintro ⟨hx,t,ht⟩
    refine ⟨hx,t*CSSStalkAction.scale m,?_⟩
    calc
      reducedVec P f x=t • m := ht
      _ = t • (CSSStalkAction.scale m • rep l) := congrArg (fun u => t • u) repr
      _ = _ := (MulAction.mul_smul _ _ _).symm
  · rintro ⟨hx,t,ht⟩
    refine ⟨hx,t/(CSSStalkAction.scale m),?_⟩
    calc
      reducedVec P f x=t • rep l := ht
      _ = (t/CSSStalkAction.scale m) • (CSSStalkAction.scale m • rep l) := by
        rw [← MulAction.mul_smul,div_mul_cancel₀ _ s]
      _ = _ := congrArg (fun u => (t/CSSStalkAction.scale m) • u) repr.symm

end Normalization

section StalkRows

open CSSStalkAction (rep scale move_back scale_ne)
open CSSProjectiveStalk (encoder)

variable {k : Type*} [Field k] [Fintype F] [CharP F 2]

theorem restriction_row (φ : F →+* k) (h : ℕ) (v e : Frame E) (c : Bool)
    (inc : endpoint P e c=endpoint P v c) :
    let g := f.read (relative P v e c)
    let scalar := φ ((scale (g *ᵥ rep none))^(2^(twist h c)*degree (Fintype.card F) h c))
    scalar ≠ 0 ∧ ∀ j, restrict P f φ h c v.val e.val () j =
      scalar * encoder φ (twist h c) (degree (Fintype.card F) h c) (label P f v e c) j := by
  intro g scalar
  let u := relative P v e c
  have hu : move u (standard P.R)=standard P.R := relative_integral P v e c inc
  have hi : move u⁻¹ (standard P.R)=standard P.R := by
    conv_lhs => arg 2; rw [← hu]
    rw [← move_mul,inv_mul_cancel,move_one]
  have inv : f.read u⁻¹*g=1 := by
    change f.read u⁻¹*f.read u=1
    rw [← f.product _ _ hi hu,inv_mul_cancel,f.read_one]
  refine ⟨(map_ne_zero φ).2 (pow_ne_zero _ (scale_ne _ _ inv _)),?_⟩
  intro j
  have eq : (encoder φ (twist h c) (degree (Fintype.card F) h c) none) =
      eval φ h c () := rfl
  have H := CSSStalkAction.incident_action φ (twist h c) (degree (Fintype.card F) h c) g none j
  change (∑ a, encoder φ _ _ none a * CSSStalkAction.chart φ _ _ g a j) = _ at H
  simpa only [eq,restrict,Matrix.mul_apply,sigma,relative,g,scalar,label] using H

end StalkRows

section ArithmeticPlaces

open GJBase GJLocal GJActual GJRows NumberField
open scoped NumberField WithZero
variable {T I : Type*} [Field T] [NumberField T] [Fintype I] {d : I → ℕ}
  (A : Data I d T) (ev : ∀ i, Even (d i))

local notation "P" => GJActual.places A ev

theorem actual_kernel (i : I) (x : L (A.dyadic (some i))) (hx : x ∈ (P i).R) :
    (reduceAt A ev i).val x=0 ↔ (P i).π⁻¹*x ∈ (P i).R := by
  let w := A.dyadic (some i)
  have r := (local_data A ev i).2.1
  have h : x ∈ O w := by rwa [r] at hx
  let y : O w := ⟨x,h⟩
  have H : (P i).π ∈ O w := by
    have hp := (P i).mem
    rwa [r] at hp
  let p : O w := ⟨(P i).π,H⟩
  rw [Reduction.on_ring _ hx]
  change residue (O w) y=0 ↔ _
  rw [residue_eq_zero_iff]
  change y ∈ maximalIdeal (GJCompletion.R (L w)) ↔ _
  rw [GJCompletion.principal (show Valued.v (p : L w)=GJCompletion.cut 1
    from (local_data A ev i).2.2),Ideal.mem_span_singleton,r]
  constructor
  · rintro ⟨z,hz⟩
    have q : x=(P i).π*z.val := congrArg Subtype.val hz
    rw [q,← mul_assoc,inv_mul_cancel₀ (P i).nz,one_mul]
    exact z.property
  · intro hz
    refine ⟨⟨_,hz⟩,Subtype.ext ?_⟩
    change x=(P i).π*((P i).π⁻¹*x)
    rw [← mul_assoc,mul_inv_cancel₀ (P i).nz,one_mul]

theorem actual_surjective (i : I) : Function.Surjective (reduceAt A ev i).hom := by
  intro x
  obtain ⟨y,hy⟩ := residue_surjective (R:=O (A.dyadic (some i))) x
  have h : y.val ∈ (P i).R := by rw [(local_data A ev i).2.1]; exact y.property
  exact ⟨⟨y.val,h⟩,hy⟩

theorem actual_chart (i : I) (v : Frame (L (A.dyadic (some i)))) (c : Bool) :
    ∃ b : Neighbors (P i) (endpoint (P i) v c) ≃ Option (fieldAt A i),
      ∀ (e : Frame (L (A.dyadic (some i))))
        (h : endpoint (P i) e c=endpoint (P i) v c),
        b ⟨endpoint (P i) e (!c),e,h,rfl⟩=label (P i) (reduceAt A ev i) v e c := by
  apply chart (P i) (reduceAt A ev i) (actual_surjective A ev i) v c (actual_kernel A ev i)

theorem actual_lattices (i : I) (v : Frame (L (A.dyadic (some i)))) (c : Bool)
    (l : Option (fieldAt A i)) :
    ∃ e : Frame (L (A.dyadic (some i))), endpoint (P i) e c=endpoint (P i) v c ∧
      ∀ x : Vec (L (A.dyadic (some i))),
        x ∈ normalize (P i) v c (endpoint (P i) e (!c)).val.2 ↔
        x ∈ standard (P i).R ∧
          ∃ t : fieldAt A i, reducedVec (P i) (reduceAt A ev i) x=t • CSSStalkAction.rep l :=
  all_lattices (P i) (reduceAt A ev i) (actual_surjective A ev i) (actual_kernel A ev i) v c l

end ArithmeticPlaces

end
end MemoryProofs.GJStar

import MemoryProofs.GJTree
import MemoryProofs.CSSStalkAction

namespace MemoryProofs.GJStalk
open Matrix MemoryProofs.GJTree MemoryProofs.GJThree
open MemoryProofs.CSSStalkAction MemoryProofs.CSSProjectiveStalk
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {L F : Type*} [Field L] [Field F]

/-- Reduction is used only on integral entries. Its extension outside
the integral ring lets matrix identities use ordinary rewriting. -/
structure Reduction (R : Subring L) (F : Type*) [Field F] where
  hom : R →+* F

namespace Reduction
variable {R : Subring L} (f : Reduction R F)

open scoped Classical in
def val (x : L) : F := if h : x ∈ R then f.hom ⟨x,h⟩ else 0

theorem on_ring {x : L} (h : x ∈ R) : f.val x=f.hom ⟨x,h⟩ := by
  unfold val
  rw [dif_pos h]

theorem mul {x y : L} (hx : x ∈ R) (hy : y ∈ R) : f.val (x*y)=f.val x*f.val y := by
  rw [f.on_ring (R.mul_mem hx hy),f.on_ring hx,f.on_ring hy,← map_mul]
  rfl

def read (g : (Mat L)ˣ) : Mat F := g.val.map f.val

theorem lift_read (g : (Mat L)ˣ) (h : move g (standard R)=standard R) :
    ∃ m : Mat R, R.subtype.mapMatrix m=g.val ∧ f.hom.mapMatrix m=f.read g := by
  refine ⟨fun i j => ⟨g.val i j,((fixes g R).mp h).1 i j⟩,rfl,?_⟩
  ext i j
  exact (f.on_ring (((fixes g R).mp h).1 i j)).symm

theorem compare (m : Mat R) (u : (Mat L)ˣ) (h : R.subtype.mapMatrix m=u.val) :
    f.hom.mapMatrix m=f.read u := by
  ext i j
  change f.hom (m i j)=f.val (u.val i j)
  rw [← h]
  exact (f.on_ring (m i j).property).symm

@[simp] theorem read_one : f.read 1=1 := by
  rw [← f.compare 1 1 (by rw [map_one]; rfl),map_one]

theorem product (g h : (Mat L)ˣ) (hg : move g (standard R)=standard R)
    (hh : move h (standard R)=standard R) : f.read (g*h)=f.read g*f.read h := by
  obtain ⟨m,a,b⟩ := f.lift_read g hg
  obtain ⟨n,c,d⟩ := f.lift_read h hh
  rw [← b,← d,← map_mul]
  exact (f.compare _ _ (by rw [map_mul,a,c,Units.val_mul])).symm

theorem special (g : (Mat L)ˣ) (hg : move g (standard R)=standard R)
    (det : g.val.det=1) : (f.read g).det=1 := by
  obtain ⟨m,a,b⟩ := f.lift_read g hg
  have e : m.det=1 := by
    apply Subtype.ext
    change R.subtype m.det=R.subtype 1
    rw [RingHom.map_det,a,det,map_one]
  rw [← b,← RingHom.map_det,e,map_one]

end Reduction

variable {K : Type*} [Field K] {a b : K} (P : Place a b L)
  (f : Reduction P.R F)

def side (c : Bool) (g : (Mat L)ˣ) := (P.origin c)⁻¹*g*P.origin c

def Base (c : Bool) := move (P.origin c) (standard P.R)

theorem integral (c : Bool) (g : (Mat L)ˣ) (h : move g (Base P c)=Base P c) :
    move (side P c g) (standard P.R)=standard P.R := by
  unfold Base at h
  rw [side,move_mul,move_mul,h,← move_mul,inv_mul_cancel,move_one]

def Edge (g : (Mat L)ˣ) := g.val.det=1 ∧ ∀ c, move g (Base P c)=Base P c

theorem residues (kill : f.val P.π=0) (g : (Mat L)ˣ) (h : Edge P g) :
    let m := f.read g
    let n := f.read (P.swap⁻¹*g*P.swap)
    m 1 0=0 ∧ n 1 0=0 ∧ m 0 0 ≠ 0 ∧ n 0 0=(m 0 0)⁻¹ := by
  intro m n
  have a := h.2 false
  simp [Base,Place.origin] at a
  have b := integral P true g (h.2 true)
  simp [side,Place.origin] at b
  have i := ((fixes _ _).mp a).1 0 1
  have j := ((fixes _ _).mp b).1 0 1
  rw [P.exchange] at j
  change P.π⁻¹*g.val 1 0 ∈ P.R at j
  have z : m 1 0=0 := by
    have e := f.mul P.mem j
    rw [← mul_assoc,mul_inv_cancel₀ P.nz,one_mul,kill,zero_mul] at e
    exact e
  have top : n 1 0=0 := by
    change f.val ((P.swap⁻¹*g*P.swap).val 1 0)=0
    rw [P.exchange]
    exact (f.mul P.mem i).trans (by rw [kill,zero_mul])
  have one : m.det=1 := f.special _ a h.1
  rw [det_fin_two,z,mul_zero,sub_zero] at one
  have eq : n 0 0=m 1 1 := by
    change f.val ((P.swap⁻¹*g*P.swap).val 0 0)=_
    rw [P.exchange]; rfl
  exact ⟨z,top,left_ne_zero_of_mul_eq_one one,eq.trans (eq_inv_of_mul_eq_one_right one)⟩


variable {k : Type*} [Field k] [CharP F 2] [Fintype F] (φ : F →+* k)

def twist (h : ℕ) (c : Bool) := if c then 0 else h
def degree (q h : ℕ) (c : Bool) := if c then high q h else low q h
abbrev Index (F : Type*) [Fintype F] (h : ℕ) (c : Bool) :=
  Fin (degree (Fintype.card F) h c+1)

def sigma (h : ℕ) (c : Bool) (g : (Mat L)ˣ) :
    Matrix (Index F h c) (Index F h c) k :=
  chart φ (twist h c) (degree (Fintype.card F) h c) (f.read (side P c g))

def eval (h : ℕ) (c : Bool) : Matrix Unit (Index F h c) k :=
  point φ (twist h c) (degree (Fintype.card F) h c) ![1,0]

def weight (h : ℕ) (g : (Mat L)ˣ) :=
  φ ((f.read g 0 0)^(2^h*low (Fintype.card F) h))

theorem sigma_mul (h : ℕ) (c : Bool) (x y : (Mat L)ˣ)
    (hx : move x (Base P c)=Base P c) (hy : move y (Base P c)=Base P c) :
    sigma P f φ h c (x*y)=sigma P f φ h c y * sigma P f φ h c x := by
  have le : degree (Fintype.card F) h c < Fintype.card F := by
    obtain ⟨l,r,_⟩ := degrees _ h (Fintype.card_pos (α:=F))
    cases c
    · exact l
    · exact r
  have e : side P c (x*y)=side P c x*side P c y := by unfold side; group
  unfold sigma
  rw [e,f.product _ _ (integral P c x hx) (integral P c y hy),chart_comp _ _ _ le]

omit [Fintype F] in
theorem evaluate_upper (h u : ℕ) (m : Mat F) (zero : m 1 0=0) :
    point φ h u ![1,0] * chart φ h u m =
      φ ((m 0 0)^(2^h*u)) • point φ h u ![1,0] := by
  rw [equivariant]
  have e : (m *ᵥ ![1,0])=m 0 0 • ![1,0] := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,zero]
  rw [e]
  ext i j
  exact homogeneous φ h u _ _ _ _

theorem common (kill : f.val P.π=0) (g : (Mat L)ˣ) (hg : Edge P g) (h : ℕ) (c : Bool) :
    eval φ h c * sigma P f φ h c g=weight P f φ h g • eval φ h c := by
  obtain ⟨z,t,ne,inv⟩ := residues P f kill g hg
  cases c
  · simp only [eval,sigma,side,Place.origin,Bool.false_eq_true,if_false,inv_one,one_mul,mul_one]
    exact evaluate_upper φ _ _ _ z
  · simp only [eval,sigma,side,Place.origin,if_true]
    rw [evaluate_upper _ _ _ _ t,inv]
    have e := endpoint_character φ h (f.read g 0 0)⁻¹ (inv_ne_zero ne)
    rw [inv_inv] at e
    simp only [twist,degree,if_true,pow_zero,one_mul,weight,e]


/-- Inverse local coordinates are used because substitution on
polynomial coefficients reverses multiplication. -/
def changeFrame (x g y : (Mat L)ˣ) := x⁻¹*g⁻¹*y

def Carries (x g y : (Mat L)ˣ) (c : Bool) :=
  move g (move x (Base P c))=move y (Base P c)

theorem chart_fixed (x g y : (Mat L)ˣ) (c : Bool) (ok : Carries P x g y c) :
    move (changeFrame x g y) (Base P c)=Base P c := by
  rw [changeFrame,move_mul,move_mul,← show _=_ from ok,← move_mul g⁻¹,
    inv_mul_cancel,move_one,← move_mul,inv_mul_cancel,move_one]

def transport (h : ℕ) (c : Bool) (x g y : (Mat L)ˣ) :=
  sigma P f φ h c (changeFrame x g y)

def restrict (h : ℕ) (c : Bool) (v e : (Mat L)ˣ) :=
  eval φ h c * sigma P f φ h c (v⁻¹*e)

theorem cocycle (h : ℕ) (c : Bool) (x g y u z : (Mat L)ˣ)
    (a : Carries P x g y c) (b : Carries P y u z c) :
    transport P f φ h c x (u*g) z =
      transport P f φ h c y u z * transport P f φ h c x g y := by
  unfold transport
  rw [← sigma_mul _ _ _ _ _ _ _ (chart_fixed _ _ _ _ _ a) (chart_fixed _ _ _ _ _ b)]
  apply congrArg (sigma P f φ h c)
  unfold changeFrame
  group

theorem same_point (x y : (Mat L)ˣ) (c : Bool)
    (e : move x (Base P c)=move y (Base P c)) :
    move (x⁻¹*y) (Base P c)=Base P c := by
  rw [move_mul,← e,← move_mul,inv_mul_cancel,move_one]

/-- Naturality of the actual endpoint maps in (14.2), with a common
edge character determined by the two local reductions. -/
theorem naturality (kill : f.val P.π=0) (h : ℕ) (c : Bool)
    (v e g w t : (Mat L)ˣ)
    (inc : move v (Base P c)=move e (Base P c))
    (vertex : Carries P v g w c)
    (edge : ∀ d, Carries P e g t d)
    (unit : (changeFrame e g t).val.det=1) :
    restrict P f φ h c w t * transport P f φ h c v g w =
      weight P f φ h (changeFrame e g t) • restrict P f φ h c v e := by
  have old := same_point P v e c inc
  have fresh := same_point P w t c
    ((show _=_ from vertex).symm.trans ((congrArg (move g) inc).trans (edge c)))
  have a := chart_fixed P v g w c vertex
  have b : Edge P (changeFrame e g t) := ⟨unit,fun d => chart_fixed P e g t d (edge d)⟩
  have eq : changeFrame v g w*(w⁻¹*t)=v⁻¹*e*changeFrame e g t := by unfold changeFrame; group
  unfold restrict transport
  rw [Matrix.mul_assoc,← sigma_mul P f φ _ _ _ _ a fresh,eq,
    sigma_mul P f φ _ _ _ _ old (b.2 c),← Matrix.mul_assoc,common P f φ kill _ b,
    Matrix.smul_mul]

end
end MemoryProofs.GJStalk

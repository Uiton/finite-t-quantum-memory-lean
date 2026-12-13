import MemoryProofs.GJVerticalMatrix
namespace MemoryProofs.GJComplement
open Matrix GJTree GJThree CSSStalkAction CSSProjectiveStalk GJStalk GJStalkBlocks
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {L F : Type*} [Field L] [Field F] {K : Type*} [Field K] {a b : K} (P : Place a b L)
variable (f : Reduction P.R F) {k : Type*} [Field k] [CharP F 2] [Fintype F] (φ : F →+* k)
omit [CharP F 2] in
theorem inv_power (h u : ℕ) (hu : u < Fintype.card F) (x : F) (hx : x≠0) :
    φ (x^(2^h*(Fintype.card F-1-u))) = (φ (x^(2^h*u)))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul,← pow_add,← Nat.mul_add,Nat.add_sub_of_le (by omega : u ≤ Fintype.card F-1),
    Nat.mul_comm,pow_mul,FiniteField.pow_card_sub_one_eq_one x hx,one_pow,map_one]

def cdeg (q h : ℕ) (c : Bool) := q-1-degree q h c
abbrev CIndex (F : Type*) [Fintype F] (h : ℕ) (c : Bool) :=
  Fin (cdeg (Fintype.card F) h c+1)

def csigma (h : ℕ) (c : Bool) (g : (Mat L)ˣ) :
    Matrix (CIndex F h c) (CIndex F h c) k :=
  chart φ (twist h c) (cdeg (Fintype.card F) h c) (f.read (side P c g))

def ceval (h : ℕ) (c : Bool) : Matrix Unit (CIndex F h c) k :=
  point φ (twist h c) (cdeg (Fintype.card F) h c) ![1,0]

def cweight (h : ℕ) (g : (Mat L)ˣ) :=
  φ ((f.read g 0 0)^(2^h*(Fintype.card F-1-low (Fintype.card F) h)))

theorem csigma_mul (h : ℕ) (c : Bool) (x y : (Mat L)ˣ)
    (hx : move x (Base P c)=Base P c) (hy : move y (Base P c)=Base P c) :
    csigma P f φ h c (x*y)=csigma P f φ h c y * csigma P f φ h c x := by
  have le : cdeg (Fintype.card F) h c < Fintype.card F := by
    unfold cdeg
    have := Fintype.card_pos (α:=F)
    omega
  have e : side P c (x*y)=side P c x*side P c y := by unfold side; group
  unfold csigma
  rw [e,f.product _ _ (integral P c x hx) (integral P c y hy),chart_comp _ _ _ le]

theorem ccommon (kill : f.val P.π=0) (g : (Mat L)ˣ) (hg : Edge P g) (h : ℕ) (c : Bool) :
    ceval φ h c * csigma P f φ h c g=cweight P f φ h g • ceval φ h c := by
  obtain ⟨z,t,ne,inv⟩ := residues P f kill g hg
  cases c
  · simp only [ceval,csigma,side,Place.origin,Bool.false_eq_true,if_false,inv_one,one_mul,mul_one]
    exact evaluate_upper φ _ _ _ z
  · simp only [ceval,csigma,side,Place.origin,if_true]
    rw [evaluate_upper _ _ _ _ t,inv]
    have e := endpoint_character φ h (f.read g 0 0)⁻¹ (inv_ne_zero ne)
    rw [inv_inv] at e
    simp only [twist,cdeg,degree,if_true,cweight]
    have hg0 := (degrees (Fintype.card F) h Fintype.card_pos)
    rw [inv_power _ 0 _ hg0.2.1 _ (inv_ne_zero ne),inv_power _ h _ hg0.1 _ ne]
    simp only [pow_zero,one_mul,e]


def CBasisIndex (h : ℕ) : Option Bool → Type
  | none => Unit
  | some c => CIndex F h c

instance cIndexFinite (h : ℕ) (s : Option Bool) : Fintype (CBasisIndex (F:=F) h s) := by
  cases s with
  | none => exact (inferInstance : Fintype Unit)
  | some c => exact (inferInstance : Fintype (CIndex F h c))

/-- A subface restricts an upper edge to one endpoint or leaves its
parity unchanged. The frame displacement fixes the lower lattice(s). -/
def cblock (h : ℕ) (z : (Mat L)ˣ) : (s t : Option Bool) →
    Matrix (CBasisIndex (F:=F) h t) (CBasisIndex (F:=F) h s) k
  | none, none => Matrix.of (fun _ _ => cweight P f φ h z)
  | some c, none => ceval φ h c * csigma P f φ h c z
  | some false, some false => csigma P f φ h false z
  | some true, some true => csigma P f φ h true z
  | some _, some _ => 0
  | none, some _ => 0

omit [CharP F 2] in
theorem cweight_mul (h : ℕ) (kill : f.val P.π=0) (x y : (Mat L)ˣ)
    (hx : Edge P x) (hy : Edge P y) :
    cweight P f φ h (x*y)=cweight P f φ h y * cweight P f φ h x := by
  have e := f.product x y (by simpa [Base,Place.origin] using hx.2 false)
    (by simpa [Base,Place.origin] using hy.2 false)
  have zero := (residues P f kill y hy).1
  unfold cweight
  rw [e,Matrix.mul_apply,Fin.sum_univ_two,zero,mul_zero,add_zero,mul_pow,map_mul,mul_comm]

theorem cblock_comp (h : ℕ) (kill : f.val P.π=0) (x y : (Mat L)ˣ) (s t u : Option Bool)
    (hx : Fits P x s t) (hy : Fits P y t u) :
    cblock P f φ h y t u * cblock P f φ h x s t = cblock P f φ h (x*y) s u := by
  have xs : ∀ c, s.getD c=c → move x (Base P c)=Base P c := hx.2.2
  have yt : ∀ c, t.getD c=c → move y (Base P c)=Base P c := hy.2.2
  cases t with
  | none =>
    have ey : Edge P y := ⟨hy.2.1,fun c => yt c rfl⟩
    have eu : u=none := by cases u <;> simp_all [Fits]
    subst u
    cases s with
    | none =>
      have ex : Edge P x := ⟨hx.2.1,fun c => xs c rfl⟩
      ext i j
      cases i
      cases j
      change (∑ _ : Unit, cweight P f φ h y * cweight P f φ h x)=cweight P f φ h (x*y)
      rw [Fintype.sum_unique,cweight_mul P f φ h kill x y ex ey]
    | some c =>
      have zz := csigma_mul P f φ h c x y (xs c rfl) (ey.2 c)
      simp only [cblock,zz,← Matrix.mul_assoc,ccommon P f φ kill y ey h c,Matrix.smul_mul]
      have e : (Matrix.of (fun (_ _ : Unit) => cweight P f φ h y)) * ceval φ h c =
          cweight P f φ h y • ceval φ h c := by
        ext i j
        simp [Matrix.mul_apply,smul_eq_mul]
      change ((Matrix.of (fun (_ _ : Unit) => cweight P f φ h y)) * ceval φ h c) *
        csigma P f φ h c x = _
      rw [e,Matrix.smul_mul]
  | some b =>
    have es : s=some b := hx.1.symm
    subst s
    cases u with
    | none =>
      cases b <;> simp only [cblock,csigma_mul P f φ h _ x y (xs _ rfl) (yt _ rfl),Matrix.mul_assoc]
    | some c =>
      have e : b=c := (Option.some.inj hy.1).symm
      subst c
      cases b <;> exact (csigma_mul P f φ h _ x y (xs _ rfl) (yt _ rfl)).symm


section Rows
open GJStar GJDescent GJResidue

def crestrict (h : ℕ) (c : Bool) (v e : (Mat L)ˣ) :=
  ceval φ h c * csigma P f φ h c (v⁻¹*e)

theorem crestriction_row (h : ℕ) (v e : Frame L) (c : Bool)
    (inc : endpoint P e c=endpoint P v c) :
    let g := f.read (relative P v e c)
    let scalar := (φ ((scale (g *ᵥ rep none))^(2^(twist h c)*degree (Fintype.card F) h c)))⁻¹
    scalar ≠ 0 ∧ ∀ j, crestrict P f φ h c v.val e.val () j =
      scalar * encoder φ (twist h c) (cdeg (Fintype.card F) h c) (label P f v e c) j := by
  intro g scalar
  let u := relative P v e c
  have hu : move u (standard P.R)=standard P.R := relative_integral P v e c inc
  have hi : move u⁻¹ (standard P.R)=standard P.R := by
    conv_lhs => arg 2; rw [← hu]
    rw [← move_mul,inv_mul_cancel,move_one]
  have inv : f.read u⁻¹*g=1 := by
    change f.read u⁻¹*f.read u=1
    rw [← f.product _ _ hi hu,inv_mul_cancel,f.read_one]
  have nz := scale_ne _ _ inv (none : Option F)
  have le : degree (Fintype.card F) h c < Fintype.card F := by
    obtain ⟨ll,rr,_⟩ := degrees _ h (Fintype.card_pos (α:=F))
    cases c
    · exact ll
    · exact rr
  unfold scalar
  rw [← inv_power _ _ _ le _ nz]
  refine ⟨(map_ne_zero φ).2 (pow_ne_zero _ nz),?_⟩
  intro j
  have eq : (encoder φ (twist h c) (cdeg (Fintype.card F) h c) none) =
      ceval φ h c () := rfl
  have H := CSSStalkAction.incident_action φ (twist h c) (cdeg (Fintype.card F) h c) g none j
  change (∑ a, encoder φ _ _ none a * CSSStalkAction.chart φ _ _ g a j) = _ at H
  simpa only [eq,crestrict,Matrix.mul_apply,csigma,relative,g,cdeg,label] using H

end Rows

def mixedDegree (q h : ℕ) (c mode : Bool) : ℕ :=
  if mode then cdeg q h c else degree q h c

def basis (h : ℕ) (s : Option Bool) (mode : Bool) : Type :=
  match s with
  | none => Unit
  | some c => Fin (mixedDegree (Fintype.card F) h c mode+1)

instance basisFinite (h : ℕ) (s : Option Bool) (m : Bool) : Fintype (basis (F:=F) h s m) :=
  match m with
  | false => indexFinite h s
  | true => cIndexFinite h s

def mixed (h : ℕ) (x : (Mat L)ˣ) (s t : Option Bool) :
    (m : Bool) → Matrix (basis (F:=F) h t m) (basis (F:=F) h s m) k
  | false => block P f φ h x s t
  | true => cblock P f φ h x s t

theorem mixed_comp (h : ℕ) (kill : f.val P.π=0) (x y : (Mat L)ˣ) (s t u : Option Bool)
    (hx : Fits P x s t) (hy : Fits P y t u) (m : Bool) :
    mixed P f φ h y t u m * mixed P f φ h x s t m = mixed P f φ h (x*y) s u m := by
  cases m
  · exact block_comp P f φ h kill x y s t u hx hy
  · exact cblock_comp P f φ h kill x y s t u hx hy

omit [CharP F 2] in
theorem ccard (h : ℕ) (c : Bool) :
 Fintype.card (CIndex F h c) = Fintype.card F + 1 - (degree (Fintype.card F) h c+1) := by
  have lt : degree (Fintype.card F) h c < Fintype.card F := by
    obtain ⟨p,q,_⟩ := degrees _ h (Fintype.card_pos (α:=F))
    cases c
    · exact p
    · exact q
  unfold CIndex cdeg
  rw [Fintype.card_fin]
  omega

theorem cinjective (h : ℕ) (c : Bool) :
 Function.Injective (encoder φ (twist h c) (cdeg (Fintype.card F) h c)).mulVec := by
  apply CSSProjectiveStalk.injective
  unfold cdeg
  have := Fintype.card_pos (α:=F)
  omega

end
end MemoryProofs.GJComplement

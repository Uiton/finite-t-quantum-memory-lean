import MemoryProofs.GJFlagRetraction

namespace MemoryProofs.GJStalkBlocks
open Matrix IsLocalRing GJQuaternion GJThree GJTree GJStalk
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K L F k : Type*} [Field K] [Field L] [Field F] [Field k]
  [Fintype F] [CharP F 2] {a b : K}
  (P : Place a b L) (f : Reduction P.R F) (φ : F →+* k) (h : ℕ)

def BasisIndex (h : ℕ) : Option Bool → Type
  | none => Unit
  | some c => Index F h c

instance indexFinite (h : ℕ) (s : Option Bool) : Fintype (BasisIndex (F:=F) h s) := by
  cases s with
  | none => exact (inferInstance : Fintype Unit)
  | some c => exact (inferInstance : Fintype (Index F h c))

/-- A subface restricts an upper edge to one endpoint or leaves its
parity unchanged. The frame displacement fixes the lower lattice(s). -/
def Fits (z : (Mat L)ˣ) (s t : Option Bool) : Prop :=
  t.or s=s ∧ z.val.det=1 ∧ ∀ c, s.getD c=c → move z (Base P c)=Base P c

def block (z : (Mat L)ˣ) : (s t : Option Bool) →
    Matrix (BasisIndex (F:=F) h t) (BasisIndex (F:=F) h s) k
  | none, none => Matrix.of (fun _ _ => weight P f φ h z)
  | some c, none => eval φ h c * sigma P f φ h c z
  | some false, some false => sigma P f φ h false z
  | some true, some true => sigma P f φ h true z
  | some _, some _ => 0
  | none, some _ => 0

omit [CharP F 2] in
theorem weight_mul (kill : f.val P.π=0) (x y : (Mat L)ˣ)
    (hx : Edge P x) (hy : Edge P y) :
    weight P f φ h (x*y)=weight P f φ h y * weight P f φ h x := by
  have e := f.product x y (by simpa [Base,Place.origin] using hx.2 false)
    (by simpa [Base,Place.origin] using hy.2 false)
  have zero := (residues P f kill y hy).1
  unfold weight
  rw [e,Matrix.mul_apply,Fin.sum_univ_two,zero,mul_zero,add_zero,mul_pow,map_mul,mul_comm]

theorem block_comp (kill : f.val P.π=0) (x y : (Mat L)ˣ) (s t u : Option Bool)
    (hx : Fits P x s t) (hy : Fits P y t u) :
    block P f φ h y t u * block P f φ h x s t = block P f φ h (x*y) s u := by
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
      change (∑ _ : Unit, weight P f φ h y * weight P f φ h x)=weight P f φ h (x*y)
      rw [Fintype.sum_unique,weight_mul P f φ h kill x y ex ey]
    | some c =>
      have zz := sigma_mul P f φ h c x y (xs c rfl) (ey.2 c)
      simp only [block,zz,← Matrix.mul_assoc,common P f φ kill y ey h c,Matrix.smul_mul]
      have e : (Matrix.of (fun (_ _ : Unit) => weight P f φ h y)) * eval φ h c =
          weight P f φ h y • eval φ h c := by
        ext i j
        simp [Matrix.mul_apply,smul_eq_mul]
      change ((Matrix.of (fun (_ _ : Unit) => weight P f φ h y)) * eval φ h c) *
        sigma P f φ h c x = _
      rw [e,Matrix.smul_mul]
  | some b =>
    have es : s=some b := hx.1.symm
    subst s
    cases u with
    | none =>
      cases b <;> simp only [block,sigma_mul P f φ h _ x y (xs _ rfl) (yt _ rfl),Matrix.mul_assoc]
    | some c =>
      have e : b=c := (Option.some.inj hy.1).symm
      subst c
      cases b <;> exact (sigma_mul P f φ h _ x y (xs _ rfl) (yt _ rfl)).symm

omit [CharP F 2] in
/-- In the endpoint-to-edge case the block is exactly the earlier
projective row with the inverse quotient shift. -/
theorem block_is_row {L₃ O : Type*} [Field L₃] [CommRing O] [IsLocalRing O]
    (H : Arithmetic a b L₃ O) {n : ℕ} (p q : GJDescent.Frame L)
    (g : H.Gamma n) (c : Bool) :
    block P f φ h (changeFrame p.val (GJDescent.loc H P n g) q.val) (some c) none =
      GJDescent.row H P f φ h c p q g⁻¹ := by
  cases c <;> simp only [block,GJDescent.row,restrict,map_inv,changeFrame,mul_assoc]

end
end MemoryProofs.GJStalkBlocks

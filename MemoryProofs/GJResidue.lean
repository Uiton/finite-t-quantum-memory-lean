import MemoryProofs.GJDual

namespace MemoryProofs.GJResidue
open Matrix IsLocalRing MemoryProofs.GJTree MemoryProofs.GJThree MemoryProofs.GJQuaternion
open MemoryProofs.GJStalk MemoryProofs.GJDescent MemoryProofs.CSSProjectiveStalk
open MemoryProofs.CSSStalkAction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K L O E k : Type*} [Field K] [Field L] [CommRing O] [IsLocalRing O]
  {a b : K} (A : Arithmetic a b L O) {n : ℕ}
  [Field E] [Field k] (P : Place a b E) [IsLocalRing P.R]

def reduction : Reduction P.R (ResidueField P.R) := ⟨residue P.R⟩

theorem uniformizer : (reduction P).val P.π=0 := by
  rw [Reduction.on_ring _ P.mem]
  change residue P.R ⟨P.π,P.mem⟩=0
  by_contra nz
  obtain ⟨u,hu⟩ := (residue_ne_zero_iff_isUnit _).mp nz
  apply P.nonunit
  have e : P.π*(u.inv.val)=1 := by
    have r := congrArg (fun x : P.R => x.val) u.val_inv
    rw [hu] at r
    exact r
  rw [← eq_inv_of_mul_eq_one_right e]
  exact u.inv.property

variable [Fintype (ResidueField P.R)] [CharP (ResidueField P.R) 2]
  (φ : ResidueField P.R →+* k)

/-- Recover the projective coordinate and nonzero multiplier directly
from an incident quaternion lift using the canonical residue map. -/
theorem coordinate (h : ℕ) (c : Bool) (v e : Frame E) (δ : A.Gamma n)
    (inc : δ • endpoint P e c=endpoint P v c) :
    let m := (reduction P).read (side P c (v.val⁻¹*(loc A P n δ*e.val)))
    let d := degree (Fintype.card (ResidueField P.R)) h c
    let z := φ ((scale (m *ᵥ rep none))^(2^(twist h c)*d))
    z ≠ 0 ∧ ∀ j, row A P (reduction P) φ h c v e δ () j =
      z*encoder φ (twist h c) d (CSSStalkAction.move m none) j := by
  intro m d z
  let y := v.val⁻¹*(loc A P n δ*e.val)
  have hy : GJTree.move y (Base P c)=Base P c := by
    apply same_point
    rw [GJTree.move_mul]
    exact (carries A P e v δ c inc).symm
  have k := integral P c y hy
  have back : GJTree.move (side P c y)⁻¹ (standard P.R)=standard P.R := by
    conv_lhs => arg 2; rw [← k]
    rw [← GJTree.move_mul,inv_mul_cancel,GJTree.move_one]
  have inv : (reduction P).read (side P c y)⁻¹ * m=1 := by
    unfold m
    rw [← Reduction.product _ _ _ back k,inv_mul_cancel,Reduction.read_one]
  exact ⟨(map_ne_zero φ).mpr (pow_ne_zero _ (scale_ne m _ inv none)),
    fun j => incident_action φ (twist h c) d m none j⟩


def affineLift (x : E) : (Mat E)ˣ where
  val := !![x,-1;1,0]
  inv := !![0,1;-1,x]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_fin_two,one_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_fin_two,one_apply]

omit [Fintype (ResidueField P.R)] [CharP (ResidueField P.R) 2] in
theorem all_lines (x : Option (ResidueField P.R)) :
    ∃ g : (Mat E)ˣ, g.val.det=1 ∧ GJTree.move g (standard P.R)=standard P.R ∧
      (reduction P).read g *ᵥ rep none=rep x := by
  cases x with
  | none => exact ⟨1,by simp,by simp,by rw [Reduction.read_one,one_mulVec]⟩
  | some x =>
    obtain ⟨y,hy⟩ := residue_surjective (R:=P.R) x
    refine ⟨affineLift y.val,by simp [affineLift,det_fin_two],?_,?_⟩
    · apply (fixes _ _).mpr
      constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
        simp [affineLift,P.R.one_mem,P.R.zero_mem,y.property]
    · have e : (reduction P).val y.val=x :=
        ((reduction P).on_ring y.property).trans hy
      have one : (reduction P).val 1=1 :=
        ((reduction P).on_ring P.R.one_mem).trans (map_one _)
      funext i
      fin_cases i <;> simp [Reduction.read,affineLift,Matrix.mulVec,dotProduct,
        Fin.sum_univ_two,rep,e,one]

/-- Produce an incident frame for every projective line at either
endpoint. In these particular frames no rescaling is necessary. -/
theorem full_star (n h : ℕ) (c : Bool) (v : Frame E) (x : Option (ResidueField P.R)) :
    ∃ e : Frame E, endpoint P e c=endpoint P v c ∧
      ∀ j, row A P (reduction P) φ h c v e (1 : A.Gamma n) () j =
        encoder φ (twist h c) (degree (Fintype.card (ResidueField P.R)) h c) x j := by
  obtain ⟨g,det,ok,rep'⟩ := all_lines P x
  let u := P.origin c
  have id : u.val.det*(u⁻¹).val.det=1 := by
    rw [← det_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,det_one]
  let e : Frame E := ⟨v.val*(u*g*u⁻¹),by
    simp only [Units.val_mul,det_mul,v.property,det,one_mul,mul_one,id]⟩
  refine ⟨e,?_,?_⟩
  · apply Subtype.ext
    refine Prod.ext rfl ?_
    change GJTree.move (v.val*(u*g*u⁻¹)) (GJTree.move u (standard P.R)) =
      GJTree.move v.val (GJTree.move u (standard P.R))
    rw [GJTree.move_mul,← GJTree.move_mul _ u,mul_assoc,mul_assoc,inv_mul_cancel,
      mul_one,GJTree.move_mul,ok]
  · have eq : side P c (v.val⁻¹*(loc A P n 1*e.val))=g := by
      change u⁻¹*(v.val⁻¹*(loc A P n 1*(v.val*(u*g*u⁻¹))))*u=g
      rw [map_one]
      group
    intro j
    unfold GJDescent.row GJStalk.restrict GJStalk.eval sigma
    rw [eq,equivariant]
    change point φ _ _ ((reduction P).read g *ᵥ rep none) () j = _
    rw [rep']
    cases x <;> rfl


/-- The selected incident restrictions recover the whole evaluation
matrix. Its injectivity follows from the twisted Vandermonde proof. -/
theorem selected_encoder (n h : ℕ) (c : Bool) (v : Frame E) :
    ∃ e : Option (ResidueField P.R) → Frame E,
      (∀ x, endpoint P (e x) c=endpoint P v c) ∧
      let M := GJDual.aggregate A P (reduction P) φ h c v e (fun _ => (1 : A.Gamma n))
      M=encoder φ (twist h c) (degree (Fintype.card (ResidueField P.R)) h c) ∧
        Function.Injective M.mulVec := by
  choose e he eq using full_star A P φ n h c v
  refine ⟨e,he,?_⟩
  intro M
  have m : M=encoder φ (twist h c) (degree (Fintype.card (ResidueField P.R)) h c) :=
    Matrix.ext eq
  refine ⟨m,?_⟩
  rw [m]
  apply CSSProjectiveStalk.injective
  obtain ⟨l,r,_⟩ := degrees _ h (Fintype.card_pos (α:=ResidueField P.R))
  cases c
  · exact l
  · exact r

end
end MemoryProofs.GJResidue

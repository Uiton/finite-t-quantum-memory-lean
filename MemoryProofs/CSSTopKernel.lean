import MemoryProofs.CSSFlagGeometry

namespace MemoryProofs.CSSTopKernel
open CSSFlagContraction CSSFlagGeometry Matrix
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {F X Y : Type*} [Field F] [CharP F 2]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The dual stalk consists of top-supported cycles in the transposed star. -/
def stalk (D : Matrix X X F) (grade : X → ℕ) : Submodule F (X → F) where
  carrier := {v | D *ᵥ v = 0 ∧ ∀ x, grade x ≠ 0 → v x = 0}
  zero_mem' := ⟨mulVec_zero _,fun _ _ => rfl⟩
  add_mem' := by
    intro u v hu hv
    exact ⟨by rw [mulVec_add,hu.1,hv.1,add_zero],
      fun x hx => by simp only [Pi.add_apply,hu.2 x hx,hv.2 x hx,add_zero]⟩
  smul_mem' := by
    intro c v hv
    exact ⟨by rw [mulVec_smul,hv.1,smul_zero],
      fun x hx => by simp only [Pi.smul_apply,hv.2 x hx,smul_zero]⟩

omit [CharP F 2] [Fintype X] [DecidableEq X] in
theorem mulVec_support {Z : Type*} [Fintype Z] (M : Matrix X Z F) (v : Z → F)
    (x : X) (zero : ∀ z, M x z = 0 ∨ v z = 0) : (M *ᵥ v) x = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  obtain hz | hz := zero z <;> simp [hz]

variable (C : Data F X Y) (grade : X → ℕ)

/-- The inclusion and projection of the graded contraction give inverse
linear coordinates for the actual top kernel. -/
def coordinates (graded : Graded C grade) :
    (Y → F) ≃ₗ[F] stalk C.d grade := by
  let incl : (Y → F) →ₗ[F] stalk C.d grade :=
    LinearMap.codRestrict _ (Matrix.toLin' C.i) (fun v => ⟨by
      change C.d *ᵥ (C.i *ᵥ v) = 0
      rw [mulVec_mulVec,C.closed,zero_mulVec],
      fun x hx => mulVec_support _ _ _ (fun y => Or.inl (by
        by_contra h
        exact hx (graded.base x y h)))⟩)
  let proj : stalk C.d grade →ₗ[F] (Y → F) :=
    (Matrix.toLin' C.p).comp (stalk C.d grade).subtype
  refine { incl with invFun := proj, left_inv := ?_, right_inv := ?_ }
  · intro v
    change C.p *ᵥ (C.i *ᵥ v) = v
    rw [mulVec_mulVec,C.retract,one_mulVec]
  · intro v
    apply Subtype.ext
    change C.i *ᵥ (C.p *ᵥ v.val) = v.val
    have closed := v.property.1
    have hz : C.h *ᵥ v.val = 0 := by
      funext x
      apply mulVec_support
      intro y
      by_cases hp : grade y = 0
      · exact Or.inl (by
          by_contra hn
          have e := graded.hom x y hn
          omega)
      · exact Or.inr (v.property.2 y hp)
    have eq := congrArg (fun M : Matrix X X F => M *ᵥ v.val) C.contract
    change (C.d*C.h+C.h*C.d) *ᵥ v.val = (1+C.i*C.p) *ᵥ v.val at eq
    rw [add_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,hz,closed,mulVec_zero,
      mulVec_zero,zero_add,one_mulVec,← mulVec_mulVec] at eq
    have h (x : X) : v.val x + v.val x = 0 := by
      rw [← two_mul,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_mul]
    funext x
    have hx := congrFun eq x
    change 0 = v.val x + (C.i *ᵥ (C.p *ᵥ v.val)) x at hx
    rw [← zero_add ((C.i *ᵥ (C.p *ᵥ v.val)) x),← h x,add_assoc,← hx,add_zero]

theorem coordinates_apply (graded : Graded C grade) (v : Y → F) :
    (coordinates C grade graded v).val = C.i *ᵥ v := rfl

theorem coordinates_symm (graded : Graded C grade) (v : stalk C.d grade) :
    (coordinates C grade graded).symm v = C.p *ᵥ v.val := rfl

/-- Rewrite the differential without changing the inclusion coordinates. -/
theorem transported_apply (graded : Graded C grade) (D : Matrix X X F) (e : C.d=D)
    (v : Y → F) :
    ((e ▸ coordinates C grade graded :
      (Y → F) ≃ₗ[F] stalk D grade) v).val = C.i *ᵥ v := by
  subst D
  rfl

theorem transported_symm (graded : Graded C grade) (D : Matrix X X F) (e : C.d=D)
    (v : stalk D grade) :
    (e ▸ coordinates C grade graded :
      (Y → F) ≃ₗ[F] stalk D grade).symm v = C.p *ᵥ v.val := by
  subst D
  rfl

variable {X' Y' : Type*} [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']

/-- A map of transposed stars that preserves the top coordinate layer
restricts to a map between the two dual stalks. -/
def restrict (D : Matrix X X F) (D' : Matrix X' X' F) (grade' : X' → ℕ)
    (L : Matrix X' X F) (comm : D'*L=L*D)
    (support : ∀ x y, L x y ≠ 0 → grade y=0 → grade' x=0) :
    stalk D grade →ₗ[F] stalk D' grade' :=
  LinearMap.codRestrict _ ((Matrix.toLin' L).comp (stalk D grade).subtype) (fun v => ⟨by
    change D' *ᵥ (L *ᵥ v.val) = 0
    rw [mulVec_mulVec,comm,← mulVec_mulVec,v.property.1,mulVec_zero],
    fun x hx => mulVec_support _ _ _ (fun y => by
      by_cases hy : grade y=0
      · exact Or.inl (by
          by_contra hn
          exact hx (support x y hn hy))
      · exact Or.inr (v.property.2 y hy))⟩)

omit [CharP F 2] [DecidableEq X'] in
theorem restrict_apply (D : Matrix X X F) (D' : Matrix X' X' F) (grade' : X' → ℕ)
    (L : Matrix X' X F) (comm : D'*L=L*D)
    (support : ∀ x y, L x y ≠ 0 → grade y=0 → grade' x=0) (v : stalk D grade) :
    (restrict grade D D' grade' L comm support v).val = L *ᵥ v.val := rfl

theorem coordinates_restrict (g : Graded C grade) (C' : Data F X' Y')
    (grade' : X' → ℕ) (g' : Graded C' grade') (L : Matrix X' X F)
    (comm : C'.d*L=L*C.d) (support : ∀ x y, L x y ≠ 0 → grade y=0 → grade' x=0)
    (v : Y → F) :
    (coordinates C' grade' g').symm (restrict grade C.d C'.d grade' L comm support
      (coordinates C grade g v)) = (C'.p*L*C.i) *ᵥ v := by
  rw [coordinates_symm,restrict_apply,coordinates_apply,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

end
end MemoryProofs.CSSTopKernel

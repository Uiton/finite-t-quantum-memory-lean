import Mathlib.Data.ZMod.Basic
import MemoryProofs.SyndromeEnergy
import Mathlib.Tactic

namespace MemoryProofs.CSSCylinderResidual
open LinearMap
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module (ZMod 2) A] [Module (ZMod 2) B] [Module (ZMod 2) C] [Module (ZMod 2) D]

private theorem add_twice {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] (x : X) : x+x=0 := by
  rw [← two_smul (ZMod 2),show (2:ZMod 2)=0 by decide,zero_smul]

variable (d : B →ₗ[ZMod 2] C) (e : C →ₗ[ZMod 2] D)
  (s : C →ₗ[ZMod 2] B) (t : D →ₗ[ZMod 2] C)

/-- The local projection onto closed degree-four cone cochains. -/
def closedPart : C →ₗ[ZMod 2] C := LinearMap.id+t.comp e

private theorem closedPart_apply (x : C) : closedPart e t x=x+t (e x) := rfl

variable (dd : ∀ b, e (d b)=0) (es : ∀ a, e (t a)=a)
  (contract : ∀ c, d (s c)+t (e c)=c)

include es in
private theorem closedPart_closed (x : C) : e (closedPart e t x)=0 := by
  rw [closedPart_apply,map_add,es,add_twice]

include contract in
private theorem on_closed (x : C) (hx : e x=0) : d (s x)=x := by
  simpa only [hx,map_zero,add_zero] using contract x

include dd contract in
private theorem residual_inv_closed (z : B) : d (z+s (d z))=0 := by
  rw [map_add,on_closed d e s t contract (d z) (dd z),add_twice]

include dd es contract in
/-- The measured residual splits into independent degree-three and
degree-five blocks. The displayed inverse lands in the closed degree-three
subspace and on the physical disk coordinate. -/
def residualSplit : (↥(LinearMap.ker d) × C) ≃ₗ[ZMod 2] (B × D) where
  toFun x := ((x.1:B)+s (closedPart e t x.2),e x.2)
  invFun z := (⟨z.1+s (d z.1),residual_inv_closed d e s t dd contract z.1⟩,d z.1+t z.2)
  left_inv x := by
    obtain ⟨⟨b,hb⟩,c⟩ := x
    have hdb : d b=0 := hb
    have dc : d (s (closedPart e t c))=closedPart e t c :=
      on_closed d e s t contract _ (closedPart_closed e t es c)
    apply Prod.ext
    · apply Subtype.ext
      change b+s (closedPart e t c)+s (d (b+s (closedPart e t c)))=b
      rw [map_add,hdb,zero_add,dc,add_assoc,add_twice,add_zero]
    · change d (b+s (closedPart e t c))+t (e c)=c
      rw [map_add,hdb,zero_add,dc,closedPart_apply,add_assoc,add_twice,add_zero]
  right_inv z := by
    obtain ⟨u,v⟩ := z
    have h : closedPart e t (d u+t v)=d u := by
      rw [closedPart_apply,map_add,dd,es,zero_add,add_assoc,add_twice,add_zero]
    apply Prod.ext
    · change u+s (d u)+s (closedPart e t (d u+t v))=u
      rw [h,add_assoc,add_twice,add_zero]
    · change e (d u+t v)=v
      rw [map_add,dd,es,zero_add]
  map_add' x y := by
    apply Prod.ext
    · change (x.1:B)+(y.1:B)+s (closedPart e t (x.2+y.2)) =
        ((x.1:B)+s (closedPart e t x.2))+((y.1:B)+s (closedPart e t y.2))
      simp only [map_add]
      abel
    · exact map_add e x.2 y.2
  map_smul' a x := by
    apply Prod.ext
    · change a • (x.1:B)+s (closedPart e t (a • x.2))=a • ((x.1:B)+s (closedPart e t x.2))
      simp only [map_smul,smul_add]
    · exact map_smul e a x.2

/-- A correction of one arbitrary measured residual is implemented
by the previous cone homotopy together with the disk correction. No
core coordinate enters the lift. -/
theorem residual_lift (next : A →ₗ[ZMod 2] B) (prev : B →ₗ[ZMod 2] A)
    (square : ∀ a, d (next a)=0) (contract₃ : ∀ b, next (prev b)+s (d b)=b)
    (z : B × D) :
    ∃ a : A, ∃ disk : C,
      residualSplit d e s t dd es contract (⟨next a,square a⟩,disk)=z := by
  let F := residualSplit d e s t dd es contract
  let y := F.symm z
  have hy : d y.1=0 := y.1.property
  have h : next (prev y.1)=y.1 := by
    simpa only [hy,map_zero,add_zero] using contract₃ y.1
  refine ⟨prev y.1,y.2,?_⟩
  change F (⟨next (prev y.1),square _⟩,y.2)=z
  have eq : (⟨next (prev y.1),square _⟩,y.2)=y := Prod.ext (Subtype.ext h) rfl
  rw [eq]
  exact F.apply_symm_apply z

section Contraction
open LinearMap
variable {X : Type*} [AddCommGroup X] [Module (ZMod 2) X]

/-- The off-diagonal coherence defect of the degree-shifting cone
contraction is nilpotent as an endomorphism of the total cone. -/
theorem triangular_nilpotent {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y]
    (f : Y →ₗ[ZMod 2] X) :
    let n : Module.End (ZMod 2) (X × Y) := (f.comp (snd (ZMod 2) X Y)).prod (0 : (X × Y) →ₗ[ZMod 2] Y)
    n*n=0 := by
  intro n
  apply LinearMap.ext
  rintro ⟨x,y⟩
  simp [n,Module.End.mul_apply]

/-- A triangular coherence defect can be removed without any extra
coherence requirement on the original two endpoint homotopies. -/
theorem corrected_contraction (d h n : Module.End (ZMod 2) X)
    (square : d*d=0) (almost : d*h+h*d=1+n) (nil : n*n=0) :
    let corrected := h*(1+n)
    d*corrected+corrected*d=1 := by
  intro corrected
  have involution : (1+n)*(1+n)=1 := by
    rw [add_mul,one_mul,mul_add,mul_one,nil,add_zero,add_assoc,add_twice,add_zero]
  have commute : d*(1+n)=(1+n)*d := by
    rw [← almost]
    simp only [mul_add,add_mul,← mul_assoc,square,zero_mul]
    have d0 : d*h*d=d*(h*d) := mul_assoc _ _ _
    calc
      _ = d*(h*d) := by simp [d0]
      _ = _ := by rw [← mul_assoc, mul_assoc h d d,square,mul_zero,add_zero]
  change d*(h*(1+n))+(h*(1+n))*d=1
  rw [← mul_assoc, mul_assoc h (1+n) d, ← commute, ← mul_assoc h d, ← add_mul,almost,involution]
end Contraction

end MemoryProofs.CSSCylinderResidual

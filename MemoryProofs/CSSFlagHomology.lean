import MemoryProofs.CSSFlagContraction
import Mathlib.LinearAlgebra.Quotient.Basic

namespace MemoryProofs.CSSFlagHomology
open LinearMap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {F X Y : Type*} [Field F] [CharP F 2]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

def intoCycles (d : Module.End F X) (sq : d.comp d = 0) : X →ₗ[F] ker d :=
  LinearMap.codRestrict _ d (fun x => by
    rw [mem_ker]
    exact congrFun (congrArg DFunLike.coe sq) x)

abbrev Homology (d : Module.End F X) (sq : d.comp d = 0) :=
  ker d ⧸ LinearMap.range (intoCycles d sq)

def mapCycles (d : Module.End F X) (e : Module.End F Y) (f : X →ₗ[F] Y)
    (comm : e.comp f = f.comp d) : ker d →ₗ[F] ker e :=
  LinearMap.codRestrict _ (f.comp (ker d).subtype) (fun z => by
    rw [mem_ker]
    have hz : d z.val = 0 := z.property
    change e (f z.val)=0
    rw [← comp_apply,comm,comp_apply,hz,map_zero])

def mapHomology (d : Module.End F X) (hd : d.comp d=0) (e : Module.End F Y)
    (he : e.comp e=0) (f : X →ₗ[F] Y) (comm : e.comp f=f.comp d) :
    Homology d hd →ₗ[F] Homology e he :=
  (LinearMap.range (intoCycles d hd)).mapQ (LinearMap.range (intoCycles e he))
    (mapCycles d e f comm) (by
      rintro z ⟨w,rfl⟩
      refine ⟨f w,Subtype.ext ?_⟩
      change e (f w) = f (d w)
      exact congrFun (congrArg DFunLike.coe comm) w)

theorem cycle_composite (d : Module.End F X) (hd : d.comp d=0)
    (e : Module.End F Y) (he : e.comp e=0) (f : X →ₗ[F] Y) (g : Y →ₗ[F] X)
    (fc : e.comp f=f.comp d) (gc : d.comp g=g.comp e) (h : Module.End F X)
    (s : d.comp h+h.comp d=LinearMap.id+g.comp f) :
    (mapHomology e he d hd g gc).comp (mapHomology d hd e he f fc) = LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨z,rfl⟩ := (LinearMap.range (intoCycles d hd)).mkQ_surjective q
  let v := mapCycles e d g gc (mapCycles d e f fc z)
  let w := intoCycles d hd (h z.val)
  have hz : d z.val=0 := z.property
  have eq : w=z+v := by
    apply Subtype.ext
    have u := congrFun (congrArg DFunLike.coe s) z.val
    change d (h z.val)+h (d z.val)=z.val+g (f z.val) at u
    rw [hz,map_zero,add_zero] at u
    exact u
  let p := (LinearMap.range (intoCycles d hd)).mkQ
  have hw : p w=0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨_,rfl⟩
  have vv : p v=p z := by
    have add := congrArg p eq
    rw [hw,map_add] at add
    have twice : p z + p z = 0 := by
      rw [← two_smul F,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_smul]
    calc
      p v = (p z + p z) + p v := by rw [twice,zero_add]
      _ = p z := by rw [add_assoc,← add,add_zero]
  exact vv

/-- Inverse homology maps are induced by the two chain maps. -/
def equivalence (d : Module.End F X) (hd : d.comp d=0)
    (e : Module.End F Y) (he : e.comp e=0) (f : X →ₗ[F] Y) (g : Y →ₗ[F] X)
    (fc : e.comp f=f.comp d) (gc : d.comp g=g.comp e) (h : Module.End F X) (k : Module.End F Y)
    (s : d.comp h+h.comp d=LinearMap.id+g.comp f)
    (t : e.comp k+k.comp e=LinearMap.id+f.comp g) :
    Homology d hd ≃ₗ[F] Homology e he :=
  LinearEquiv.ofLinear (mapHomology d hd e he f fc) (mapHomology e he d hd g gc)
    (cycle_composite e he d hd g f gc fc k t) (cycle_composite d hd e he f g fc gc h s)


/-- A change of basis also induces an isomorphism on total homology. -/
def transport (d : Module.End F X) (hd : d.comp d=0)
    (e : Module.End F Y) (he : e.comp e=0) (T : X ≃ₗ[F] Y)
    (comm : e.comp T.toLinearMap=T.toLinearMap.comp d) :
    Homology d hd ≃ₗ[F] Homology e he := by
  refine equivalence d hd e he T T.symm comm ?_ 0 0 ?_ ?_
  · apply LinearMap.ext
    intro v
    have h := congrFun (congrArg DFunLike.coe comm) (T.symm v)
    change e (T (T.symm v))=T (d (T.symm v)) at h
    rw [T.apply_symm_apply] at h
    apply T.injective
    change T (d (T.symm v)) = T (T.symm (e v))
    rw [T.apply_symm_apply]
    exact h.symm
  · apply LinearMap.ext
    intro x
    change d (0 : X)+(0:X) = x+T.symm (T x)
    rw [map_zero,zero_add,T.symm_apply_apply,← two_smul F,
      show (2:F)=0 from CharP.cast_eq_zero F 2,zero_smul]
  · apply LinearMap.ext
    intro y
    change e (0 : Y)+(0:Y) = y+T (T.symm y)
    rw [map_zero,zero_add,T.apply_symm_apply,← two_smul F,
      show (2:F)=0 from CharP.cast_eq_zero F 2,zero_smul]

end
end MemoryProofs.CSSFlagHomology

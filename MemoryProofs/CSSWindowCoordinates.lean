import MemoryProofs.CSSDegreeHomology

namespace MemoryProofs.CSSWindowCoordinates
open CSSDegreeHomology LinearMap
noncomputable section
set_option autoImplicit false

variable {F X V W X' V' W' : Type*} [Field F] [CharP F 2]
  [AddCommGroup X] [Module F X] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup X'] [Module F X'] [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module F W']

/-- Reindexing the actual adjacent maps by three linear coordinate
equivalences preserves the quotient of cycles by boundaries. -/
def homologyIn (C : Window F X V W) (D : Window F X' V' W')
    (a : X ≃ₗ[F] X') (b : V ≃ₗ[F] V') (c : W ≃ₗ[F] W')
    (up : ∀ x, D.up (a x)=b (C.up x)) (down : ∀ v, D.down (b v)=c (C.down v)) :
    Homology C ≃ₗ[F] Homology D := by
  let forward : ChainMap C D := ⟨a,b,c,LinearMap.ext up,LinearMap.ext down⟩
  let backward : ChainMap D C := ⟨a.symm,b.symm,c.symm,?_,?_⟩
  · exact homologyEquiv C D forward backward 0 0 0 0
      (LinearMap.ext fun x => by
        simp only [comp_zero,zero_comp,add_zero,zero_apply,add_apply,id_apply,comp_apply,
          forward,backward,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,← two_smul F,
          show (2:F)=0 from CharP.cast_eq_zero F 2,zero_smul])
      (LinearMap.ext fun x => by
        simp only [comp_zero,zero_comp,add_zero,zero_apply,add_apply,id_apply,comp_apply,
          forward,backward,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,← two_smul F,
          show (2:F)=0 from CharP.cast_eq_zero F 2,zero_smul])
  · apply LinearMap.ext
    intro x
    change C.up (a.symm x)=b.symm (D.up x)
    apply b.injective
    rw [b.apply_symm_apply,← up,a.apply_symm_apply]
  · apply LinearMap.ext
    intro v
    change C.down (b.symm v)=c.symm (D.down v)
    apply c.injective
    rw [c.apply_symm_apply,← down,b.apply_symm_apply]

end
end MemoryProofs.CSSWindowCoordinates

import Mathlib.Data.Matrix.Rank

namespace MemoryProofs.CSSReadoutRows
open Matrix LinearMap
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {F P X X' Z Z' C : Type*} [Field F] [Fintype P]

private theorem zero_iff_columns (D : Matrix X P F) (M : Matrix P C F) :
    D*M=0 ↔ ∀ j, D *ᵥ (fun p => M p j)=0 := by
  constructor
  · intro h j
    funext i
    exact congrFun (congrFun h i) j
  · intro h
    ext i j
    exact congrFun (h j) i

/-- An injective change of the realizable syndrome preserves the
annihilator of every fixed collection of columns. -/
theorem replace_left (A : Matrix X P F) (B : Matrix X' P F)
    (k : ∀ x, A *ᵥ x=0 ↔ B *ᵥ x=0) (M : Matrix P C F) :
    A*M=0 ↔ B*M=0 := by
  rw [zero_iff_columns A,zero_iff_columns B]
  exact ⟨fun h j => (k _).mp (h j),fun h j => (k _).mpr (h j)⟩

theorem rank_preserved (A : Matrix X P F) (B : Matrix X' P F) [Fintype X] [Fintype X']
    (k : ∀ x, A *ᵥ x=0 ↔ B *ᵥ x=0) : A.rank=B.rank := by
  have ker : LinearMap.ker A.mulVecLin=LinearMap.ker B.mulVecLin := by
    ext x
    exact k x
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  have h' := B.mulVecLin.finrank_range_add_finrank_ker
  rw [ker] at h
  unfold Matrix.rank
  omega

/-- The measured checks retain both commuting relations and the sum of
the ranks when their maps have the same kernels as the raw checks. -/
theorem orthogonal (A : Matrix X P F) (A' : Matrix X' P F) (B : Matrix Z P F) (B' : Matrix Z' P F)
    (x : ∀ v, A *ᵥ v=0 ↔ A' *ᵥ v=0) (z : ∀ v, B *ᵥ v=0 ↔ B' *ᵥ v=0)
    (raw : B*Aᵀ=0) : B'*A'ᵀ=0 := by
  have m : B'*Aᵀ=0 := (replace_left B B' z _).mp raw
  have n : A*B'ᵀ=0 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero]
      using (congrArg Matrix.transpose m)
  have o : A'*B'ᵀ=0 := (replace_left A A' x _).mp n
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero]
    using (congrArg Matrix.transpose o)

section Conjugation
variable {I I' J J' : Type*} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
  [DecidableEq I] [DecidableEq I'] [DecidableEq J] [DecidableEq J']

/-- Dualizing a conjugacy changes domain covectors by the inverse
transpose of the original domain coordinates of the dual map. -/
theorem transpose_kernel_conjugate (D : Matrix I J F) (M : Matrix I' J' F)
    (U : (I → F) ≃ₗ[F] (I' → F)) (V : (J → F) ≃ₗ[F] (J' → F))
    (intertwines : ∀ x, U (D *ᵥ x)=M *ᵥ V x) (z : I → F) :
    Dᵀ *ᵥ z=0 ↔ Mᵀ *ᵥ ((LinearMap.toMatrix' U.symm.toLinearMap)ᵀ *ᵥ z)=0 := by
  let u := LinearMap.toMatrix' U.toLinearMap
  let ui := LinearMap.toMatrix' U.symm.toLinearMap
  let v := LinearMap.toMatrix' V.toLinearMap
  let vi := LinearMap.toMatrix' V.symm.toLinearMap
  have cc : u*D=M*v := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
    apply LinearMap.ext
    intro x
    change Matrix.toLin' u (Matrix.toLin' D x)=Matrix.toLin' M (Matrix.toLin' v x)
    simpa only [u,v,Matrix.toLin'_toMatrix',LinearEquiv.coe_coe] using intertwines x
  have invU : ui*u=(1 : Matrix I I F) := by
    have inv : U.symm.toLinearMap.comp U.toLinearMap=LinearMap.id :=
      LinearMap.ext U.symm_apply_apply
    change LinearMap.toMatrix' U.symm.toLinearMap * LinearMap.toMatrix' U.toLinearMap = _
    rw [← LinearMap.toMatrix'_comp,inv,LinearMap.toMatrix'_id]
  have invV : v*vi=(1 : Matrix J' J' F) := by
    have inv : V.toLinearMap.comp V.symm.toLinearMap=LinearMap.id :=
      LinearMap.ext V.apply_symm_apply
    change LinearMap.toMatrix' V.toLinearMap * LinearMap.toMatrix' V.symm.toLinearMap = _
    rw [← LinearMap.toMatrix'_comp,inv,LinearMap.toMatrix'_id]
  have cD : D=ui*M*v := by
    rw [Matrix.mul_assoc,← cc,← Matrix.mul_assoc,invU,Matrix.one_mul]
  have cT : Dᵀ=vᵀ*(Mᵀ*uiᵀ) := by rw [cD,Matrix.transpose_mul,Matrix.transpose_mul]
  have vT : viᵀ*vᵀ=1 := by rw [← Matrix.transpose_mul,invV,Matrix.transpose_one]
  change Dᵀ *ᵥ z=0 ↔ Mᵀ *ᵥ (uiᵀ *ᵥ z)=0
  have action : Dᵀ *ᵥ z=vᵀ *ᵥ (Mᵀ *ᵥ (uiᵀ *ᵥ z)) := by
    simp only [cT,mulVec_mulVec,Matrix.mul_assoc]
  rw [action]
  constructor
  · intro h
    have eq := congrArg (fun y => viᵀ *ᵥ y) h
    change viᵀ *ᵥ (vᵀ *ᵥ (Mᵀ *ᵥ (uiᵀ *ᵥ z)))=viᵀ *ᵥ 0 at eq
    rw [mulVec_mulVec _ viᵀ vᵀ,vT,one_mulVec,mulVec_zero] at eq
    exact eq
  · intro h
    rw [h,mulVec_zero]
end Conjugation

end
end MemoryProofs.CSSReadoutRows

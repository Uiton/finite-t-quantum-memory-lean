import MemoryProofs.CSSFlagContraction

namespace MemoryProofs.CSSAnchorSplit
open Matrix MemoryProofs.CSSFlagContraction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {K A B : Type*} [Field K] [CharP K 2] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]

omit [CharP K 2] in
/-- A one-direction encoder with independent message columns has a split
dual differential, without supplying any pivot or inverse matrices. -/
theorem dual_section (G : Matrix B A K) (inj : Function.Injective G.mulVec) :
    ∃ S : Matrix B A K, Gᵀ*S=1 := by
  obtain ⟨P,h⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' G)
    (LinearMap.ker_eq_bot.mpr inj)
  have a := congrArg LinearMap.toMatrix' h
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] at a
  exact ⟨(LinearMap.toMatrix' P)ᵀ,by rw [← Matrix.transpose_mul,a,Matrix.transpose_one]⟩

abbrev KernelIndex (D : Matrix A B K) := Fin (Module.finrank K (LinearMap.ker (Matrix.toLin' D)))

omit [CharP K 2] in
theorem kernel_coordinates (D : Matrix A B K) (S : Matrix B A K) (right : D*S=1) :
    ∃ (i : Matrix B (KernelIndex D) K) (p : Matrix (KernelIndex D) B K),
      p*i=1 ∧ D*i=0 ∧ i*p=1-S*D := by
  let f := Matrix.toLin' D
  let g := Matrix.toLin' S
  have sectionEq : f.comp g=LinearMap.id := by
    simp only [f,g,← Matrix.toLin'_mul,right,Matrix.toLin'_one]
  let T : (B → K) →ₗ[K] (B → K) := LinearMap.id-g.comp f
  have inside (v : B → K) : T v ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker]
    change f (v-g (f v))=0
    rw [map_sub,← LinearMap.comp_apply,sectionEq,LinearMap.id_apply,sub_self]
  let Q := LinearMap.codRestrict (LinearMap.ker f) T inside
  let basis := (Module.finBasis K (LinearMap.ker f)).equivFun
  let i := (LinearMap.ker f).subtype.comp basis.symm.toLinearMap
  let p := basis.toLinearMap.comp Q
  have pi : p.comp i=LinearMap.id := by
    apply LinearMap.ext
    intro v
    have q : Q (i v)=basis.symm v := by
      apply Subtype.ext
      have z : f (i v)=0 := (basis.symm v).property
      change i v-g (f (i v))=i v
      rw [z,map_zero,sub_zero]
    exact (congrArg basis q).trans (basis.apply_symm_apply v)
  have fi : f.comp i=0 := by
    apply LinearMap.ext
    intro v
    exact (basis.symm v).property
  have ip : i.comp p=T := by
    apply LinearMap.ext
    intro v
    exact congrArg Subtype.val (basis.symm_apply_apply (Q v))
  refine ⟨LinearMap.toMatrix' i,LinearMap.toMatrix' p,?_,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,pi,LinearMap.toMatrix'_id]
  · have a := congrArg LinearMap.toMatrix' fi
    simpa only [f,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',map_zero] using a
  · rw [← LinearMap.toMatrix'_comp,ip]
    simp only [T,g,f,map_sub,LinearMap.toMatrix'_id,LinearMap.toMatrix'_comp,
      LinearMap.toMatrix'_toLin']

/-- The anchored two-term dual complex retains precisely the kernel of
the transpose. The empty summand has no coordinates. -/
theorem vertical_graded_exists (G : Matrix B A K) (inj : Function.Injective G.mulVec) :
    ∃ x : Data K (A ⊕ B) (KernelIndex Gᵀ ⊕ Empty),
      x.d=fromBlocks 0 Gᵀ 0 0 ∧
      (∀ i j, x.h i j ≠ 0 → i.isRight ∧ j.isLeft) ∧
      (∀ i j, x.i i j ≠ 0 → i.isRight) := by
  obtain ⟨S,hs⟩ := dual_section G inj
  obtain ⟨i,p,pi,di,ip⟩ := kernel_coordinates Gᵀ S hs
  have swap : S*Gᵀ=1+i*p := by
    have twice (M : Matrix B B K) : M+M=0 := by
      ext a b
      rw [Matrix.add_apply,← two_mul,show (2:K)=0 from CharP.cast_eq_zero K 2,zero_mul]
      rfl
    rw [ip,← add_sub_assoc,twice,zero_sub,neg_eq_of_add_eq_zero_right (twice _)]
  refine ⟨⟨fromBlocks 0 Gᵀ 0 0, fromBlocks 0 0 S 0, fromBlocks 0 0 i 0,
    fromBlocks 0 p 0 0,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_⟩
  · simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,fromBlocks_zero]
  · have empty : (0 : Matrix Empty Empty K)=1 := by ext v; cases v
    simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,pi]
    rw [← fromBlocks_one,fromBlocks_inj]
    exact ⟨rfl,rfl,rfl,empty⟩
  · simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,di,add_zero,fromBlocks_zero]
  · simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,fromBlocks_zero]
  · simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,fromBlocks_zero]
  · rw [← fromBlocks_one]
    simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,hs,swap,
      fromBlocks_add,add_zero,zero_add]

  · rintro (i|i) (j|j) <;> simp
  · rintro (i|i) (j|j) <;> simp

theorem vertical_exists (G : Matrix B A K) (inj : Function.Injective G.mulVec) :
    ∃ x : Data K (A ⊕ B) (KernelIndex Gᵀ ⊕ Empty),
      x.d=fromBlocks 0 Gᵀ 0 0 := by
  obtain ⟨x,h,_⟩ := vertical_graded_exists G inj
  exact ⟨x,h⟩

def vertical (G : Matrix B A K) (inj : Function.Injective G.mulVec) :=
  Classical.choose (vertical_graded_exists G inj)

theorem vertical_matrix (G : Matrix B A K) (inj : Function.Injective G.mulVec) :
    (vertical G inj).d=fromBlocks 0 Gᵀ 0 0 :=
  (Classical.choose_spec (vertical_graded_exists G inj)).1

end
end MemoryProofs.CSSAnchorSplit

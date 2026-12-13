import MemoryProofs.CSSLogicalComparison

namespace MemoryProofs.CSSJointBasis
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketSupport
open MemoryProofs.CSSPauliChecks MemoryProofs.PacketContactConstruction
open scoped BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {I J N : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype N] [DecidableEq N]

abbrev split (I J : Type*) := Equiv.sumArrowEquivProdArrow I J Bool

/-- The chip basis is tensored with the unchanged computational basis of
the private packets, then indexed by physical qubit sites. -/
def joint (U : Matrix (I → Bool) N ℂ) : Matrix (I ⊕ J → Bool) (N × (J → Bool)) ℂ :=
  (U ⊗ₖ (1:Mat (J → Bool))).submatrix (split I J) id

omit [DecidableEq I] [DecidableEq J] in
/-- A physical tensor factors exactly across the chip and the packet sites. -/
theorem tensor_split (a : (I ⊕ J) → Mat Bool) :
    (ModeTensor.tensor a).submatrix (split I J).symm (split I J).symm =
      ModeTensor.tensor (fun i => a (.inl i)) ⊗ₖ ModeTensor.tensor (fun j => a (.inr j)) := by
  ext ⟨x,b⟩ ⟨y,c⟩
  simp [Matrix.submatrix_apply,Matrix.kronecker_apply,ModeTensor.tensor,Fintype.prod_sum_type]

/-- A chip-only operator acts in the full joint basis through the
identity on the packet register. -/
theorem chip_action (U : Matrix (I → Bool) N ℂ)
    (Q : Op (I ⊕ J) Bool) (A : Mat (I → Bool)) (a : Mat N)
    (splitQ : Q.submatrix (split I J).symm (split I J).symm = A ⊗ₖ (1:Mat (J → Bool)))
    (acts : A*U=U*a) : Q*joint (J := J) U=joint U*chipLift a := by
  have repl : Q = (A ⊗ₖ (1:Mat (J → Bool))).submatrix (split I J) (split I J) := by
    ext x y
    have e := congrFun (congrFun splitQ ((split I J) x)) ((split I J) y)
    simpa only [Matrix.submatrix_apply,Equiv.symm_apply_apply] using e
  unfold joint
  rw [repl,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    acts,chipLift_apply]
  change _ = ((U ⊗ₖ (1:Mat (J → Bool)))*(a ⊗ₖ (1:Mat (J → Bool)))).submatrix (split I J) id
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]

/-- A private packet operator acts through its own tensor factor. -/
theorem packet_action (U : Matrix (I → Bool) N ℂ)
    (Q : Op (I ⊕ J) Bool) (r : Mat (J → Bool))
    (splitQ : Q.submatrix (split I J).symm (split I J).symm = (1:Mat (I → Bool)) ⊗ₖ r) :
    Q*joint (J := J) U=joint U*((1:Mat N) ⊗ₖ r) := by
  have repl : Q = ((1:Mat (I → Bool)) ⊗ₖ r).submatrix (split I J) (split I J) := by
    ext x y
    have e := congrFun (congrFun splitQ ((split I J) x)) ((split I J) y)
    simpa only [Matrix.submatrix_apply,Equiv.symm_apply_apply] using e
  unfold joint
  rw [repl,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  change _ = ((U ⊗ₖ (1:Mat (J → Bool)))*((1:Mat N) ⊗ₖ r)).submatrix (split I J) id
  rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

omit [Fintype N] in
theorem joint_iso (U : Matrix (I → Bool) N ℂ) (iso : Uᴴ*U=1) :
    (joint (J := J) U)ᴴ*joint (J := J) U=(1:Mat (N × (J → Bool))) := by
  unfold joint
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    PacketSectorComparison.sector_tensor_isometry U iso]
  exact Matrix.submatrix_id_id _

omit [DecidableEq I] [DecidableEq N] in
theorem joint_onto (U : Matrix (I → Bool) N ℂ) (onto : U*Uᴴ=1) :
    joint (J := J) U*(joint (J := J) U)ᴴ=(1:Mat (I ⊕ J → Bool)) := by
  let V := U ⊗ₖ (1:Mat (J → Bool))
  change V.submatrix (split I J) id*(V.submatrix (split I J) id)ᴴ=_
  rw [Matrix.conjTranspose_submatrix]
  change (V*Vᴴ).submatrix (split I J) (split I J)=_
  have adj : Vᴴ=Uᴴ ⊗ₖ (1:Mat (J → Bool)) := by
    ext ⟨n,p⟩ ⟨i,q⟩
    by_cases same : p=q <;> simp [V,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
      Matrix.one_apply,same,Ne.symm]
  rw [adj]
  change ((U ⊗ₖ (1:Mat (J → Bool)))*(Uᴴ ⊗ₖ (1:Mat (J → Bool)))).submatrix (split I J) (split I J)=_
  rw [← Matrix.mul_kronecker_mul,onto,Matrix.one_mul,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

theorem lift_chip_site (i : I) (M : Mat Bool) :
    (ModeTensor.localOp (Sum.inl i : I ⊕ J) M).submatrix (split I J).symm (split I J).symm =
      ModeTensor.localOp i M ⊗ₖ (1:Mat (J → Bool)) := by
  rw [ModeTensor.localOp,tensor_split,← ModeTensor.one]
  simp only [Sum.inl.injEq,reduceCtorEq,if_false,ModeTensor.localOp]

theorem lift_packet_site (j : J) (M : Mat Bool) :
    (ModeTensor.localOp (Sum.inr j : I ⊕ J) M).submatrix (split I J).symm (split I J).symm =
      (1:Mat (I → Bool)) ⊗ₖ ModeTensor.localOp j M := by
  rw [ModeTensor.localOp,tensor_split,← ModeTensor.one]
  simp only [Sum.inr.injEq,reduceCtorEq,if_false,ModeTensor.localOp]

abbrev chip (I J : Type*) : I ↪ I ⊕ J := ⟨Sum.inl,Sum.inl_injective⟩

theorem lift_check (r : MemoryProofs.Barrier.Bits I) (a : MemoryProofs.SafeSwap.Axis) :
    (check (chip I J) r a).submatrix (split I J).symm (split I J).symm =
      check (Function.Embedding.refl I) r a ⊗ₖ (1:Mat (J → Bool)) := by
  rw [check,tensor_split,← ModeTensor.one]
  have left (i : I) : factor (chip I J) r a (.inl i)=factor (Function.Embedding.refl I) r a i := by
    unfold factor
    have one : (Sum.inl i : I ⊕ J) ∈ patch (chip I J) r ↔ r i ≠ 0 := chip_mem_patch (chip I J) r i
    have two : i ∈ patch (Function.Embedding.refl I) r ↔ r i ≠ 0 := chip_mem_patch (Function.Embedding.refl I) r i
    by_cases h : r i ≠ 0
    · rw [if_pos (one.mpr h),if_pos (two.mpr h)]
    · rw [if_neg (fun mem => h (one.mp mem)),if_neg (fun mem => h (two.mp mem))]
  have right (j : J) : factor (chip I J) r a (.inr j)=1 := by
    apply if_neg
    intro h
    obtain ⟨i,_,hi⟩ := mem_map.mp h
    change Sum.inl i=Sum.inr j at hi
    cases hi
  simp only [left,right,check]

section Evolution
variable {M L : Type*} [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
open scoped Matrix.L2OpNorm

/-- Intertwining the finite Hamiltonians intertwines their exact
unitaries at every duration, also through a rectangular change of basis. -/
theorem evolution_action (E : Matrix M L ℂ) (A : Mat M) (B : Mat L)
    (acts : A*E=E*B) (t : ℝ) :
    MemoryProofs.Gibbs.evolution A t*E=E*MemoryProofs.Gibbs.evolution B t := by
  unfold MemoryProofs.Gibbs.evolution
  let c := -(t:ℂ)*Complex.I
  let D := c • A
  let F := c • B
  change NormedSpace.exp ℂ D*E=E*NormedSpace.exp ℂ F
  have move : D*E=E*F := by
    simp only [D,F,Matrix.smul_mul,Matrix.mul_smul,acts]
  let r : Mat M →L[ℂ] Matrix M L ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => X*E
      map_add' := fun X Y => Matrix.add_mul X Y E
      map_smul' := fun a X => Matrix.smul_mul a X E }
  let l : Mat L →L[ℂ] Matrix M L ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => E*X
      map_add' := fun X Y => Matrix.mul_add E X Y
      map_smul' := fun a X => Matrix.mul_smul E a X }
  have hD := r.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) D)
  have hF := l.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) F)
  change r (NormedSpace.exp ℂ D)=l (NormedSpace.exp ℂ F)
  apply HasSum.unique hD
  refine hF.congr_fun ?_
  intro n
  have eq := aeval_action E move (Polynomial.X^n)
  simp only [map_pow,Polynomial.aeval_X] at eq
  change ((n.factorial:ℂ)⁻¹ • D^n)*E=E*((n.factorial:ℂ)⁻¹ • F^n)
  rw [Matrix.smul_mul,Matrix.mul_smul,eq]

end Evolution

end
end MemoryProofs.CSSJointBasis

import MemoryProofs.CompressionDuhamel

namespace MemoryProofs.CompressionReference
open Matrix MeasureTheory Thermal Gibbs CompressionDuhamel
open scoped Matrix.L2OpNorm Kronecker Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {J L : Type*} [Fintype J] [DecidableEq J]

def action (A : Mat J) (u : EuclideanSpace ℂ J) : EuclideanSpace ℂ J :=
  (EuclideanSpace.equiv J ℂ).symm (A *ᵥ u)

def column (u : EuclideanSpace ℂ J) : Matrix J Unit ℂ := fun j _ => u j

private theorem euclidean_sq {I : Type*} [Fintype I] (u : EuclideanSpace ℂ I) :
    ‖u‖^2=∑ i, ‖u i‖^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt]
  positivity

omit [DecidableEq J] in
theorem column_mul (A : Mat J) (u : EuclideanSpace ℂ J) :
    A*column u=column (action A u) := rfl

omit [DecidableEq J] in
theorem column_sub (u v : EuclideanSpace ℂ J) :
    column (u-v)=column u-column v := rfl

omit [DecidableEq J] in
theorem column_norm (u : EuclideanSpace ℂ J) : ‖column u‖=‖u‖ := by
  let F : EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ J :=
    (toEuclideanLin (column u)).toContinuousLinearMap
  have act (x : EuclideanSpace ℂ Unit) : F x=x () • u := by
    ext i
    change ((column u) *ᵥ (fun p => x p)) i=x ()*u i
    simp [column,mulVec,dotProduct,mul_comm]
  have unit_weight (x : EuclideanSpace ℂ Unit) : ‖x‖=‖x ()‖ := by
    rw [EuclideanSpace.norm_eq,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)]
  change ‖F‖=‖u‖
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [act,norm_smul,unit_weight,mul_comm]
  · let e : EuclideanSpace ℂ Unit := (EuclideanSpace.equiv Unit ℂ).symm (fun _ => 1)
    have h := F.le_opNorm e
    have e' : e ()=1 := rfl
    rwa [act,unit_weight,e',one_smul,norm_one,mul_one] at h

/-- Hilbert-space form of the projected comparison. Each norm of a
column in the rectangular theorem is the Euclidean vector norm. -/
theorem vector_projected_error (H P : Mat J) (hH : Hᴴ=H) (hP : Pᴴ=P) (pp : P*P=P)
    (u : EuclideanSpace ℂ J) {t : ℝ} (ht : 0≤t) :
    ‖action (P*evolution H t) u-action (evolution (P*H*P) t*P) u‖≤
      ‖P*H*(1-P)‖*(∫ s in (0:ℝ)..t, ‖action ((1-P)*evolution H s) u‖) := by
  have h := projected_error H P hH hP pp (column u) ht
  simp_rw [← Matrix.mul_assoc (1-P),column_mul,← column_sub,column_norm] at h
  exact h

theorem vector_projected_error_squared (H P : Mat J) (hH : Hᴴ=H) (hP : Pᴴ=P) (pp : P*P=P)
    (u : EuclideanSpace ℂ J) {t : ℝ} (ht : 0≤t) :
    ‖action (P*evolution H t) u-action (evolution (P*H*P) t*P) u‖^2≤
      t*‖P*H*(1-P)‖^2*(∫ s in (0:ℝ)..t, ‖action ((1-P)*evolution H s) u‖^2) := by
  have h := projected_error_squared H P hH hP pp (column u) ht
  simp_rw [← Matrix.mul_assoc (1-P),column_mul,← column_sub,column_norm] at h
  exact h

variable [Fintype L] [DecidableEq L]

/-- The reference register is a spectator of the Hamiltonian
and of both spectral projections. -/
def lift (A : Mat J) : Mat (J × L) := A ⊗ₖ (1:Mat L)

omit [DecidableEq J] in
theorem lift_mul (A B : Mat J) : lift (L:=L) (A*B)=lift (L:=L) A*lift (L:=L) B := by
  unfold lift
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]

omit [Fintype J] [Fintype L] in
theorem lift_one : lift (L:=L) (1:Mat J)=1 := Matrix.one_kronecker_one

omit [Fintype J] [DecidableEq J] [Fintype L] in
theorem lift_sub (A B : Mat J) : lift (L:=L) (A-B)=lift (L:=L) A-lift (L:=L) B := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [lift,Matrix.kronecker_apply,sub_mul]

omit [Fintype J] [DecidableEq J] [Fintype L] in
theorem lift_adjoint (A : Mat J) : (lift (L:=L) A)ᴴ=lift (L:=L) Aᴴ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a=b
  · subst b
    simp [lift,Matrix.conjTranspose_apply,Matrix.kronecker_apply]
  · simp [lift,Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,h,Ne.symm h]

private def slice (u : EuclideanSpace ℂ (J × L)) (a : L) : EuclideanSpace ℂ J :=
  (EuclideanSpace.equiv J ℂ).symm (fun j => u (j,a))

omit [DecidableEq J] [DecidableEq L] in
private theorem norm_slices (u : EuclideanSpace ℂ (J × L)) :
    ‖u‖^2=∑ a, ‖slice u a‖^2 := by
  simp_rw [euclidean_sq]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  rfl

omit [DecidableEq J] in
private theorem slice_action (A : Mat J) (u : EuclideanSpace ℂ (J × L)) (a : L) :
    slice (action (lift A) u) a=action A (slice u a) := by
  ext i
  change ((A ⊗ₖ (1:Mat L)) *ᵥ (fun j => u j)) (i,a)=(A *ᵥ (fun j => u (j,a))) i
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,ite_mul,mul_ite]

/-- Tensoring with an arbitrary finite identity register does not
increase the coupling norm. Entangled vectors are allowed. -/
theorem lift_norm_le (A : Mat J) : ‖lift (L:=L) A‖≤‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  change ‖action (lift A) u‖≤‖A‖*‖u‖
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [norm_slices (action (lift A) u),mul_pow,norm_slices u,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [slice_action,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A (slice u a)) 2

omit [Fintype J] [Fintype L] in
private theorem lift_complements (P : Mat J) :
    (1-lift (L:=L) P : Mat (J×L))=lift (1-P) := by rw [lift_sub,lift_one]

omit [DecidableEq J] in
private theorem lift_compression (H P : Mat J) :
    lift (L:=L) P*lift H*lift P=lift (P*H*P) := by rw [← lift_mul,← lift_mul]

private theorem lift_coupling (H P : Mat J) :
    lift (L:=L) P*lift H*lift (1-P)=lift (P*H*(1-P)) := by rw [← lift_mul,← lift_mul]

theorem reference_projected_error (H P : Mat J) (hH : Hᴴ=H) (hP : Pᴴ=P) (pp : P*P=P)
    (u : EuclideanSpace ℂ (J × L)) {t : ℝ} (ht : 0≤t) :
    ‖action (lift P*evolution (lift H) t) u-action (evolution (lift (P*H*P)) t*lift P) u‖≤
      ‖P*H*(1-P)‖*(∫ s in (0:ℝ)..t, ‖action (lift (1-P)*evolution (lift H) s) u‖) := by
  have hH' : (lift (L:=L) H)ᴴ=lift H := by rw [lift_adjoint,hH]
  have hP' : (lift (L:=L) P)ᴴ=lift P := by rw [lift_adjoint,hP]
  have pp' : lift (L:=L) P*lift P=lift P := by rw [← lift_mul,pp]
  have h := vector_projected_error (lift H) (lift P) hH' hP' pp' u ht
  rw [lift_complements,lift_compression,lift_coupling] at h
  exact h.trans (mul_le_mul_of_nonneg_right (lift_norm_le _)
    (intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _)))

theorem reference_projected_error_squared (H P : Mat J) (hH : Hᴴ=H) (hP : Pᴴ=P) (pp : P*P=P)
    (u : EuclideanSpace ℂ (J × L)) {t : ℝ} (ht : 0≤t) :
    ‖action (lift P*evolution (lift H) t) u-action (evolution (lift (P*H*P)) t*lift P) u‖^2≤
      t*‖P*H*(1-P)‖^2*(∫ s in (0:ℝ)..t, ‖action (lift (1-P)*evolution (lift H) s) u‖^2) := by
  have hH' : (lift (L:=L) H)ᴴ=lift H := by rw [lift_adjoint,hH]
  have hP' : (lift (L:=L) P)ᴴ=lift P := by rw [lift_adjoint,hP]
  have pp' : lift (L:=L) P*lift P=lift P := by rw [← lift_mul,pp]
  have h := vector_projected_error_squared (lift H) (lift P) hH' hP' pp' u ht
  rw [lift_complements,lift_compression,lift_coupling] at h
  have coupling : ‖lift (L:=L) (P*H*(1-P))‖^2≤‖P*H*(1-P)‖^2 := by
    have hCoupling := lift_norm_le (L:=L) (P*H*(1-P))
    exact pow_le_pow_left₀ (by positivity) hCoupling 2
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coupling ht)
    (intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)))

end
end MemoryProofs.CompressionReference

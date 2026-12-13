import MemoryProofs.BathRows

namespace MemoryProofs.BathDyson
open MemoryProofs.BathRows MemoryProofs.BranchExpansion MemoryProofs.Diagonal MemoryProofs.Gibbs
open MemoryProofs.DrivenContour
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.Dyson
open scoped Matrix.L2OpNorm Kronecker Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {S Ω : Type*} [Fintype S] [DecidableEq S] [DecidableEq Ω]

local instance matReal {I : Type*} [Fintype I] [DecidableEq I] :
    NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

def free (S : Type*) [DecidableEq S] (E : Ω → ℝ) : Family S Ω :=
  fun _ => realDiag (fun p => E p.2.val)

theorem free_stable (E : Ω → ℝ) (z : ℂ) :
    Stable (fun t d => prop (z • free S E d) t) := by
  intro x
  refine ⟨{x},fun d hd t y i j => ?_⟩
  have hx := singleton_subset_iff.mp hd
  by_cases eq : y=x
  · subst y
    simp [entry,hx,scaled_prop,free,BoxOscillator.diagonal_heat,Matrix.diagonal_apply]
  · by_cases hy : y ∈ d <;>
      simp [entry,hx,hy,eq,Ne.symm eq,scaled_prop,free,BoxOscillator.diagonal_heat,Matrix.diagonal_apply]

theorem free_norm (E : Ω → ℝ) (z : ℂ) (hz : z.re=0) (d : Finset Ω) (t : ℝ) :
    ‖prop (z • free S E d) t‖ ≤ 1 := by
  rw [scaled_prop,free,BoxOscillator.diagonal_heat]
  apply diag_norm_le _ zero_le_one
  intro i
  simp [Complex.norm_exp,hz]

omit [Fintype S] [DecidableEq S] in
theorem fixed {X : ℝ → Family S Ω} (a : Stable X) (s : ℝ) : Stable (fun _ => X s) := by
  intro x
  obtain ⟨k,h⟩ := a x
  exact ⟨k,fun d hd _ => h d hd s⟩

/-- Both signs of real time are covered. No uniform bound on the
diagonal free Hamiltonian is needed for the interaction expansion. -/
theorem orbit (E : Ω → ℝ) (V : Family S Ω) (sv : Stable (fun _ => V))
    {M : ℝ} (mp : 0 ≤ M) (bound : ∀ d, ‖V d‖ ≤ M) (z : ℂ) (hz : z.re=0)
    (unit : ‖z‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    Regular (fun d => heat (free S E d + V d) ((t:ℂ)*z)) := by
  let A (d : Finset Ω) := z • free S E d
  let B (d : Finset Ω) := z • V d
  let X : ℝ → Family S Ω := fun s d => prop (-A d) s * B d * prop (A d) s
  have sa : Stable (fun s d => prop (A d) s) := free_stable E z
  have sb : Stable (fun s d => prop (-A d) s) := by
    simpa only [A,neg_smul] using free_stable (S := S) E (-z)
  have sx : Stable X := (sb.mul (sv.smul z)).mul sa
  have cont (d) : Continuous (fun s => X s d) :=
    ((prop_cont _).mul continuous_const).mul (prop_cont _)
  have xb (d s) : ‖X s d‖ ≤ M := by
    have l : ‖prop (-A d) s‖ ≤ 1 := by
      rw [show -A d=(-z) • free S E d by rw [neg_smul]]
      exact free_norm E (-z) (by simp [hz]) d s
    have r : ‖B d‖ ≤ M := by simpa only [B,norm_smul,unit,one_mul] using bound d
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (free_norm E z hz d s)).trans
      ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) l).trans r)))
  let term (n : ℕ) : Family S Ω := fun d =>
    prop (A d) t * iter (fun s => X s d) (fun _ => 1) n t
  let f (n : ℕ) := (M*t)^n/(n.factorial:ℝ)
  have major : HasSum f (NormedSpace.exp ℝ (M*t)) := NormedSpace.expSeries_div_hasSum_exp ℝ _
  have cap (d n) : ‖term n d‖ ≤ f n := by
    apply (norm_mul_le ..).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (free_norm E z hz d t)).trans
    have h := iter_bound (cont d) (continuous_const (y := (1:Mat (S × ↥d))))
      (fun s _ => xb d s) (fun _ _ => norm_unitary_le (by simp)) mp n t ht le_rfl
    exact h.trans_eq (by unfold f; rw [mul_pow]; ring)
  have sums (d) : HasSum (fun n => term n d) (heat (free S E d + V d) ((t:ℂ)*z)) := by
    have h := (duhamel (A d) (B d) t ht).mul_left (prop (A d) t)
    rw [← mul_assoc,cancel_prop,one_mul,show A d+B d=z • (free S E d + V d) from (smul_add ..).symm,
      scaled_prop (free S E d + V d)] at h
    exact h
  refine ⟨⟨_,by rw [← Real.exp_eq_exp_ℝ]; positivity,fun d => (sums d).norm_le_of_bounded major (cap d)⟩,?_⟩
  intro ε he
  have ll : Tendsto (fun n => NormedSpace.exp ℝ (M*t) - ∑ j ∈ range n, f j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := NormedSpace.exp ℝ (M*t))).sub major.tendsto_sum_nat
  obtain ⟨n,hn⟩ := (ll.eventually (gt_mem_nhds he)).exists
  refine ⟨fun d => ∑ j ∈ range n, term j d,stable_sum _ (fun j _ => term j)
    (fun j => fixed (sa.mul (sx.iterate cont j)) t),fun d => ?_⟩
  exact ((hasSum_nat_add_iff' n).mpr (sums d)).norm_le_of_bounded
    ((hasSum_nat_add_iff' n).mpr major) (fun i => cap d (i+n)) |>.trans hn.le


open MemoryProofs.DecodedMovingPath
theorem tensor_one_norm_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (O : Mat X) :
    ‖O ⊗ₖ (1:Mat Y)‖ ≤ ‖O‖ := by
  rw [Matrix.l2_opNorm_def (O ⊗ₖ (1:Mat Y))]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg O)
  intro v
  let w (b : Y) : EuclideanSpace ℂ X := (WithLp.equiv 2 _).symm (fun i => v (i,b))
  let z (b : Y) : EuclideanSpace ℂ X := (WithLp.equiv 2 _).symm (O *ᵥ w b)
  have entry (i : X) (b : Y) : ((O ⊗ₖ (1:Mat Y)) *ᵥ v) (i,b)=z b i := by
    simp [z,w,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,
      Matrix.one_apply,mul_ite,ite_mul]
  let out : EuclideanSpace ℂ (X × Y) := (WithLp.equiv 2 _).symm ((O ⊗ₖ (1:Mat Y)) *ᵥ v)
  change ‖out‖ ≤ _
  have squared (x : EuclideanSpace ℂ (X × Y)) : ‖x‖^2 = ∑ b : Y, ∑ i : X, ‖x (i,b)‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : X × Y => ℂ) x,Fintype.sum_prod_type,sum_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [squared out,mul_pow,squared v,mul_sum]
  apply sum_le_sum
  intro b _
  change (∑ i : X, ‖((O ⊗ₖ (1:Mat Y)) *ᵥ v) (i,b)‖^2) ≤ _
  simp only [entry, ← PiLp.norm_sq_eq_of_L2 (fun _ : X => ℂ) (z b)]
  change ‖z b‖^2 ≤ ‖O‖^2 * ∑ i, ‖w b i‖^2
  rw [← PiLp.norm_sq_eq_of_L2 (fun _ : X => ℂ) (w b), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec O (w b)) 2
theorem reservoir_norm_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (O : Mat X) :
    ‖(1:Mat Y) ⊗ₖ O‖ ≤ ‖O‖ := by
  have eq : (1:Mat Y) ⊗ₖ O = Matrix.reindex (Equiv.prodComm X Y) (Equiv.prodComm X Y)
      (O ⊗ₖ (1:Mat Y)) := by
    ext ⟨y,x⟩ ⟨v,u⟩
    simp [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.kronecker_apply,mul_comm]
  rw [eq]
  exact (reindex_norm_le _ _).trans (tensor_one_norm_le O)
theorem tensor_bound {Y : Type*} [Fintype Y] [DecidableEq Y] (A : Mat S) (B : Mat Y) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [← TensorDynamics.separated]
  exact (norm_mul_le ..).trans (mul_le_mul (tensor_one_norm_le _) (reservoir_norm_le _)
    (norm_nonneg _) (norm_nonneg _))

theorem system_regular (A : Mat S) :
    Regular (fun (d : Finset Ω) => TensorDynamics.system (↥d) A) := by
  refine ⟨⟨_,norm_nonneg A,fun _ => tensor_one_norm_le _⟩,fun ε he => ⟨fun d => TensorDynamics.system (↥d) A,?_,?_⟩⟩
  · intro x
    refine ⟨{x}, fun d hd t y i j => ?_⟩
    have hx := singleton_subset_iff.mp hd
    by_cases eq : y=x
    · subst y
      simp [entry,hx,TensorDynamics.system,Matrix.kronecker_apply]
    · by_cases hy : y ∈ d <;>
        simp [entry,hx,hy,eq,Ne.symm eq,TensorDynamics.system,Matrix.kronecker_apply,Matrix.one_apply]
  · intro d; simp [he.le]

end
end MemoryProofs.BathDyson

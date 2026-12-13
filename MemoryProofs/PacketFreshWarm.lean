import MemoryProofs.PacketFreshColumn

namespace MemoryProofs.PacketFreshWarm
open Matrix Finset MemoryProofs.Thermal MemoryProofs.TensorDynamics
open MemoryProofs.PacketProbability MemoryProofs.PacketFreshColumn
open MemoryProofs.PacketOrbitReturn (upperBand pureDensity)
open MemoryProofs.ResonantPackets (probability probabilities_sum withPacket)
open scoped BigOperators Matrix.L2OpNorm Kronecker ComplexConjugate ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {X A B : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

def freshMap (b : B → ℝ) (β : ℝ) :
    EuclideanSpace ℂ (X × A) →ₗ[ℂ] EuclideanSpace ℂ ((X × B) × (A × B)) where
  toFun v := loadFresh v b β
  map_add' v w := by ext i; exact add_mul _ _ _
  map_smul' a v := by
    ext i
    let z : ℂ := if i.1.2=i.2.2 then (Real.sqrt (probability b β i.1.2):ℂ) else 0
    change (a*v (i.1.1,i.2.1))*z=a*(v (i.1.1,i.2.1)*z)
    exact mul_assoc _ _ _

omit [DecidableEq X] [DecidableEq A] in
private theorem marginal_trace_eq (v : EuclideanSpace ℂ (X × A)) :
    (marginal v).trace.re=‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  simp only [Matrix.trace,Matrix.diag,marginal_entry,Complex.re_sum,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

omit [DecidableEq X] [DecidableEq A] in
/-- Adding a fresh Gibbs purification preserves the actual vector norm. -/
theorem fresh_norm [Nonempty B] (v : EuclideanSpace ℂ (X × A)) (b : B → ℝ) (β : ℝ) :
    ‖freshMap b β v‖=‖v‖ := by
  have eq : ‖freshMap b β v‖^2=‖v‖^2 := by
    simp only [← marginal_trace_eq]
    change (marginal (loadFresh v b β)).trace.re=(marginal v).trace.re
    rw [marginal_fresh]
    simp only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,withPacket,if_pos rfl,if_true]
    simp only [← Finset.mul_sum,← Complex.ofReal_sum,probabilities_sum,Complex.ofReal_one,mul_one]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq.le |>.antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq.ge)

/-- For a possibly coherent post-gate carrier, the physical hold can use
a uniform mixed warm-band return estimate. The outgoing probability is
bounded by the squared sum of the warm return amplitude and the input
hot-band amplitude. The new Gibbs packet is attached only once. -/
theorem loaded_warm_tail [Nonempty B] (W : Mat (X × B)) (unit : Wᴴ*W=1)
    (v : EuclideanSpace ℂ (X × A)) (hv : ‖v‖=1)
    (E : X → ℝ) (warm target p leak : ℝ) (hp : 0≤p)
    (hot : ‖(WithLp.equiv 2 _).symm
      ((upperBand (fun i : X × A => E i.1) warm) *ᵥ (fun i => v i))‖≤leak)
    (b : B → ℝ) (β : ℝ)
    (tail : ∀ ρ : Mat X, ρ.PosSemidef → ρ.trace.re=1 → (1-upperBand E warm)*ρ=ρ →
      Thermal.expect (push W (withPacket ρ b β)) (upperBand (fun i : X × B => E i.1) target)≤p) :
    Thermal.expect (push (system (A × B) W) (pureDensity (loadFresh v b β)))
      (upperBand (fun i : (X × B) × (A × B) => E i.1.1) target)≤(Real.sqrt p+leak)^2 := by
  let F := freshMap (X := X) (A := A) b β
  let T := system (A × B) W
  let Q := upperBand (fun i : (X × B) × (A × B) => E i.1.1) target
  let K := Matrix.toEuclideanCLM (𝕜 := ℂ) (Q*T)
  let vlow : EuclideanSpace ℂ (X × A) :=
    (WithLp.equiv 2 _).symm (fun i => if warm<E i.1 then 0 else v i)
  let vhigh : EuclideanSpace ℂ (X × A) :=
    (WithLp.equiv 2 _).symm (fun i => if warm<E i.1 then v i else 0)
  have split : v=vlow+vhigh := by
    ext i
    change v i=(if warm<E i.1 then 0 else v i)+(if warm<E i.1 then v i else 0)
    split <;> simp
  have small_i (i : X × A) (h : warm<E i.1) : vlow i=0 := by simp [vlow,h]
  have low : ‖vlow‖≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [show (1:ℝ)^2=‖v‖^2 by rw [hv]]
    simp only [PiLp.norm_sq_eq_of_L2]
    apply sum_le_sum
    intro i _
    change ‖if warm<E i.1 then (0:ℂ) else v i‖^2≤‖v i‖^2
    split <;> simp
  have high : ‖vhigh‖≤leak := by
    have eq : vhigh=(Matrix.toEuclideanCLM (𝕜 := ℂ)
        (upperBand (fun i : X × A => E i.1) warm)) v := by
      ext i
      change (if warm<E i.1 then v i else 0)=
        (upperBand (fun i : X × A => E i.1) warm *ᵥ (fun j => v j)) i
      by_cases h : warm<E i.1 <;> simp [upperBand,Diagonal.realDiag,Matrix.mulVec_diagonal,h]
    rw [eq]
    exact hot
  have unitT : Tᴴ*T=1 := by
    change ((W ⊗ₖ (1:Mat (A × B)))ᴴ)*(W ⊗ₖ (1:Mat (A × B)))=1
    rw [CarrierSwap.adj_tensor,← Matrix.mul_kronecker_mul,unit,Matrix.conjTranspose_one,
      Matrix.one_mul,Matrix.one_kronecker_one]
  have Kunit : ‖K‖≤1 := by
    rw [← Matrix.cstar_norm_def]
    exact (norm_mul_le ..).trans
      ((mul_le_mul
        (by apply Diagonal.diag_norm_le _ zero_le_one; intro i; by_cases h : target<E i.1.1 <;> simp [Q,h])
        (CarrierSwap.opnorm_of_gram _ unitT) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have lowOut : ‖K (F vlow)‖≤Real.sqrt p := by
    by_cases h : vlow=0
    · simp [h,Real.sqrt_nonneg]
    · let a : ℂ := (‖vlow‖:ℂ)
      let u := a⁻¹ • vlow
      have an : a≠0 := by
        change (‖vlow‖:ℂ)≠0
        exact_mod_cast (norm_ne_zero_iff.mpr h)
      have u1 : ‖u‖=1 := by
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
      have bu (i : X) (a' : A) (hh : warm<E i) : u (i,a')=0 := by
        change a⁻¹*vlow (i,a')=0
        rw [small_i (i,a') hh,mul_zero]
      have eu : vlow=a • u := by simp [u,smul_smul,an]
      have prob := probability_from_mixed W u u1 E warm target p b β bu tail
      have probNorm : ‖K (F u)‖^2≤p := by
        change ‖(WithLp.equiv 2 _).symm ((Q*T)*ᵥ (fun i => F u i))‖^2≤p
        rw [norm_upper_band]
        exact prob
      have nu : ‖K (F u)‖≤Real.sqrt p := by
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg p)
        rwa [Real.sq_sqrt hp]
      conv_lhs => rw [eu,map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) low).trans nu
  have highOut : ‖K (F vhigh)‖≤leak := by
    refine ((K.le_opNorm (F vhigh)).trans ?_).trans high
    exact (mul_le_of_le_one_left (norm_nonneg _) Kunit).trans_eq (fresh_norm vhigh b β)
  have all : ‖K (F v)‖≤Real.sqrt p+leak := by
    conv_lhs => rw [split,map_add,map_add]
    exact (norm_add_le ..).trans (add_le_add lowOut highOut)
  have last := pow_le_pow_left₀ (norm_nonneg _) all 2
  change ‖(WithLp.equiv 2 _).symm ((Q*T)*ᵥ (fun i => F v i))‖^2≤_ at last
  rwa [norm_upper_band] at last

end
end MemoryProofs.PacketFreshWarm

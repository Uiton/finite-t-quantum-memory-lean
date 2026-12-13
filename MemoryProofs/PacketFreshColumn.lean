import MemoryProofs.PacketProbability
import MemoryProofs.ResonantPackets

namespace MemoryProofs.PacketFreshColumn
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier
open MemoryProofs.TensorDynamics MemoryProofs.ResonantPackets
open MemoryProofs.PacketProbability
open MemoryProofs.PacketOrbitReturn (upperBand)
open scoped BigOperators Matrix.L2OpNorm Kronecker ComplexConjugate ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {X A B : Type*} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Load one independent purification of the next Gibbs packet. The
older packets and purifier can be stored together in the idle factor. -/
def loadFresh (v : EuclideanSpace ℂ (X × A)) (b : B → ℝ) (β : ℝ) :
    EuclideanSpace ℂ ((X × B) × (A × B)) :=
  (WithLp.equiv 2 _).symm (fun i =>
    v (i.1.1,i.2.1) * if i.1.2=i.2.2 then (Real.sqrt (probability b β i.1.2):ℂ) else 0)

omit [Fintype X] [DecidableEq X] [DecidableEq A] in
theorem marginal_fresh (v : EuclideanSpace ℂ (X × A)) (b : B → ℝ) (β : ℝ) :
    marginal (loadFresh v b β)=withPacket (marginal v) b β := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [marginal_entry,Fintype.sum_prod_type]
  unfold withPacket
  rw [marginal_entry,Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  have reduce (c : B) : loadFresh v b β ((i,k),a,c) =
      v (i,a)*(if c=k then (Real.sqrt (probability b β k):ℂ) else 0) := by
    by_cases e : c=k <;> simp [loadFresh,e,Ne.symm]
  have sum : (∑ c, loadFresh v b β ((i,k),a,c)*conj (loadFresh v b β ((j,l),a,c))) =
      v (i,a)*(Real.sqrt (probability b β k):ℂ)*conj (loadFresh v b β ((j,l),a,k)) := by
    simp only [reduce,mul_ite,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true]
  rw [sum]
  by_cases h : k=l
  · subst l
    change v (i,a)*(Real.sqrt (probability b β k):ℂ)*
      conj (v (j,a)*(if k=k then (Real.sqrt (probability b β k):ℂ) else 0)) =
      v (i,a)*conj (v (j,a))*(if k=k then (probability b β k:ℂ) else 0)
    simp only [if_pos rfl,if_true,map_mul,Complex.conj_ofReal]
    have square : (Real.sqrt (probability b β k):ℂ)^2=(probability b β k:ℂ) := by
      exact_mod_cast Real.sq_sqrt (by unfold probability; positivity)
    rw [← square]
    ring
  · simp [loadFresh,h,Ne.symm h]

omit [DecidableEq A] in
/-- The reduced chip state of an arbitrary normalized carrier is positive,
has trace one, and lies in its chip band when the carrier does. -/
theorem marginal_state (v : EuclideanSpace ℂ (X × A)) (hv : ‖v‖=1)
    (E : X → ℝ) (cut : ℝ) (band : ∀ i a, cut<E i → v (i,a)=0) :
    (marginal v).PosSemidef ∧ (marginal v).trace.re=1 ∧
    (1-upperBand E cut)*marginal v=marginal v := by
  let M : Matrix X A ℂ := fun i a => v (i,a)
  have gram : M*Mᴴ=marginal v := by
    ext i j
    rw [marginal_entry]
    rfl
  refine ⟨gram ▸ Matrix.posSemidef_self_mul_conjTranspose M,?_,?_⟩
  · have normSq := PiLp.norm_sq_eq_of_L2 (fun _ : X × A => ℂ) v
    rw [hv,one_pow,Fintype.sum_prod_type] at normSq
    simpa only [Matrix.trace,Matrix.diag,marginal_entry,Complex.re_sum,Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq] using normSq.symm
  · rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_self]
    ext i j
    rw [upperBand,Diagonal.realDiag,Matrix.diagonal_mul,marginal_entry,Matrix.zero_apply]
    by_cases h : cut<E i <;> simp [h,band]

/-- A hold estimate valid for all mixed states in a chip band applies
to the true joint column after attaching the fresh Gibbs packet. -/
theorem probability_from_mixed (W : Mat (X × B)) (v : EuclideanSpace ℂ (X × A)) (hv : ‖v‖=1)
    (E : X → ℝ) (cut target p : ℝ) (b : B → ℝ) (β : ℝ)
    (band : ∀ i a, cut<E i → v (i,a)=0)
    (tail : ∀ ρ : Mat X, ρ.PosSemidef → ρ.trace.re=1 → (1-upperBand E cut)*ρ=ρ →
      Thermal.expect (push W (withPacket ρ b β)) (upperBand (fun i : X × B => E i.1) target)≤p) :
    Thermal.expect (push (system (A × B) W) (PacketOrbitReturn.pureDensity (loadFresh v b β)))
      (upperBand (fun i : (X × B) × (A × B) => E i.1.1) target)≤p := by
  rw [lifted_band_probability W (loadFresh v b β) (fun i : X × B => E i.1) target,marginal_fresh]
  obtain ⟨pos,norm,supp⟩ := marginal_state v hv E cut band
  exact tail _ pos norm supp

end
end MemoryProofs.PacketFreshColumn

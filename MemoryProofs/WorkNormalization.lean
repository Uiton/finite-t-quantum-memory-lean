import MemoryProofs.DisorderedPartition
import MemoryProofs.ProtocolMoments

set_option maxHeartbeats 800000
namespace MemoryProofs.WorkNormalization
open Matrix Finset MemoryProofs.Thermal MemoryProofs.BranchExpansion
open MemoryProofs.DrivenContour MemoryProofs.ProtocolMoments MemoryProofs.PhysicalMoments
open scoped Matrix.L2OpNorm BigOperators Kronecker
noncomputable section
variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [Nonempty B]

def freeZ (E : B → ℝ) (β : ℝ) := ∑ b, Real.exp (-β*E b)
def prob (E : B → ℝ) (β : ℝ) (b : B) := Real.exp (-β*E b) / freeZ E β

theorem free_pos (E : B → ℝ) (β : ℝ) : 0 < freeZ E β :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem prob_sum (E : B → ℝ) (β : ℝ) : ∑ b, prob E β b = 1 := by
  simp only [prob,← sum_div]; exact div_self (free_pos E β).ne'

/-- Trial states may have different diagonal shifts. Jensen first in each
vector, then over the free thermal row, charges only the thermal mean shift. -/
theorem thermal_trial (H : Mat I) (hh : H.IsHermitian) (trial : B ↪ I)
    (E : B → ℝ) (β : ℝ) :
    Real.exp (-β * ∑ b, prob E β b * ((H (trial b) (trial b)).re-E b)) ≤
      (heat H (-(β:ℂ))).trace.re / freeZ E β := by
  let d := fun b => (H (trial b) (trial b)).re - E b
  let Q := heat H (-(β:ℂ))
  have pos (b : B) : 0 ≤ prob E β b := div_nonneg (Real.exp_pos _).le (free_pos E β).le
  have j := convexOn_exp.map_sum_le (t := univ) (w := prob E β) (p := fun b => -β*d b)
    (fun b _ => pos b) (prob_sum E β) (by simp)
  simp only [smul_eq_mul] at j
  have sums : -β * (∑ b, prob E β b*d b) = ∑ b, prob E β b*(-β*d b) := by
    rw [mul_sum]; apply sum_congr rfl; intro b _; ring
  have diag (i : I) : Real.exp (-β*(H i i).re) ≤ (Q i i).re := by
    simpa only [Q,heat,Complex.ofReal_neg] using TraceEstimates.exponential_diagonal H hh (-β) i
  change Real.exp (-β*(∑ b, prob E β b*d b)) ≤ Q.trace.re / freeZ E β
  rw [sums]; refine j.trans ?_
  calc (∑ b, prob E β b * Real.exp (-β*d b)) =
        (∑ b, Real.exp (-β*(H (trial b) (trial b)).re)) / freeZ E β := by
          rw [sum_div]; apply sum_congr rfl; intro b _
          rw [prob,div_mul_eq_mul_div,← Real.exp_add]
          congr 2; dsimp [d]; ring
    _ ≤ (∑ b, (Q (trial b) (trial b)).re) / freeZ E β :=
      div_le_div_of_nonneg_right (sum_le_sum (fun b _ => diag (trial b))) (free_pos E β).le
    _ ≤ Q.trace.re / freeZ E β := by
      apply div_le_div_of_nonneg_right _ (free_pos E β).le
      rw [Matrix.trace,Complex.re_sum]
      change (∑ b, (Q (trial b) (trial b)).re) ≤ ∑ i, (Q i i).re
      rw [← Finset.sum_map (s := univ) (e := trial) (f := fun i => (Q i i).re)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (Real.exp_pos _).le.trans (diag i))

variable {S J : Type*} [Fintype S] [DecidableEq S] [DecidableEq B] [Fintype J]

/-- In a code-adapted spin basis the thermal shift can be read from the
concrete tensor factors, allowing diagonal fields of either sign. -/
theorem joint_shift (K : Mat S) (E : B → ℝ) (A : J → Mat S) (F : J → Mat B)
    (a : S) (β : ℝ) :
    (∑ b, prob E β b * (((SpinPartition.joint K E A F) (a,b) (a,b)).re-E b)) =
      (K a a).re + ∑ j, ∑ b, prob E β b * (A j a a * F j b b).re := by
  have diag (b : B) : ((SpinPartition.joint K E A F) (a,b) (a,b)).re - E b =
      (K a a).re + ∑ j, (A j a a * F j b b).re := by
    unfold SpinPartition.joint TensorDynamics.system TensorDynamics.reservoir
    simp [Matrix.kronecker_apply,Matrix.sum_apply,Diagonal.realDiag,Complex.add_re,Complex.re_sum]
    ring
  simp_rw [diag,mul_add,mul_sum]
  rw [sum_add_distrib,← sum_mul,prob_sum,one_mul,sum_comm]

/-- A primitive bound on each matrix entry suffices for bounded local baths.
The centered case has vanishing field contribution at every cutoff. -/
theorem field_budget (E : B → ℝ) (β : ℝ) (A : J → Mat S) (F : J → Mat B)
    (a : S) {g m : ℝ} (hg : 0 ≤ g) (ha : ∀ j, ‖A j‖ ≤ g) (hf : ∀ j, ‖F j‖ ≤ m) :
    (∑ j, ∑ b, prob E β b * (A j a a * F j b b).re) ≤ Fintype.card J*(g*m) := by
  have h (j : J) (b : B) : (A j a a * F j b b).re ≤ g*m := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul ((OrderedVolume.entry_le_norm _ _ _).trans (ha j))
      ((OrderedVolume.entry_le_norm _ _ _).trans (hf j)) (norm_nonneg _) hg
  calc _ ≤ ∑ _j : J, ∑ b, prob E β b*(g*m) := by
         apply sum_le_sum; intro j _; apply sum_le_sum; intro b _
         exact mul_le_mul_of_nonneg_left (h j b) (div_nonneg (Real.exp_pos _).le (free_pos E β).le)
       _ = _ := by simp only [← sum_mul,prob_sum,one_mul,sum_const,nsmul_eq_mul,card_univ,mul_assoc]

omit [Nonempty B] [Fintype S] [DecidableEq S] [DecidableEq B] in
theorem centered_row (E : B → ℝ) (β : ℝ) (A : J → Mat S) (F : J → Mat B) (a : S)
    (center : ∀ j b, F j b b = 0) :
    (∑ j, ∑ b, prob E β b * (A j a a * F j b b).re) = 0 := by simp [center]

/-- A code state can be chosen as one spin basis vector. Only the number of
site terms and their individual norm bounds enter its disorder cost. -/
theorem code_diagonal {T : Type*} [Fintype T] (H₀ : Mat S) (V : T → Mat S)
    (a : S) (ground : H₀ a a = 0) {ε : ℝ} (size : ∀ i, ‖V i‖ ≤ ε) :
    ((H₀ + ∑ i, V i) a a).re ≤ Fintype.card T * ε := by
  simp only [Matrix.add_apply,ground,zero_add]
  exact (Complex.re_le_norm _).trans ((OrderedVolume.entry_le_norm _ _ _).trans
    (DisorderedPartition.sum_norm V size))

/-- A finite product bath denominator with either bounded or centered field
cost. It is exactly the free partition of this box, including its top levels. -/
theorem product_lower (K : Mat S) (E : B → ℝ) (A : J → Mat S) (F : J → Mat B)
    (a : S) (hh : (SpinPartition.joint K E A F).IsHermitian)
    {β δ l : ℝ} (hb : 0 ≤ β) (spin : (K a a).re ≤ δ)
    (field : ∑ j, ∑ b, prob E β b * (A j a a * F j b b).re ≤ l) :
    Real.exp (-β*(δ+l)) ≤ (heat (SpinPartition.joint K E A F) (-(β:ℂ))).trace.re / freeZ E β := by
  let trial : B ↪ S × B := ⟨fun b => (a,b), fun _ _ h => congrArg Prod.snd h⟩
  have row := thermal_trial (SpinPartition.joint K E A F) hh trial E β
  change Real.exp (-β * ∑ b, prob E β b * (((SpinPartition.joint K E A F) (a,b) (a,b)).re - E b)) ≤ _ at row
  rw [joint_shift] at row
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (add_le_add spin field) (neg_nonpos.mpr hb))).trans row

/-- In the energy basis of the disordered spin, shifting the reference energy
to the selected eigenvalue removes the entire spin cost from the denominator.
The field budget is evaluated in that same rotated spin basis. -/
theorem shifted_lower (K : Mat S) (hk : K.IsHermitian) (E : B → ℝ) (A : J → Mat S) (F : J → Mat B)
    (hh : (SpinPartition.joint K E A F).IsHermitian) (a : S) {β l : ℝ} (hb : 0 ≤ β)
    (field : let U : Mat S := hk.eigenvectorUnitary
             ∑ j, ∑ b, prob E β b*((Uᴴ*A j*U) a a * F j b b).re ≤ l) :
    Real.exp (-β*l) ≤ Real.exp (β*hk.eigenvalues a)*
      ((heat (SpinPartition.joint K E A F) (-(β:ℂ))).trace.re / freeZ E β) := by
  let U : Mat S := hk.eigenvectorUnitary
  let W := TensorDynamics.system B U
  let H := SpinPartition.joint K E A F
  have u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hk.eigenvectorUnitary.2
  have uw : Wᴴ*W=1 := CarrierSwap.tensor_unit U (1:Mat B) u (by simp [CarrierSwap.gramUnit])
  have base : (Wᴴ*H*W).IsHermitian := isHermitian_conjTranspose_mul_mul W hh
  have rot := SpinPartition.change_basis U K E A F u
  change Wᴴ*H*W = _ at rot
  rw [rot] at base
  have spin : ((Uᴴ*K*U) a a).re ≤ hk.eigenvalues a := by
    rw [show Uᴴ*K*U=Diagonal.realDiag hk.eigenvalues from hk.star_mul_self_mul_eq_diagonal]
    simp [Diagonal.realDiag]
  have low := product_lower _ E (fun j => Uᴴ*A j*U) F a base hb spin field
  rw [← rot,SpinPartition.trace_basis W H _ uw] at low
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left low (Real.exp_pos (β*hk.eigenvalues a)).le)
  rw [← Real.exp_add]; congr 1; ring

variable {A F C : Type*} [Fintype A] [Fintype F] [Fintype C]

omit [DecidableEq B] in
theorem pulse (P : Chip I (A ⊕ F) C) (u : Params) (hH : P.H.IsHermitian)
    (hd : P.driveFreeᴴ=P.driveFree) (hh : (P.H+P.control)ᴴ=P.H+P.control)
    (physical : Bool) {t : ℝ} (hb : 0 ≤ u.β) (ht : 0 ≤ t) (trial : B ↪ I) (E : B → ℝ)
    (cost : u.β*(∑ b, prob E u.β b*((P.H (trial b) (trial b)).re-E b)) ≤ u.M*(u.β*u.ε+u.Lb))
    (orders : ∀ k n, ‖(P.workExpansion hd physical u.β t hb ht).byOrder
        (Chip.workDegree ProtocolMoments.isField) (freeZ E u.β) k n‖ ≤
      (2:ℝ)^u.M*MomentEstimates.envelope u.M u.v₂ (u.M*u.A*(u.L*u.ε+2*u.q*u.τ)) (u.g*u.A*u.L) 0 k n) :
    Thermal.expect ((Thermal.push (P.X physical t) (Gibbs.equilibrium P.H u.β (partition P u.β)))^2)
      (Gibbs.equilibrium P.H u.β (partition P u.β))⁻¹ ≤ Real.exp (u.M*u.w) := by
  have lower : Real.exp (-u.M*(u.β*u.ε+u.Lb)) ≤ partition P u.β / freeZ E u.β :=
    (Real.exp_le_exp.mpr (by linarith)).trans (thermal_trial P.H hH trial E u.β)
  have zp := (div_pos_iff_of_pos_right (free_pos E u.β)).mp ((Real.exp_pos _).trans_le lower)
  exact ProtocolMoments.pulse P u hd hh physical hb ht (free_pos E u.β) zp lower orders

end
end MemoryProofs.WorkNormalization

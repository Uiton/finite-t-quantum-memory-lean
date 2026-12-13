import MemoryProofs.CSSSheafMixing

namespace MemoryProofs.CSSIncidenceWalk
open Finset MemoryProofs.CSSSheafMixing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {V : Type*} [Fintype V]

/-- Remove both trivial modes of a bipartite support walk. Its parity
mode contributes with negative sign to the upper Rayleigh estimate. -/
theorem parity_bound (w σ : V → ℝ) (M : (V → ℝ) →ₗ[ℝ] (V → ℝ))
    (vol : 0 < ∑ i, w i)
    (sgn : ∀ i, σ i*σ i=1) (balanced : mass w σ=0)
    (constant : M (fun _ : V => (1:ℝ))=fun _ : V => (1:ℝ)) (parity : M σ= -σ)
    (stationary : ∀ x, mass w (M x)=mass w x)
    (flip : ∀ x, weightPair w σ (M x)= -weightPair w σ x)
    (lam : ℝ) (hl : 0≤lam)
    (spec : ∀ y, mass w y=0 → weightPair w σ y=0 →
      weightPair w y (M y)≤lam*weightPair w y y)
    (z : V → ℝ) :
    weightPair w z (M z) ≤ lam*weightPair w z z + (mass w z)^2/(∑ i, w i) := by
  let Z := ∑ i, w i
  let a := mass w z/Z
  let b := weightPair w σ z/Z
  let y := z-a • (fun _ => (1:ℝ))-b • σ
  have az : a*Z=mass w z := div_mul_cancel₀ _ vol.ne'
  have bz : b*Z=weightPair w σ z := div_mul_cancel₀ _ vol.ne'
  have p : ∑ i, w i*σ i=0 := balanced
  have mean : mass w y=0 := by
    unfold mass y
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,mul_sub,sum_sub_distrib]
    simp_rw [mul_left_comm (w _) b]
    rw [← mul_sum,p,mul_zero,sub_zero,← sum_mul,mul_comm _ a]
    exact sub_eq_zero.mpr az.symm
  have odd : weightPair w σ y=0 := by
    have term (i : V) : w i*σ i*y i=w i*σ i*z i-a*(w i*σ i)-b*w i := by
      simp only [y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination -b*w i*sgn i
    unfold weightPair
    simp_rw [term]
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,p,mul_zero,sub_zero,← mul_sum]
    exact sub_eq_zero.mpr bz.symm
  have reduce (c d : ℝ) (v : V → ℝ) (m : mass w v=0) (o : weightPair w σ v=0) :
      weightPair w z (v+c • (fun _ : V => (1:ℝ))+d • σ)=
        weightPair w y v+c*mass w z+d*weightPair w σ z := by
    have eq (i : V) :
        w i*z i*((v+c • (fun _ : V => (1:ℝ))+d • σ) i)=
        w i*y i*v i+c*(w i*z i)+d*(w i*σ i*z i)+a*(w i*v i)+b*(w i*σ i*v i) := by
      simp only [y,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    unfold weightPair mass at *
    simp_rw [eq]
    simp only [sum_add_distrib,← mul_sum,m,o,mul_zero,add_zero]
  have repr : z=y+a • (fun _ : V => (1:ℝ))+b • σ := by unfold y; abel
  have norm := reduce a b y mean odd
  rw [← repr] at norm
  have upper := reduce a (-b) (M y) ((stationary _).trans mean)
    (by rw [flip,odd,neg_zero])
  have mz : M z=M y+a • (fun _ : V => (1:ℝ))+(-b) • σ := by
    calc
      _=M (y+a • (fun _ : V => (1:ℝ))+b • σ) := congrArg M repr
      _=_ := by rw [map_add,map_add,map_smul,map_smul,constant,parity,smul_neg,neg_smul]
  rw [← mz] at upper
  have bp : 0≤b*weightPair w σ z := by
    unfold b; rw [div_mul_eq_mul_div]; exact div_nonneg (mul_self_nonneg _) vol.le
  have ap : a*mass w z=(mass w z)^2/Z := by unfold a; rw [div_mul_eq_mul_div,sq]
  have decrease : weightPair w y y≤weightPair w z z := by
    rw [norm,ap]
    exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) vol.le)).trans (le_add_of_nonneg_right bp)
  rw [upper,ap,neg_mul]
  exact (add_le_of_nonpos_right (neg_nonpos.mpr bp)).trans
    (add_le_add ((spec y mean odd).trans (mul_le_mul_of_nonneg_left decrease hl)) le_rfl)

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- The average of the support indicator over incident upper faces. -/
def average (inc : V → F → ℝ) (s : Finset F) (v : V) := ∑ f ∈ s, inc v f

/-- Apply the adjoint incidence map after the local walk. The weights
are in counting units on upper faces, hence each column has mass one. -/
def lifted (inc : V → F → ℝ) (w : V → ℝ) (M : (V → ℝ) →ₗ[ℝ] (V → ℝ))
    (s : Finset F) (f : F) := ∑ v, w v*inc v f*M (average inc s) v

omit [DecidableEq F] in
theorem incidence_estimate (inc : V → F → ℝ) (w : V → ℝ)
    (M : (V → ℝ) →ₗ[ℝ] (V → ℝ)) (s : Finset F)
    (positive : ∀ v f, 0 ≤ inc v f) (weights : ∀ v, 0≤w v)
    (rows : ∀ v, ∑ f, inc v f=1) :
    let z := average inc s
    0≤mass w z ∧ weightPair w z z≤mass w z ∧
    mass w z=∑ f ∈ s, ∑ v, w v*inc v f ∧
    (∑ f ∈ s, lifted inc w M s f)=weightPair w z (M z) := by
  intro z
  have lo (v : V) : 0≤z v := sum_nonneg fun f _ => positive v f
  have hi (v : V) : z v≤1 := (sum_le_sum_of_subset_of_nonneg
    (subset_univ s) (fun f _ _ => positive v f)).trans_eq (rows v)
  refine ⟨sum_nonneg (fun v _ => mul_nonneg (weights v) (lo v)),?_,?_,?_⟩
  · exact sum_le_sum fun v _ => mul_le_of_le_one_right (mul_nonneg (weights v) (lo v)) (hi v)
  · rw [sum_comm]
    simp only [mass,z,average,mul_sum]
  · unfold lifted
    rw [sum_comm]
    simp only [weightPair,z,average,mul_sum,sum_mul]

variable {P : Type*} [Fintype P] {U : P → Type*} [∀ p, Fintype (U p)]

omit [DecidableEq F] in
/-- Sum disjoint parity components after pulling back an upper-face
indicator. The only spectral input here is at the component level. -/
theorem support_walk (inc : ∀ p, U p → F → ℝ) (w : ∀ p, U p → ℝ)
    (M : ∀ p, (U p → ℝ) →ₗ[ℝ] (U p → ℝ)) (s : Finset F)
    (positive : ∀ p v f, 0 ≤ inc p v f) (weights : ∀ p v, 0≤w p v)
    (rows : ∀ p v, ∑ f, inc p v f=1) (cols : ∀ f, ∑ p, ∑ v, w p v*inc p v f=1)
    (lam Z C : ℝ) (hl : 0≤lam) (hz : 0<Z) (hc : 0<C)
    (volume : ∀ p, Z/C ≤ ∑ v, w p v)
    (bound : ∀ p (z : U p → ℝ), weightPair (w p) z (M p z) ≤
      lam*weightPair (w p) z z + (mass (w p) z)^2/(∑ v, w p v)) :
    (∑ p, ∑ f ∈ s, lifted (inc p) (w p) (M p) s f) ≤
      lam*s.card+C*(s.card:ℝ)^2/Z := by
  let z (p : P) := average (inc p) s
  let m (p : P) := mass (w p) (z p)
  let vol (p : P) := ∑ v, w p v
  have h (p : P) := incidence_estimate (inc p) (w p) (M p) s (positive p) (weights p) (rows p)
  have total : ∑ p, m p=(s.card:ℝ) := by
    have e (p : P) : m p=∑ f ∈ s, ∑ v, w p v*inc p v f := (h p).2.2.1
    simp_rw [e]
    rw [sum_comm]
    simp [cols]
  calc
    _ ≤ ∑ p, (lam*m p+(m p)^2/vol p) := by
      apply sum_le_sum
      intro p _
      rw [(h p).2.2.2]
      exact (bound p (z p)).trans (add_le_add (mul_le_mul_of_nonneg_left (h p).2.1 hl) le_rfl)
    _ ≤ lam*(∑ p, m p)+C*(∑ p, m p)^2/Z := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add le_rfl (partition_mixing m vol Z C hz hc (fun p => (h p).1) volume)
    _ = _ := by rw [total]

end
end MemoryProofs.CSSIncidenceWalk

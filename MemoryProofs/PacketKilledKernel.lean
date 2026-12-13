import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace MemoryProofs.PacketKilledKernel
open Matrix Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Restrict a sampled kernel to paths whose every endpoint stays alive. -/
def killed (P : Matrix S S ℝ) (live : Finset S) : Matrix S S ℝ :=
  fun i j => if i ∈ live ∧ j ∈ live then P i j else 0

private theorem pow_bounds (P : Matrix S S ℝ) (live : Finset S) (pos : ∀ i j, 0≤P i j) :
    ∀ n i j, 0≤(killed P live^n) i j ∧ (killed P live^n) i j≤(P^n) i j := by
  have hit (i j : S) : 0≤killed P live i j ∧ killed P live i j≤P i j := by
    by_cases h : i ∈ live ∧ j ∈ live <;> simp [killed,h,pos]
  intro n
  induction n with
  | zero => intro i j; by_cases e : i=j <;> simp [pow_zero,Matrix.one_apply,e]
  | succ n ih =>
    intro i j
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    exact ⟨sum_nonneg (fun k _ => mul_nonneg (ih i k).1 (hit k j).1),
      sum_le_sum (fun k _ => mul_le_mul (ih i k).2 (hit k j).2 (hit k j).1
        ((ih i k).1.trans (ih i k).2))⟩

/-- The surviving mass after a whole packet block is at most the exact
unrestricted probability of ending in the annulus. -/
theorem block_survival (P : Matrix S S ℝ) (live : Finset S) (pos : ∀ i j, 0≤P i j)
    (n : ℕ) (hn : 0<n) (q : ℝ) (hq : 0≤q)
    (tail : ∀ i ∈ live, ∑ j ∈ live, (P^n) i j≤q) :
    ∀ i, ∑ j, (killed P live^n) i j≤q := by
  have outside (m : ℕ) (j : S) (hj : j ∉ live) (i : S) : (killed P live^(m+1)) i j=0 := by
    rw [pow_succ,Matrix.mul_apply]
    simp [killed,hj]
  have outrow (m : ℕ) (i : S) (hi : i ∉ live) (j : S) : (killed P live^(m+1)) i j=0 := by
    rw [pow_succ',Matrix.mul_apply]
    simp [killed,hi]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro i
  by_cases h : i ∈ live
  · calc
      _ = ∑ j ∈ live, (killed P live^(m+1)) i j := by
        apply Eq.symm
        exact sum_subset (subset_univ _) (fun j _ hj => outside m j hj i)
      _ ≤ ∑ j ∈ live, (P^(m+1)) i j := sum_le_sum (fun j _ => (pow_bounds P live pos _ i j).2)
      _ ≤ q := tail i h
  · simpa only [outrow m i h,Finset.sum_const_zero] using hq

/-- Every eigenvalue of the sampled killed kernel obeys the exponential
block bound. For a nonzero eigenvalue, its logarithmic escape rate
per unit physical time is at least the stated extensive rate. -/
theorem logarithmic_escape (P : Matrix S S ℝ) (live : Finset S) (pos : ∀ i j, 0≤P i j)
    (n : ℕ) (hn : 0<n) (dt c M C : ℝ) (hdt : 0<dt) (hC : 0<C)
    (tail : ∀ i ∈ live, ∑ j ∈ live, (P^n) i j≤C*Real.exp (-c*M))
    (ζ : ℂ) (z : S → ℂ) (nonzero : z≠0)
    (eig : (killed P live).map Complex.ofReal *ᵥ z=ζ • z) :
    ‖ζ‖^n≤C*Real.exp (-c*M) ∧
      (ζ≠0 → (c*M-Real.log C)/((n:ℝ)*dt)≤-Real.log ‖ζ‖/dt) := by
  classical
  let Q : Matrix S S ℝ := killed P live
  let q := C*Real.exp (-c*M)
  have qpos : 0<q := mul_pos hC (Real.exp_pos _)
  have r (i : S) : ∑ j, (Q^n) i j≤q := block_survival P live pos n hn q qpos.le tail i
  have qp : ∀ m i j, 0≤(Q^m) i j := fun m i j => (pow_bounds P live pos m i j).1
  have iterate (m : ℕ) : ((Q^m).map Complex.ofReal)*ᵥ z=ζ^m • z := by
    induction m with
    | zero =>
      rw [pow_zero,pow_zero]
      change ((1:Matrix S S ℝ).map (Complex.ofRealHom)) *ᵥ z=(1:ℂ) • z
      rw [Matrix.map_one,Matrix.one_mulVec,one_smul] <;> simp
    | succ m ih =>
      rw [pow_succ (a := Q)]
      change (((Q^m*Q).map Complex.ofRealHom)*ᵥ z)=_
      have h : Q.map Complex.ofRealHom *ᵥ z=ζ • z := eig
      change ((Q^m).map Complex.ofRealHom)*ᵥ z=ζ^m • z at ih
      rw [Matrix.map_mul,← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul,ih,smul_smul,pow_succ']
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nonzero
  letI : Nonempty S := ⟨j⟩
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image univ (fun x : S => ‖z x‖) univ_nonempty
  have ipos : 0<‖z i‖ := (norm_pos_iff.mpr (by simpa using hj)).trans_le (hm _ (mem_univ j))
  have act : ((Q^n).map Complex.ofReal *ᵥ z) i=ζ^n*z i := congrFun (iterate n) i
  have amount : ‖ζ‖^n*‖z i‖≤q*‖z i‖ := calc
    _ = ‖∑ k, ((Q^n) i k:ℂ)*z k‖ := by
      rw [← norm_pow,← norm_mul,← act]
      rfl
    _ ≤ ∑ k, ‖((Q^n) i k:ℂ)*z k‖ := norm_sum_le _ _
    _ ≤ ∑ k, (Q^n) i k*‖z i‖ := by
      apply sum_le_sum
      intro k _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (qp _ _ _)]
      exact mul_le_mul_of_nonneg_left (hm _ (mem_univ k)) (qp _ _ _)
    _ ≤ q*‖z i‖ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (r i) ipos.le
  have bound : ‖ζ‖^n≤q := (mul_le_mul_right ipos).mp amount
  refine ⟨bound,fun nz => ?_⟩
  have logbound := Real.log_le_log (pow_pos (norm_pos_iff.mpr nz) _) bound
  rw [Real.log_pow,show Real.log q=Real.log C-c*M by
    unfold q; rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp]; ring] at logbound
  have nd : 0<(n:ℝ)*dt := mul_pos (by exact_mod_cast hn) hdt
  rw [div_le_div_iff₀ nd hdt]
  have h := mul_le_mul_of_nonneg_right logbound hdt.le
  nlinarith

end
end MemoryProofs.PacketKilledKernel

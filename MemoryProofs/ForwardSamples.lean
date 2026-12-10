import MemoryProofs.ContourIntegrals
import MemoryProofs.CheckGate
import Mathlib.Order.Fin.Basic

namespace MemoryProofs.ForwardSamples
open Matrix Finset MemoryProofs.Thermal MemoryProofs.LabelledDyson MemoryProofs.ContourIntegrals
open MemoryProofs.BranchExpansion MemoryProofs.Diagonal MemoryProofs.Sylvester
open scoped BigOperators Matrix.L2OpNorm
noncomputable section

/-- Recover a single list of times common to the spin and bath factors in a
sampled Dyson product. The order includes repeated endpoints. -/
theorem sample_times {J E : Type*} [NormedRing E] [NormedAlgebra ℝ E] (K : J → ℝ → E) :
    ∀ n (w : Fin n → J) t, 0≤t → ∀ X∈words K n w t,
      ∃ s : Fin n → ℝ, Antitone s ∧ (∀ i, s i∈Set.Icc 0 t) ∧
        X=(List.ofFn (fun i => K (w i) (s i))).prod
  | 0,w,t,ht,X,h => by
    have eq : X=1 := h
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simpa using eq⟩
  | n+1,w,t,ht,X,h => by
    obtain ⟨u,hu,Y,hY,rfl⟩ := h
    obtain ⟨s,mono,inside,rfl⟩ := sample_times K n (Fin.tail w) u hu.1 Y hY
    refine ⟨Fin.cons u s,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · intro j; exact Fin.cases (fun _ => le_rfl) (fun b _ => (inside b).2) j
      · intro j; exact Fin.cases (fun h => False.elim ((not_le_of_gt (Fin.succ_pos a)) h))
          (fun b h => mono (Fin.succ_le_succ_iff.mp h)) j
    · intro i; exact Fin.cases hu (fun a => ⟨(inside a).1,(inside a).2.trans hu.2⟩) i
    · rw [List.ofFn_succ,List.prod_cons]; rfl

variable {S J : Type*} [Fintype S] [DecidableEq S]

def drift (K : Mat S) (t : ℝ) := heat K (-(t:ℂ))

theorem drift_add (K : Mat S) (a b : ℝ) : drift K a*drift K b=drift K (a+b) := by
  unfold drift heat
  rw [← Matrix.exp_add_of_commute ℂ _ _ (((Commute.refl K).smul_left _).smul_right _),← add_smul]
  push_cast; ring_nf

theorem drift_bound (K : Mat S) (hk : K.IsHermitian) {δ : ℝ} (floor : ∀ i, -δ≤hk.eigenvalues i)
    {t : ℝ} (ht : 0≤t) : ‖drift K t‖≤Real.exp (t*δ) := by
  let U : Mat S := hk.eigenvectorUnitary
  have unit : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hk.eigenvectorUnitary.2
  have inv := Matrix.inv_eq_left_inv unit
  have iu := (Matrix.isUnit_iff_isUnit_det U).mpr (Matrix.isUnit_det_of_left_inverse unit)
  have spec : K=U*realDiag hk.eigenvalues*Uᴴ := hk.spectral_theorem
  have dec : (-(t:ℂ)) • K=U*((-(t:ℂ)) • realDiag hk.eigenvalues)*U⁻¹ := by
    rw [inv,Matrix.mul_smul,Matrix.smul_mul]; exact congrArg (fun X : Mat S => (-(t:ℂ)) • X) spec
  unfold drift heat
  rw [dec,Matrix.exp_conj ℂ U _ iu,inv,right_norm (V := Uᴴ) (by simpa using unit),left_norm unit,
    show -(t:ℂ)=((-t:ℝ):ℂ) by simp,exp_realDiag]
  apply diag_norm_le _ (Real.exp_pos _).le
  intro i
  simp only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (floor i) ht]

def rotated (K B : Mat S) (t : ℝ) := drift K (-t)*B*drift K t

/-- Telescope the unperturbed spin heat over adjacent time gaps. A
noncommuting spin background only costs its spectral floor for the whole strip. -/
theorem spin_word (K : Mat S) (hk : K.IsHermitian) {δ g : ℝ}
    (floor : ∀ i, -δ≤hk.eigenvalues i) (A : J → Mat S) (hg : 0≤g) (size : ∀ j, ‖A j‖≤g) :
    ∀ n (w : Fin n → J) (s : Fin n → ℝ) (T : ℝ), 0≤T → Antitone s → (∀ i, s i∈Set.Icc 0 T) →
    ‖drift K T*(List.ofFn (fun i => rotated K (A (w i)) (s i))).prod‖≤Real.exp (T*δ)*g^n
  | 0,w,s,T,ht,_,_ => by simpa using drift_bound K hk floor ht
  | n+1,w,s,T,ht,mono,inside => by
    let V := (List.ofFn (fun i : Fin n => rotated K (A (w i.succ)) (s i.succ))).prod
    have next := spin_word K hk floor A hg size n (Fin.tail w) (Fin.tail s) (s 0) (inside 0).1
      (fun i j h => mono (Fin.succ_le_succ_iff.mpr h))
      (fun i => ⟨(inside i.succ).1,mono (Fin.zero_le _)⟩)
    change ‖drift K (s 0)*V‖≤_ at next
    rw [List.ofFn_succ,List.prod_cons]
    change ‖drift K T*(rotated K (A (w 0)) (s 0)*V)‖≤_
    have eq : drift K T*(rotated K (A (w 0)) (s 0)*V) =
        (drift K (T-s 0)*A (w 0))*(drift K (s 0)*V) := by
      unfold rotated; rw [sub_eq_add_neg,← drift_add]; simp only [Matrix.mul_assoc]
    have left := (norm_mul_le ..).trans (mul_le_mul
      (drift_bound K hk floor (sub_nonneg.mpr (inside 0).2)) (size (w 0)) (norm_nonneg _) (Real.exp_pos _).le)
    rw [eq]
    apply (norm_mul_le ..).trans ((mul_le_mul left next (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hg)).trans_eq _)
    rw [pow_succ,show T*δ=(T-s 0)*δ+s 0*δ by ring,Real.exp_add]; ring

end
end MemoryProofs.ForwardSamples

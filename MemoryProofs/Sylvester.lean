import MemoryProofs.Diagonal
import Mathlib.LinearAlgebra.Matrix.Spectrum

namespace MemoryProofs.Sylvester
open Matrix MemoryProofs.Diagonal
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem diagonal_gap₀ (k : m → ℝ) (j : n → ℝ) (X : Matrix m n ℂ)
    (b g : ℝ) (hb : 0≤b) (hg : 0<g) (hk : ∀ i, b+g ≤ k i)
    (hj₀ : ∀ i, 0≤j i) (hj : ∀ i, j i ≤ b) :
    g*‖X‖ ≤ ‖realDiag k * X - X * realDiag j‖ := by
  let D := realDiag (fun i => (k i)⁻¹)
  have hbg : 0 < b+g := by linarith
  have kp i : 0 < k i := hbg.trans_le (hk i)
  have inv : D * realDiag k = 1 := by
    unfold D realDiag
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i; simp [ne_of_gt (kp i)]
  have dnorm : ‖D‖ ≤ (b+g)⁻¹ := by
    apply diag_norm_le _ (inv_nonneg.mpr hbg.le)
    intro i
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (kp i)] using
      (inv_anti₀ hbg (hk i))
  have jnorm : ‖realDiag j‖ ≤ b := by
    apply diag_norm_le _ hb
    intro i; simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hj₀ i)] using hj i
  have lower : ‖X‖ ≤ ‖realDiag k * X‖/(b+g) := calc
    _ = ‖D * (realDiag k * X)‖ := by rw [← Matrix.mul_assoc,inv,Matrix.one_mul]
    _ ≤ ‖D‖ * ‖realDiag k * X‖ := Matrix.l2_opNorm_mul .. 
    _ ≤ (b+g)⁻¹ * ‖realDiag k * X‖ := mul_le_mul_of_nonneg_right dnorm (norm_nonneg _)
    _ = _ := by rw [div_eq_mul_inv,mul_comm]
  have upper := (Matrix.l2_opNorm_mul X (realDiag j)).trans
    (mul_le_mul_of_nonneg_left jnorm (norm_nonneg _))
  have triangle := norm_add_le (realDiag k * X - X * realDiag j) (X * realDiag j)
  rw [sub_add_cancel] at triangle
  have hlow := (le_div_iff₀ hbg).mp lower
  nlinarith

theorem diagonal_gap (k : m → ℝ) (j : n → ℝ) (X : Matrix m n ℂ)
    (a g : ℝ) (hg : 0<g) (hk : ∀ i, a+g ≤ k i) (hj : ∀ i, j i ≤ a) :
    g*‖X‖ ≤ ‖realDiag k * X - X * realDiag j‖ := by
  obtain ⟨l,hl⟩ := (Set.finite_range j).bddBelow
  let c := min l a
  have ha : 0 ≤ a-c := sub_nonneg.mpr (min_le_right _ _)
  have step := diagonal_gap₀ (fun i => k i-c) (fun i => j i-c) X (a-c) g ha hg
    (fun i => by dsimp only; linarith [hk i]) (fun i => sub_nonneg.mpr
      ((min_le_left l a).trans (hl (Set.mem_range_self i)))) (fun i => by dsimp only; linarith [hj i])
  convert step using 2
  ext i t
  simp only [realDiag,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_sub]
  ring

/-- Left and right changes of orthonormal basis preserve the induced operator norm. -/
theorem left_norm {U : Matrix m m ℂ} (hu : Uᴴ*U=1) (X : Matrix m n ℂ) : ‖U*X‖=‖X‖ := by
  have hi := norm_unitary_le hu
  have hi' : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  apply le_antisymm
  · simpa using (Matrix.l2_opNorm_mul U X).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg X))
  · calc _ = ‖Uᴴ*(U*X)‖ := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
         _ ≤ _ := by simpa using (Matrix.l2_opNorm_mul Uᴴ (U*X)).trans
                          (mul_le_mul_of_nonneg_right hi' (norm_nonneg _))

theorem right_norm {V : Matrix n n ℂ} (hv : V*Vᴴ=1) (X : Matrix m n ℂ) : ‖X*V‖=‖X‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose (X*V),Matrix.conjTranspose_mul,
      left_norm (U := Vᴴ) (by simpa using hv),Matrix.l2_opNorm_conjTranspose]

/-- Arbitrary finite Hermitian matrices, including rectangular Sylvester unknowns.
The only spectral data supplied are the ordered eigenvalue bounds. -/
theorem separated (K : Matrix m m ℂ) (J : Matrix n n ℂ) (X Y : Matrix m n ℂ)
    (hK : K.IsHermitian) (hJ : J.IsHermitian) (a g : ℝ) (hg : 0<g)
    (hk : ∀ i, a+g ≤ hK.eigenvalues i) (hj : ∀ i, hJ.eigenvalues i ≤ a)
    (eqn : K*X-X*J=Y) : g*‖X‖ ≤ ‖Y‖ := by
  let U : Matrix m m ℂ := hK.eigenvectorUnitary
  let V : Matrix n n ℂ := hJ.eigenvectorUnitary
  have u : Uᴴ*U=1 := (Matrix.mem_unitaryGroup_iff').mp hK.eigenvectorUnitary.2
  have u' : U*Uᴴ=1 := (Matrix.mem_unitaryGroup_iff).mp hK.eigenvectorUnitary.2
  have v : Vᴴ*V=1 := (Matrix.mem_unitaryGroup_iff').mp hJ.eigenvectorUnitary.2
  have v' : V*Vᴴ=1 := (Matrix.mem_unitaryGroup_iff).mp hJ.eigenvectorUnitary.2
  have kd : K = U*realDiag hK.eigenvalues*Uᴴ := hK.spectral_theorem
  have jd : J = V*realDiag hJ.eigenvalues*Vᴴ := hJ.spectral_theorem
  have ku : Uᴴ*K = realDiag hK.eigenvalues*Uᴴ := by
    calc _ = Uᴴ*(U*realDiag hK.eigenvalues*Uᴴ) := congrArg (fun A => Uᴴ*A) kd
         _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,u,Matrix.one_mul]
  have jv : J*V = V*realDiag hJ.eigenvalues := by
    calc _ = (V*realDiag hJ.eigenvalues*Vᴴ)*V := congrArg (fun A => A*V) jd
         _ = _ := by rw [Matrix.mul_assoc (V*_) Vᴴ V,v,Matrix.mul_one]
  have move : realDiag hK.eigenvalues*(Uᴴ*X*V) - (Uᴴ*X*V)*realDiag hJ.eigenvalues =
      Uᴴ*Y*V := by
    rw [← eqn,Matrix.mul_sub,Matrix.sub_mul]; congr 1
    · simpa only [Matrix.mul_assoc] using congrArg (fun M => M*X*V) ku.symm
    · simpa only [Matrix.mul_assoc] using congrArg (fun M => Uᴴ*X*M) jv.symm
  have h := diagonal_gap _ _ (Uᴴ*X*V) a g hg hk hj
  rwa [move, right_norm v', right_norm v', left_norm (U := Uᴴ) (by simpa using u'),
    left_norm (U := Uᴴ) (by simpa using u')] at h

theorem geometric {a : ℕ → ℝ} {q : ℝ} (hq : 0≤q)
    (j k : ℕ) (step : ∀ i, j ≤ i → i < j+k → a i ≤ q*a (i+1)) : a j ≤ q^k*a (j+k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    calc _ ≤ q*a (j+1) := step j (le_refl _) (by omega)
         _ ≤ q*(q^k*a (j+1+k)) := mul_le_mul_of_nonneg_left
           (ih (j+1) (fun i h₁ h₂ => step i (by omega) (by omega))) hq
         _ = _ := by rw [show j+1+k=j+(k+1) by omega,pow_succ]; ring

/-- Each shell may have different source and target dimensions. The locality
estimate is on the right-hand side Y, before taking a Sylvester inverse. -/
theorem shell_decay {M N : ℕ → Type*} [∀ i, Fintype (M i)] [∀ i, Fintype (N i)]
    [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (N i)]
    (K : ∀ i, Matrix (M i) (M i) ℂ) (J : ∀ i, Matrix (N i) (N i) ℂ)
    (X Y : ∀ i, Matrix (M i) (N i) ℂ)
    (hk : ∀ i, (K i).IsHermitian) (hj : ∀ i, (J i).IsHermitian)
    (a : ℕ → ℝ) (g v : ℝ) (hg : 0<g) (hv : 0≤v)
    (j k : ℕ) (upper : ∀ i ∈ Finset.Ico j (j+k), ∀ t, (hj i).eigenvalues t ≤ a i)
    (lower : ∀ i ∈ Finset.Ico j (j+k), ∀ t, a i+g ≤ (hk i).eigenvalues t)
    (eqn : ∀ i ∈ Finset.Ico j (j+k), K i*X i-X i*J i=Y i)
    (locality : ∀ i ∈ Finset.Ico j (j+k), ‖Y i‖ ≤ v*‖X (i+1)‖) :
    ‖X j‖ ≤ (v/g)^k * ‖X (j+k)‖ := by
  apply geometric (div_nonneg hv hg.le) j k
  intro i hlo hhi
  have hi := Finset.mem_Ico.mpr ⟨hlo,hhi⟩
  have h := (separated _ _ _ _ (hk i) (hj i) (a i) g hg (lower i hi) (upper i hi) (eqn i hi)).trans (locality i hi)
  calc ‖X i‖ ≤ (v*‖X (i+1)‖)/g := (le_div_iff₀ hg).2 (by linarith)
       _ = _ := by ring

theorem eighth_rate {a : ℕ → ℝ} (j k : ℕ) (h : ∀ i ∈ Finset.Ico j (j+k), a i ≤ (1/8 : ℝ)*a (i+1)) :
    a j ≤ Real.exp (-(k:ℝ)*Real.log 8) * a (j+k) := by
  have hh := geometric (a := a) (q := 1/8) (by norm_num) j k (fun i hl hr => h i (Finset.mem_Ico.mpr ⟨hl,hr⟩))
  rwa [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<8), ← inv_pow, ← one_div] 

end
end MemoryProofs.Sylvester

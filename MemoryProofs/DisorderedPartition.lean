import MemoryProofs.GibbsExhaustion

namespace MemoryProofs.DisorderedPartition
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.Diagonal MemoryProofs.BranchExpansion
open MemoryProofs.GibbsQuadrature MemoryProofs.GibbsExhaustion
open scoped Matrix.L2OpNorm BigOperators Topology ComplexOrder
noncomputable section
variable {S I J : Type*} [Fintype S] [DecidableEq S] [Fintype I] [Fintype J] [DecidableEq J]

theorem spin_trace (K : Mat S) (hk : K.IsHermitian) (β : ℝ) :
    (heat K (-(β:ℂ))).trace.re=∑ i, Real.exp (-β*hk.eigenvalues i) := by
  let U : Mat S := hk.eigenvectorUnitary
  have u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hk.eigenvectorUnitary.2
  rw [← SpinPartition.trace_basis U K _ u,show Uᴴ*K*U=realDiag hk.eigenvalues from hk.star_mul_self_mul_eq_diagonal,
    BoxOscillator.diagonal_heat,Matrix.trace_diagonal,Complex.re_sum]
  apply sum_congr rfl; intro i _
  rw [show -(β:ℂ)*(hk.eigenvalues i:ℂ)=((-β*hk.eigenvalues i:ℝ):ℂ) by push_cast; rfl,← Complex.ofReal_exp,Complex.ofReal_re]

private theorem entry_bound (U V : Mat S) (unit : Uᴴ*U=1) (i : S) :
    |((Uᴴ*V*U) i i).re|≤‖V‖ := by
  have other : U*Uᴴ=1 := mul_eq_one_comm.mp unit
  apply (Complex.abs_re_le_norm _).trans
  have eq : ‖Uᴴ*V*U‖=‖V‖ := by
    rw [Sylvester.right_norm other,Sylvester.left_norm (U := Uᴴ) (by simpa only [Matrix.conjTranspose_conjTranspose] using other)]
  exact (OrderedVolume.entry_le_norm _ i i).trans_eq eq

theorem spectral_floor (H V : Mat S) (h₀ : H.PosSemidef) (h : (H+V).IsHermitian) (i : S) :
    -‖V‖≤h.eigenvalues i := by
  let U : Mat S := h.eigenvectorUnitary
  have u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2
  have eig : Uᴴ*(H+V)*U=realDiag h.eigenvalues := h.star_mul_self_mul_eq_diagonal
  rw [Matrix.mul_add,Matrix.add_mul] at eig
  have at_i := congrArg (fun X : Mat S => (X i i).re) eig
  simp only [Matrix.add_apply,Complex.add_re,realDiag,Matrix.diagonal_apply_eq,Complex.ofReal_re] at at_i
  have hpos := (h₀.conjTranspose_mul_mul_same U).re_dotProduct_nonneg (Pi.single i 1)
  simp only [Matrix.mulVec_single_one,← Pi.single_star,star_one,single_dotProduct,one_mul] at hpos
  change 0≤((Uᴴ*H*U) i i).re at hpos
  linarith [(abs_le.mp (entry_bound U V u i)).1]

/-- Every bare zero-energy spin vector in the supplied orthonormal eigenbasis
contributes. Disorder may mix those vectors with arbitrarily high-energy states. -/
theorem ground_lower {R : Type*} [Fintype R] (H V : Mat S) (h₀ : H.IsHermitian) (hk : (H+V).IsHermitian)
    (ground : R ↪ S) (zero : ∀ r, h₀.eigenvalues (ground r)=0) {β δ : ℝ} (hb : 0≤β) (small : ‖V‖≤δ) :
    Fintype.card R*Real.exp (-β*δ)≤∑ i, Real.exp (-β*hk.eigenvalues i) := by
  let U : Mat S := h₀.eigenvectorUnitary
  have u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp h₀.eigenvectorUnitary.2
  have diag : Uᴴ*H*U=realDiag h₀.eigenvalues := h₀.star_mul_self_mul_eq_diagonal
  have test (r : R) : ((Uᴴ*(H+V)*U) (ground r) (ground r)).re≤(0:ℝ)+δ := by
    rw [Matrix.mul_add,Matrix.add_mul,diag]
    simp only [realDiag,Matrix.add_apply,Matrix.diagonal_apply_eq,zero,Complex.ofReal_zero,zero_add]
    exact ((le_abs_self _).trans (entry_bound U V u _)).trans small
  have h := TraceEstimates.partition_lower (Uᴴ*(H+V)*U) (isHermitian_conjTranspose_mul_mul U hk)
    ground (fun _ => 0) β δ hb test
  rw [← spin_trace _ hk,← SpinPartition.trace_basis U (H+V) _ u]
  simpa [heat,mul_comm] using h

theorem sum_norm (V : I → Mat S) {ε : ℝ} (size : ∀ i, ‖V i‖≤ε) : ‖∑ i, V i‖≤Fintype.card I*ε := by
  calc _ ≤ ∑ i, ‖V i‖ := norm_sum_le _ _
       _ ≤ ∑ _ : I, ε := sum_le_sum (fun i _ => size i)
       _ = _ := by simp

private theorem real_heat {D : Type*} [Fintype D] [DecidableEq D] (H : Mat D) (h : H.IsHermitian) (β : ℝ) :
    star (heat H (-(β:ℂ))).trace=(heat H (-(β:ℂ))).trace := by
  rw [← Matrix.trace_conjTranspose,heat,← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,show Hᴴ=H from h]
  simp [Complex.star_def]

private theorem finite_real (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (hk : K.IsHermitian)
    (ha : ∀ j, (A j)ᴴ=A j) (β : ℝ) (m k : ℕ) : (relative K A μ β m k).im=0 := by
  have hh : (joint K A μ β m k).IsHermitian := SpinPartition.joint_hermitian K (PhysicalBank.energy m k) A _
    hk ha (PhysicalBank.bare_hermitian μ β m k)
  have hb : (PhysicalBank.free J m k).IsHermitian := by
    change (realDiag _)ᴴ=realDiag _
    ext i j; by_cases h : i=j <;> simp [realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,Ne.symm,Complex.star_def]
  apply Complex.conj_eq_iff_im.mp
  change star (_ / _) = _
  rw [star_div₀,real_heat _ hh,real_heat _ hb]; rfl

/-- Two-sided bounds on the actual continuum relative partition in terms of
a bare zero-energy multiplicity and a sum of arbitrary Hermitian site perturbations. -/
theorem bounds {R : Type*} [Fintype R] (H : Mat S) (h₀ : H.PosSemidef) (V : I → Mat S)
    (herm : ∀ i, (V i)ᴴ=V i) (ground : R ↪ S) (zero : ∀ r, h₀.isHermitian.eigenvalues (ground r)=0)
    (A : J → Mat S) (ha : ∀ j, (A j)ᴴ=A j) (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β v ε g : ℝ} (hp : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v)
    (support : ∀ j, ∀ᵐ u ∂μ j, 0<u) (dis : ∀ i, ‖V i‖≤ε)
    (hg : 0≤g) (field : ∀ j, ‖A j‖≤g) (j₀ : J) :
    let K := H+∑ i, V i
    let z := series K A (continuum μ β) β
    z.im=0 ∧ Fintype.card R*Real.exp (-β*(Fintype.card I*ε))≤z.re ∧
      z.re≤(Fintype.card S*Real.exp (β*(Fintype.card I*ε)))*Real.exp ((Fintype.card J*v)*(β*g)^2/2) := by
  let D := ∑ i, V i
  let K := H+D
  let δ : ℝ := Fintype.card I*ε
  have size : ‖D‖≤δ := sum_norm V dis
  have hd : D.IsHermitian := by change (∑ i, V i)ᴴ=∑ i, V i; rw [Matrix.conjTranspose_sum]; simp only [herm]
  have hk : K.IsHermitian := h₀.isHermitian.add hd
  have floor (i : S) : -δ≤hk.eigenvalues i := (neg_le_neg size).trans (spectral_floor H D h₀ hk i)
  have b := continuum_bounds K A μ hk ha hp hv mass support floor hg field j₀
  have lim := physical_limits K A μ hk hp hv mass support floor hg field j₀
  dsimp only
  refine ⟨?_,(ground_lower H D h₀.isHermitian hk ground zero hp.le size).trans b.1,(Complex.re_le_norm _).trans b.2⟩
  have meshreal (m : ℕ) : (series K A (mesh μ β m) β).im=0 :=
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (lim.1 m))
      (tendsto_const_nhds.congr (fun k => (finite_real K A μ hk ha β m k).symm))
  exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp lim.2)
    (tendsto_const_nhds.congr (fun m => (meshreal m).symm))

end
end MemoryProofs.DisorderedPartition

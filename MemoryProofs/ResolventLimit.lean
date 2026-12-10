import MemoryProofs.TraceEstimates
namespace MemoryProofs.ResolventLimit
open Matrix Filter MemoryProofs.Thermal MemoryProofs.Diagonal MemoryProofs.Sylvester
open scoped Topology Matrix.L2OpNorm BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The resolvent at i of every finite Hermitian cutoff is a contraction,
uniformly in its dimension and in the size of its Hamiltonian. -/
theorem hermitian_resolvent (H : Mat I) (hH : H.IsHermitian) :
    ∃ R : Mat I, R*(H-Complex.I • (1:Mat I))=1 ∧ (H-Complex.I • (1:Mat I))*R=1 ∧ ‖R‖≤1 := by
  let U : Mat I := hH.eigenvectorUnitary
  let f := fun i => (hH.eigenvalues i:ℂ)-Complex.I
  have left : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have right : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have component (i : I) : 1≤‖f i‖ := by
    have imag := Complex.abs_im_le_norm (f i)
    simpa [f] using imag
  have ne (i : I) : f i≠0 := fun eq => by have t := component i; rw [eq,norm_zero] at t; linarith
  have det : H-Complex.I • (1:Mat I)=U*Matrix.diagonal f*Uᴴ := by
    have dd : Matrix.diagonal f=realDiag hH.eigenvalues-Complex.I • (1:Mat I) := by
      ext i j; by_cases eq : i=j <;> simp [f,realDiag,Matrix.diagonal_apply,Matrix.one_apply,eq]
    rw [dd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,right]
    exact congrArg (fun T : Mat I => T-Complex.I • (1:Mat I)) hH.spectral_theorem
  refine ⟨U*Matrix.diagonal (fun i => (f i)⁻¹)*Uᴴ,?_,?_,?_⟩
  · rw [det]
    calc _ = U*(Matrix.diagonal (fun i => (f i)⁻¹)*(Uᴴ*U)*Matrix.diagonal f)*Uᴴ := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [left,Matrix.mul_one,Matrix.diagonal_mul_diagonal]; simpa [ne] using right
  · rw [det]
    calc _ = U*(Matrix.diagonal f*(Uᴴ*U)*Matrix.diagonal (fun i => (f i)⁻¹))*Uᴴ := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [left,Matrix.mul_one,Matrix.diagonal_mul_diagonal]; simpa [ne] using right
  · rw [right_norm (V := Uᴴ) (by simpa using left),left_norm left]; apply diag_norm_le _ zero_le_one
    intro i; rw [norm_inv]; exact inv_le_one_of_one_le₀ (component i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
private theorem dist_contraction (R : E →L[ℂ] E) (h : ‖R‖≤1) (x y : E) :
    dist (R x) (R y)≤dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  simpa only [one_mul] using (R.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- Graph-core criterion in a common Hilbert or normed space. On core indices c,
y c=(H-i)x c, while y_m c and x_m c are the corresponding compressed graph pairs.
Graph convergence and a dense shifted core range imply strong resolvent convergence. -/
theorem from_graph_core {C : Type*} (R : ℕ → E →L[ℂ] E) (S : E →L[ℂ] E)
    (small : ∀ m, ‖R m‖≤1) (bound : ‖S‖≤1)
    (x y : C → E) (xm ym : ℕ → C → E) (dense : DenseRange y)
    (full : ∀ c, S (y c)=x c) (finite : ∀ c, ∀ᶠ m in atTop, R m (ym m c)=xm m c)
    (gx : ∀ c, Tendsto (fun m => xm m c) atTop (𝓝 (x c)))
    (gy : ∀ c, Tendsto (fun m => ym m c) atTop (𝓝 (y c))) :
    ∀ u, Tendsto (fun m => R m u) atTop (𝓝 (S u)) := by
  have core (c : C) : Tendsto (fun m => R m (y c)) atTop (𝓝 (S (y c))) := by
    rw [Metric.tendsto_nhds]; intro ε he
    filter_upwards [finite c,Metric.tendsto_nhds.mp (gx c) (ε/2) (by positivity),
      Metric.tendsto_nhds.mp (gy c) (ε/2) (by positivity)] with m eq hx hy
    rw [full]
    calc _ ≤ dist (R m (y c)) (R m (ym m c))+dist (R m (ym m c)) (x c) := dist_triangle .. 
         _ ≤ dist (y c) (ym m c)+dist (xm m c) (x c) := by rw [eq]; gcongr; exact (eq ▸ dist_contraction (R m) (small m) (y c) (ym m c))
         _ < ε := by rw [dist_comm (y c)]; linarith
  intro u; rw [Metric.tendsto_nhds]; intro ε he
  obtain ⟨c,hc⟩ := dense.exists_dist_lt u (show 0<ε/3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (core c) (ε/3) (by positivity)] with m hm
  calc _ ≤ dist (R m u) (R m (y c))+dist (R m (y c)) (S u) := dist_triangle ..
       _ ≤ dist u (y c)+(dist (R m (y c)) (S (y c))+dist (S (y c)) (S u)) :=
              add_le_add (dist_contraction _ (small m) ..) (dist_triangle ..)
       _ ≤ dist u (y c)+(dist (R m (y c)) (S (y c))+dist (y c) u) := by gcongr; exact dist_contraction _ bound ..
       _ < ε := by rw [dist_comm (y c) u]; linarith

end
end MemoryProofs.ResolventLimit

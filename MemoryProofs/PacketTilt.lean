import MemoryProofs.ContourSpinCost
import MemoryProofs.ContourIntegrals
import MemoryProofs.SwapTransport
import Mathlib.Analysis.ODE.Gronwall

namespace MemoryProofs.PacketTilt
open Matrix Finset MemoryProofs.Thermal MemoryProofs.SpinWords MemoryProofs.ContourSpinCost
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance : NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

private theorem exp_small {x : ℝ} (hp : 0 ≤ x) (hx : x ≤ 1/2) :
    Real.exp x - 1 ≤ 2*x := by
  have h := Real.exp_bound_div_one_sub_of_interval hp (by linarith)
  have h' : 1 / (1-x) ≤ 1+2*x :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg hp (show 0 ≤ 1-2*x by linarith)])
  linarith

private theorem heat_sub (e : I → ℝ) (t c : ℝ) (hc : 0 ≤ c)
    (bound : ∀ i, |Real.exp (-t*e i)-1| ≤ c) : ‖heat e t - 1‖ ≤ c := by
  have eq : heat e t - 1 = Matrix.diagonal (fun i => ((Real.exp (-t*e i)-1:ℝ):ℂ)) := by
    ext i j; by_cases h : i=j <;> simp [heat,Diagonal.realDiag,Matrix.diagonal_apply,Matrix.one_apply,h]
  rw [eq]; apply Diagonal.diag_norm_le _ hc
  intro i; simpa only [Complex.norm_real,Real.norm_eq_abs] using bound i

/-- The extensive remote part of the energy cancels before subtracting the
untilted generator. The coefficient is linear in the incident energy width. -/
theorem local_defect (e : I → ℝ) (D : Mat I) {θ q : ℝ} (hθ : 0 ≤ θ) (hq : 0 ≤ q)
    (small : θ*q ≤ 1) (loc : Local e q D) :
    ‖rotate e (θ/2) D - D‖ ≤ (3/2)*(θ*q)*‖D‖ := by
  obtain ⟨n,f,rfl,lo,hi,co⟩ := loc
  rw [remote_cancel n f _ D co,rotate]
  let t := θ/2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpos : ‖heat n (-t)-1‖ ≤ 2*(t*q) := by
    apply heat_sub _ _ _ (by positivity); intro i
    rw [neg_neg,abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (lo i))))]
    exact (exp_small (mul_nonneg ht (lo i)) (by dsimp [t]; nlinarith [mul_le_mul_of_nonneg_left (hi i) hθ])).trans
      (by nlinarith [mul_le_mul_of_nonneg_left (hi i) ht])
  have hneg : ‖heat n t - 1‖ ≤ t*q := by
    apply heat_sub _ _ _ (by positivity); intro i
    have h := mul_nonneg ht (lo i)
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    have hb := Real.one_sub_le_exp_neg (t*n i)
    rw [neg_mul] at *
    linarith [mul_le_mul_of_nonneg_left (hi i) ht]
  have hnorm : ‖heat n t‖ ≤ 1 := by
    simpa [max_eq_right (neg_nonpos.mpr ht)] using heat_norm n t q lo hi
  have eq : heat n (-t)*D*heat n t-D = (heat n (-t)-1)*D*heat n t+D*(heat n t-1) := by noncomm_ring
  change ‖heat n (-t)*D*heat n t-D‖ ≤ _
  rw [eq]
  have oneTerm := (norm_mul_le ((heat n (-t)-1)*D) (heat n t)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hnorm)
  have twoTerm := (norm_mul_le D (heat n t-1)).trans (mul_le_mul_of_nonneg_left hneg (norm_nonneg _))
  refine (norm_add_le ..).trans ((add_le_add (oneTerm.trans ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right hpos (norm_nonneg _)))) twoTerm).trans_eq ?_)
  dsimp [t]; ring

theorem total_defect {J : Type*} [Fintype J] (e : I → ℝ) (D : J → Mat I)
    (s : J → ℝ) {θ b m : ℝ} (hθ : 0 ≤ θ) (hb : 0 ≤ b) (hs : ∀ j, 0 ≤ s j)
    (small : ∀ j, θ*(b*s j) ≤ 1) (loc : ∀ j, Local e (b*s j) (D j))
    (mass : ∑ j, s j*‖D j‖ ≤ m) :
    ‖rotate e (θ/2) (∑ j, D j) - ∑ j, D j‖ ≤ (3/2)*θ*b*m := by
  have sum_eq : rotate e (θ/2) (∑ j, D j) - ∑ j, D j = ∑ j, (rotate e (θ/2) (D j)-D j) := by
    simp [rotate,Matrix.mul_sum,Matrix.sum_mul,sum_sub_distrib]
  rw [sum_eq]; refine (norm_sum_le ..).trans ?_
  calc _ ≤ ∑ j, (3/2)*(θ*(b*s j))*‖D j‖ := sum_le_sum (fun j _ =>
             local_defect e _ hθ (mul_nonneg hb (hs j)) (small j) (loc j))
       _ = (3/2)*θ*b * ∑ j, s j*‖D j‖ := by
             rw [mul_sum]; apply sum_congr rfl; intro j _; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left mass (by positivity)

/-- Transport the weighted flow relative to its own initial weighted value.
Right derivatives allow corners at product-formula mesh boundaries. -/
theorem propagator (W G : ℝ → Mat I) (F R : Mat I) (hFR : F*R=1)
    {a b c : ℝ} (hab : a ≤ b) (unit : ∀ s, (W s)ᴴ*W s=1)
    (cont : ContinuousOn W (Set.Icc a b))
    (forward : ∀ s ∈ Set.Ico a b, HasDerivWithinAt W (G s*W s) (Set.Ici s) s)
    (skew : ∀ s ∈ Set.Ico a b, (G s)ᴴ = -G s)
    (cap : ∀ s ∈ Set.Ico a b, ‖F*G s*R-G s‖ ≤ c) :
    ‖F*W b*(W a)ᴴ*R‖ ≤ Real.exp (c*(b-a)) := by
  let C := (W a)ᴴ*R
  let Y := fun s => (W s)ᴴ*F*W s*C
  let D := fun s => F*G s*R-G s
  let v := fun s => ((W s)ᴴ*D s*W s)*Y s
  have inv (s : ℝ) := mul_eq_one_comm.mp (unit s)
  have hRF := mul_eq_one_comm.mp hFR
  have cy : ContinuousOn Y (Set.Icc a b) :=
    (((ContourIntegrals.adjoint.continuous.comp_continuousOn cont).mul continuousOn_const).mul cont).mul continuousOn_const
  have deriv (s : ℝ) (hs : s ∈ Set.Ico a b) : HasDerivWithinAt Y (v s) (Set.Ici s) s := by
    have back := ContourIntegrals.adjoint.hasFDerivAt.comp_hasDerivWithinAt s (forward s hs)
    change HasDerivWithinAt (fun u => (W u)ᴴ) ((G s*W s)ᴴ) (Set.Ici s) s at back
    rw [Matrix.conjTranspose_mul,skew s hs] at back
    have h := (((back.mul_const F).mul (forward s hs)).mul_const C)
    convert h using 1
    change ((W s)ᴴ*D s*W s)*((W s)ᴴ*F*W s*C) = _
    simp only [D,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (W s) (W s)ᴴ,inv,Matrix.one_mul,← Matrix.mul_assoc R F,hRF]
    noncomm_ring
  have init : ‖Y a‖ ≤ 1 := by
    change ‖(W a)ᴴ*F*W a*((W a)ᴴ*R)‖ ≤ 1
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (W a),inv,Matrix.one_mul,Matrix.mul_assoc,hFR,Matrix.mul_one,
      Matrix.l2_opNorm_conjTranspose]
    exact Diagonal.norm_unitary_le (unit a)
  have grow (s : ℝ) (hs : s ∈ Set.Ico a b) : ‖v s‖ ≤ c*‖Y s‖+0 := by
    rw [add_zero]
    refine (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Sylvester.right_norm (inv s),Sylvester.left_norm (U := (W s)ᴴ) (by simpa using inv s)]
    exact cap s hs
  have h := norm_le_gronwallBound_of_norm_deriv_right_le cy deriv init grow b ⟨hab,le_rfl⟩
  simpa only [Y,C,Matrix.mul_assoc,Sylvester.left_norm (U := (W b)ᴴ) (by simpa using inv b),
    gronwallBound_ε0,one_mul] using h

/-- The first moment uses the same incident support without an exponential tilt. -/
theorem local_commutator (e : I → ℝ) (D : Mat I) {q : ℝ} (hq : 0 ≤ q)
    (loc : Local e q D) :
    ‖Diagonal.realDiag e*D-D*Diagonal.realDiag e‖ ≤ 2*q*‖D‖ := by
  obtain ⟨n,f,rfl,lo,hi,co⟩ := loc
  have split : Diagonal.realDiag (n+f)=Diagonal.realDiag n+Diagonal.realDiag f := by
    ext i j; by_cases h : i=j <;> simp [Diagonal.realDiag, Matrix.diagonal_apply,h]
  have hn : ‖Diagonal.realDiag n‖ ≤ q := Diagonal.diag_norm_le _ hq (fun i => by
    simpa only [Complex.norm_real,Real.norm_of_nonneg (lo i)] using hi i)
  rw [split,Matrix.add_mul,Matrix.mul_add,co.eq,add_sub_add_right_eq_sub]
  refine (norm_sub_le ..).trans ((add_le_add ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))).trans_eq ?_)
  ring

private theorem heat_inv (e : I → ℝ) (t : ℝ) : heat e (-t)*heat e t=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp only [heat,Diagonal.realDiag,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,neg_neg,
      ← Complex.ofReal_mul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,
      Matrix.one_apply_eq]
  · simp [heat,Diagonal.realDiag,Matrix.diagonal_mul,Matrix.diagonal_apply,h,Matrix.one_apply]

def generator {J : Type*} [Fintype J] (D : J → Mat I) : Mat I := (-Complex.I) • ∑ j, D j

omit [DecidableEq I] in
theorem gen_skew {J : Type*} [Fintype J] (D : J → Mat I) (herm : ∀ j, (D j)ᴴ=D j) :
    (generator D)ᴴ = - generator D := by
  simp [generator,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,herm,Complex.star_def]

private theorem gen_defect {J : Type*} [Fintype J] (e : I → ℝ) (D : J → Mat I) (t : ℝ) :
    ‖heat e (-t)*generator D*heat e t-generator D‖ = ‖rotate e t (∑ j, D j)-∑ j, D j‖ := by
  rw [generator,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,norm_smul]
  simp [rotate]

/-- Integration of the untilted commutator controls the difference of the
two Heisenberg energy observables in operator norm across the entire path. -/
theorem mean_transfer {J : Type*} [Fintype J] (e : I → ℝ) (D : ℝ → J → Mat I)
    (s : J → ℝ) (W : ℝ → Mat I) {a b b₀ m : ℝ} (hab : a ≤ b)
    (hb₀ : 0 ≤ b₀) (hs : ∀ j, 0 ≤ s j) (unit : ∀ t, (W t)ᴴ*W t=1)
    (cont : ContinuousOn W (Set.Icc a b))
    (flow : ∀ t ∈ Set.Ico a b, HasDerivWithinAt W (generator (D t)*W t) (Set.Ici t) t)
    (herm : ∀ t ∈ Set.Ico a b, ∀ j, (D t j)ᴴ=D t j)
    (loc : ∀ t ∈ Set.Ico a b, ∀ j, Local e (b₀*s j) (D t j))
    (mass : ∀ t ∈ Set.Ico a b, ∑ j, s j*‖D t j‖ ≤ m) :
    ‖(W b)ᴴ*Diagonal.realDiag e*W b - (W a)ᴴ*Diagonal.realDiag e*W a‖ ≤ 2*b₀*m*(b-a) := by
  let E := Diagonal.realDiag e
  let Y := fun t => (W t)ᴴ*E*W t - (W a)ᴴ*E*W a
  let v := fun t => (W t)ᴴ*(E*generator (D t)-generator (D t)*E)*W t
  have cy : ContinuousOn Y (Set.Icc a b) :=
    (((ContourIntegrals.adjoint.continuous.comp_continuousOn cont).mul continuousOn_const).mul cont).sub continuousOn_const
  have der (t : ℝ) (ht : t ∈ Set.Ico a b) : HasDerivWithinAt Y (v t) (Set.Ici t) t := by
    have back := ContourIntegrals.adjoint.hasFDerivAt.comp_hasDerivWithinAt t (flow t ht)
    change HasDerivWithinAt (fun u => (W u)ᴴ) ((generator (D t)*W t)ᴴ) (Set.Ici t) t at back
    rw [Matrix.conjTranspose_mul,gen_skew _ (herm t ht)] at back
    have h := (((back.mul_const E).mul (flow t ht)).sub_const ((W a)ᴴ*E*W a))
    convert h using 1
    dsimp only [v]; noncomm_ring
  have cap (t : ℝ) (ht : t ∈ Set.Ico a b) : ‖v t‖ ≤ 0*‖Y t‖+2*b₀*m := by
    have inv := mul_eq_one_comm.mp (unit t)
    rw [zero_mul,zero_add]
    dsimp only [v]
    rw [Sylvester.right_norm inv,Sylvester.left_norm (U := (W t)ᴴ) (by simpa using inv),
      generator,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,norm_smul]
    simp only [norm_neg,Complex.norm_I,one_mul,Matrix.mul_sum,Matrix.sum_mul,← sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    calc _ ≤ ∑ j, 2*(b₀*s j)*‖D t j‖ := sum_le_sum (fun j _ =>
               local_commutator e _ (mul_nonneg hb₀ (hs j)) (loc t ht j))
         _ = (2*b₀) * ∑ j, s j*‖D t j‖ := by
               rw [mul_sum]; apply sum_congr rfl; intro j _; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (mass t ht) (by positivity)
  have ha : ‖Y a‖ ≤ 0 := by simp [Y]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le cy der ha cap b ⟨hab,le_rfl⟩
  simpa only [Y,E,gronwallBound_K0,zero_add] using h

/-- Squaring the tilted vector norm gives the measured exponential energy
moment in the joint check basis, including degenerate energies. -/
theorem spectral_moment (e : I → ℝ) (θ : ℝ) (z : EuclideanSpace ℂ I) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (heat e (-(θ/2))) z‖^2 =
      ∑ i, Real.exp (θ*e i)*‖z i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply sum_congr rfl; intro i _
  change ‖(heat e (-(θ/2)) *ᵥ (fun j => z j)) i‖^2=_
  rw [heat,Diagonal.realDiag,Matrix.mulVec_diagonal,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_nat_mul,neg_neg]
  push_cast; congr 2; ring

/-- For any initial purification vector, the exponential energy moment at
the right endpoint costs three times the integrated weighted defect budget.
The hypotheses on the support sizes and the sum of local norms are separate. -/
theorem moment {J : Type*} [Fintype J] (e : I → ℝ) (D : ℝ → J → Mat I)
    (s : J → ℝ) (W : ℝ → Mat I) (ψ : EuclideanSpace ℂ I)
    {a b θ b₀ m : ℝ} (hab : a ≤ b) (hθ : 0 ≤ θ) (hb₀ : 0 ≤ b₀)
    (hs : ∀ j, 0 ≤ s j) (small : ∀ j, θ*(b₀*s j) ≤ 1)
    (unit : ∀ t, (W t)ᴴ*W t=1) (cont : ContinuousOn W (Set.Icc a b))
    (flow : ∀ t ∈ Set.Ico a b, HasDerivWithinAt W (generator (D t)*W t) (Set.Ici t) t)
    (herm : ∀ t ∈ Set.Ico a b, ∀ j, (D t j)ᴴ=D t j)
    (loc : ∀ t ∈ Set.Ico a b, ∀ j, Local e (b₀*s j) (D t j))
    (mass : ∀ t ∈ Set.Ico a b, ∑ j, s j*‖D t j‖ ≤ m) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (heat e (-(θ/2))*W b) ψ‖^2 ≤
      Real.exp (3*θ*b₀*m*(b-a))*‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (heat e (-(θ/2))*W a) ψ‖^2 := by
  let F := heat e (-(θ/2))
  let R := heat e (θ/2)
  let Q := F*W b*(W a)ᴴ*R
  have op : ‖Q‖ ≤ Real.exp ((3/2)*θ*b₀*m*(b-a)) :=
    propagator W (fun t => generator (D t)) F R (heat_inv e _) hab unit cont flow
      (fun t ht => gen_skew _ (herm t ht)) (fun t ht =>
        (gen_defect e (D t) _).le.trans (total_defect e _ s hθ hb₀ hs small (loc t ht) (mass t ht)))
  have eq : Q*(F*W a)=F*W b := by
    change F*W b*(W a)ᴴ*R*(F*W a)=_
    rw [Matrix.mul_assoc,← Matrix.mul_assoc R F,mul_eq_one_comm.mp (heat_inv e (θ/2)),Matrix.one_mul,
      Matrix.mul_assoc,unit,Matrix.mul_one]
  let y := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (F*W a) ψ
  have act : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (F*W b) ψ = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) Q y := by
    rw [← eq,map_mul]; rfl
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (F*W b) ψ‖^2 ≤ _*‖y‖^2
  rw [act]
  have le := ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) Q).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right ((Matrix.cstar_norm_def Q).symm.le.trans op) (norm_nonneg y))
  refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul]; push_cast; congr 2; ring

end
end MemoryProofs.PacketTilt

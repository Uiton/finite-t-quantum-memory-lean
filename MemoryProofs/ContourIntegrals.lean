import MemoryProofs.DrivenContour
namespace MemoryProofs.ContourIntegrals
open MemoryProofs.LabelledDyson MemoryProofs.BranchExpansion MemoryProofs.MomentEstimates
open MemoryProofs.Thermal MemoryProofs.DrivenContour MeasureTheory Matrix
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
variable {E J : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

/-- Products sampled at ordered times, with the newest letter on the left. -/
def words (K : J → ℝ → E) : (n : ℕ) → (Fin n → J) → ℝ → Set E
  | 0,_,_ => {1}
  | n+1,w,t => {x | ∃ s∈Set.Icc 0 t, ∃ y∈words K n (Fin.tail w) s, x=K (w 0) s*y}

/-- A word integral tested by a real-linear functional, allowing adjoint
branches and trace functionals. The volume is separate from its integrand. -/
def Controls {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (X : D) (S : Set D) (v : ℝ) :=
  ∀ (f : D →L[ℝ] ℂ) (b : ℝ), 0≤b → (∀ x∈S, ‖f x‖≤b) → ‖f X‖≤v*b

theorem integral_words (K : J → ℝ → E) (cont : ∀ j, Continuous (K j)) :
    ∀ n w t, 0≤t → Controls (term K n w t) (words K n w t) (coeff t n)
  | 0,w,t,_ => by intro f b hb bound; simpa [term,coeff] using bound 1 (by simp [words])
  | n+1,w,t,ht => by
    intro f b hb bound
    have hi := ((cont (w 0)).mul (continuous_term K cont n (Fin.tail w))).intervalIntegrable (μ := volume) 0 t
    rw [term,← f.intervalIntegral_comp_comm hi]
    apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
    calc _ ≤ ∫ s in (0:ℝ)..t, coeff s n*b := by
              apply intervalIntegral.integral_mono_on ht
                ((f.continuous.comp ((cont _).mul (continuous_term K cont n _))).norm.intervalIntegrable ..)
                ((by unfold coeff; fun_prop : Continuous (fun s : ℝ => coeff s n*b)).intervalIntegrable ..)
              intro s hs
              let g := f.comp (ContinuousLinearMap.mul ℝ E (K (w 0) s))
              exact integral_words K cont n (Fin.tail w) s hs.1 g b hb
                (fun x hx => bound _ ⟨s,hs,x,hx,rfl⟩)
         _ = _ := by
              unfold coeff; rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,integral_pow]
              simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,div_eq_mul_inv,_root_.mul_inv_rev]
              ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [CompleteSpace E] in
theorem map {X : E} {S : Set E} {v : ℝ} (h : Controls X S v) (g : E →L[ℝ] F) :
    Controls (g X) (g '' S) v := by
  intro f b hb bound; exact h (f.comp g) b hb (fun x hx => bound _ ⟨x,hx,rfl⟩)

omit [CompleteSpace E] in
theorem product {X Y : E} {S T : Set E} {u v : ℝ} (hx : Controls X S u) (hy : Controls Y T v) (hv : 0≤v) :
    Controls (X*Y) (Set.image2 (·*·) S T) (u*v) := by
  intro f b hb bound
  rw [mul_assoc]
  apply hx (f.comp ((ContinuousLinearMap.mul ℝ E).flip Y)) (v*b) (mul_nonneg hv hb)
  intro x h; exact hy (f.comp (ContinuousLinearMap.mul ℝ E x)) b hb (fun y ht => bound _ ⟨x,h,y,ht,rfl⟩)

variable {I : Type*} [Fintype I] [DecidableEq I]
local instance : NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

def adjoint : Mat I →L[ℝ] Mat I := LinearMap.toContinuousLinearMap {
  toFun := Matrix.conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' := fun r A => by simp [Matrix.conjTranspose_smul] }

def traceMap : Mat I →L[ℝ] ℂ :=
  ((Matrix.traceLinearMap I ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap

/-- Apply a word majorant inside all four time integrals, including the
reversed real branch. Its adjoint is real-linear. -/
theorem four {X Y Z V : Mat I} {S T U W : Set (Mat I)} {a b c d : ℝ}
    (x : Controls X S a) (y : Controls Y T b) (z : Controls Z U c) (v : Controls V W d)
    (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (m : ℝ) (hm : 0≤m)
    (major : ∀ i∈S, ∀ j∈T, ∀ k∈U, ∀ l∈W, ‖(i*jᴴ*k*l).trace‖≤m) :
    ‖(X*Yᴴ*Z*V).trace‖≤a*b*c*d*m := by
  apply product (product (product x (map y adjoint) hb) z hc) v hd traceMap m hm
  rintro _ ⟨_,⟨_,⟨i,hi,_,⟨j,hj,rfl⟩,rfl⟩,k,hk,rfl⟩,l,hl,rfl⟩
  exact major i hi j hj k hk l hl

variable {A C : Type*} [Fintype A] [Fintype C]
open MemoryProofs.Dyson
def samples (base : Mat I) (K : A → ℝ → Mat I) (w : History A) (t : ℝ) :=
  (fun x => base*x) '' words K w.1 w.2 t

omit [Fintype A] in
theorem branch (base : Mat I) (K : A → ℝ → Mat I) (hc : ∀ j, Continuous (K j)) (w : History A) (t : ℝ) (ht : 0≤t) :
    Controls (base*term K w.1 w.2 t) (samples base K w t) (coeff t w.1) :=
  map (integral_words K hc w.1 w.2 t ht) (ContinuousLinearMap.mul ℝ (Mat I) base)

/-- A pointwise estimate on four sampled products gives the bound on the
actual Hamiltonian's individual work history with all four factorial volumes. -/
theorem work_word (P : Chip I A C) (hd : P.driveFreeᴴ=P.driveFree) (phys : Bool) (β t : ℝ) (hp : 0≤β) (ht : 0≤t)
    (w : Chip.Quad A C) (b : ℝ) (hb : 0≤b) :
    let hminus := translated ((-1:ℂ) • P.free) (fun j => (-1:ℂ) • P.perturbation j)
    let hplus := translated ((1:ℂ) • P.free) (fun j => (1:ℂ) • P.perturbation j)
    let realBranch := translated (Chip.negI • P.driveFree) (fun j => Chip.negI • P.driveTerms j)
    let first := samples (prop ((-1:ℂ) • P.free) (2*β)) hminus w.1.1.1 (2*β)
    let second := samples (P.endpoint phys t) realBranch w.1.1.2 t
    let third := samples (prop ((1:ℂ) • P.free) β) hplus w.1.2 β
    let last := samples (P.endpoint phys t) realBranch w.2 t
    (∀ i∈first, ∀ j∈second, ∀ k∈third, ∀ l∈last, ‖(i*jᴴ*k*l).trace‖≤b) →
    ‖((P.workExpansion hd phys β t hp ht).term w).trace‖ ≤
      coeff (2*β) w.1.1.1.1*coeff t w.1.1.2.1*coeff β w.1.2.1*coeff t w.2.1*b := by
  dsimp only; intro bound
  have m := branch (prop ((-1:ℂ) • P.free) (2*β)) _ (translated_cont ((-1:ℂ) • P.free) (fun j => (-1:ℂ) • P.perturbation j)) w.1.1.1 (2*β) (by positivity)
  have p := branch (prop ((1:ℂ) • P.free) β) _ (translated_cont ((1:ℂ) • P.free) (fun j => (1:ℂ) • P.perturbation j)) w.1.2 β hp
  have r (v : History (C ⊕ A)) := branch (P.endpoint phys t) _ (translated_cont (Chip.negI • P.driveFree) (fun j => Chip.negI • P.driveTerms j)) v t ht
  exact four m (r w.1.1.2) p (r w.2) (by unfold coeff; positivity) (by unfold coeff; positivity)
    (by unfold coeff; positivity) b hb bound

end
end MemoryProofs.ContourIntegrals

import MemoryProofs.WorkSamples
import MemoryProofs.WorkNormalization

namespace MemoryProofs.NativeWorkSum
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.BranchExpansion
open MemoryProofs.DrivenContour MemoryProofs.LabelledDyson MemoryProofs.Dyson
open MemoryProofs.OrderedIntegrals MemoryProofs.MomentEstimates MemoryProofs.WorkSamples
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
set_option maxHeartbeats 700000

private theorem coeff_pos {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ coeff t n := by
  unfold coeff; positivity

/-- Sharp volume for the ordered simplex from a bound restricted to ordered
points. Only the polynomial majorant needs an integrability proof. -/
theorem simplex_cap : ∀ n (f : (Fin n → ℝ) → ℂ) {t K : ℝ}, 0 ≤ t → 0 ≤ K →
    (∀ a, Ordered t a → ‖f a‖ ≤ K) → ‖simplex n f t‖ ≤ coeff t n * K
  | 0,f,t,K,_,_,bound => by
    simpa [simplex,coeff] using bound Fin.elim0 ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n+1,f,t,K,ht,hK,bound => by
    have poly : Continuous (fun u : ℝ => coeff u n*K) := by unfold coeff; fun_prop
    have cap (u : ℝ) (hu : u ∈ Set.Ioc 0 t) :
        ‖simplex n (fun s => f (Fin.cons u s)) u‖ ≤ coeff u n*K :=
      simplex_cap n _ hu.1.le hK (fun s h => bound _ (OrderedIntegrals.cons ⟨hu.1.le,hu.2⟩ h))
    rw [simplex]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun u => coeff u n*K)
      (by rw [Set.uIoc_of_le ht,ae_restrict_iff' measurableSet_Ioc]; exact Filter.Eventually.of_forall cap)
      (poly.intervalIntegrable ..)).trans_eq ?_
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht (fun u hu => mul_nonneg (coeff_pos hu.1 n) hK))]
    unfold coeff; rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_succ,div_eq_mul_inv,_root_.mul_inv_rev]; ring

variable {I J C : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype C]

def sample (P : Chip I J C) (phys : Bool) (β t : ℝ) (w : Chip.Quad J C)
    (a : Fin w.1.1.1.1 → ℝ) (b : Fin w.1.1.2.1 → ℝ)
    (c : Fin w.1.2.1 → ℝ) (d : Fin w.2.1 → ℝ) : ℂ :=
  let minus := translated ((-1:ℂ) • P.free) (fun j => (-1:ℂ) • P.perturbation j)
  let plus := translated ((1:ℂ) • P.free) (fun j => (1:ℂ) • P.perturbation j)
  let realK := translated (Chip.negI • P.driveFree) (fun j => Chip.negI • P.driveTerms j)
  let E := P.endpoint phys t
  (prop ((-1:ℂ) • P.free) (2*β) * letters minus w.1.1.1 a * (letters realK w.1.1.2 b)ᴴ *
    (Eᴴ * prop ((1:ℂ) • P.free) β) * letters plus w.1.2 c * E * letters realK w.2 d).trace

def volumes {A B : Type*} (β t : ℝ) (w : Chip.Quad A B) : ℝ :=
  coeff (2*β) w.1.1.1.1 * coeff t w.1.1.2.1 * coeff β w.1.2.1 * coeff t w.2.1

/-- Integrate the actual sampled trace, including its adjointed real word, on
the four nested simplices. A separate bound can be used for each history. -/
theorem history (P : Chip I J C) (hd : P.driveFreeᴴ=P.driveFree) (phys : Bool)
    {β t B K : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ t) (hB : 0 < B) (hK : 0 ≤ K) (w : Chip.Quad J C)
    (cap : ∀ a b c d, Ordered (2*β) a → Ordered t b → Ordered β c → Ordered t d →
      ‖sample P phys β t w a b c d‖ ≤ B*K) :
    ‖((P.workExpansion hd phys β t hb ht).term w).trace / (B:ℂ)‖ ≤ volumes β t w*K := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hB.le,div_le_iff₀ hB,WorkSamples.coefficient]
  change ‖simplex _ (fun a => simplex _ (fun b => simplex _ (fun c => simplex _
    (fun d => sample P phys β t w a b c d) t) β) t) (2*β)‖ ≤ _
  let u := coeff t w.2.1
  let v := coeff β w.1.2.1
  let x := coeff t w.1.1.2.1
  have hu : 0 ≤ u := coeff_pos ht _
  have hv : 0 ≤ v := coeff_pos hb _
  have hx : 0 ≤ x := coeff_pos ht _
  refine (simplex_cap _ _ (by positivity) (show 0 ≤ x*(v*(u*(B*K))) by positivity)
    (fun a ha => simplex_cap _ _ ht (by positivity) (fun b hbj =>
      simplex_cap _ _ hb (by positivity) (fun c hc =>
        simplex_cap _ _ ht (by positivity) (fun d had => cap a b c d ha hbj hc had))))).trans_eq ?_
  dsimp [x,v,u,volumes]; ring

def weights {A : Type*} (r : A → ℝ) (w : History A) := ∏ i, r (w.2 i)
def activity {A : Type*} (r : A → ℝ) (t : ℝ) (w : History A) := coeff t w.1 * weights r w

/-- Sum over the original dependent history type, including all label words
at every order. This avoids any combinatorial hypothesis on the numerator. -/
theorem activity_sum {A : Type*} [Fintype A] (r : A → ℝ) (hr : ∀ j, 0 ≤ r j)
    {t : ℝ} (ht : 0 ≤ t) : HasSum (activity r t) (Real.exp (t*∑ j, r j)) := by
  have pos (w : History A) : 0 ≤ activity r t w :=
    mul_nonneg (coeff_pos ht _) (prod_nonneg (fun i _ => hr (w.2 i)))
  have row (n : ℕ) : (∑' w : Fin n → A, activity r t ⟨n,w⟩) = coeff (t*∑ j, r j) n := by
    rw [tsum_fintype]; simp only [activity,weights,← mul_sum,weight_sum,coeff,mul_pow]; ring
  have expSum : HasSum (coeff (t*∑ j, r j)) (Real.exp (t*∑ j, r j)) := by
    simpa only [coeff,Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ℝ (t*∑ j, r j)
  have sum : Summable (activity r t) := (summable_sigma_of_nonneg pos).mpr
    ⟨fun _ => (hasSum_fintype _).summable, by simpa only [row] using expSum.summable⟩
  apply sum.hasSum_iff.mpr
  rw [sum.tsum_sigma]; simpa only [row] using expSum.tsum_eq

private theorem pair_sum {A B : Type*} {f : A → ℝ} {g : B → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) (pf : ∀ a, 0 ≤ f a) (pg : ∀ b, 0 ≤ g b) :
    HasSum (fun p : A × B => f p.1*g p.2) (x*y) := by
  apply hf.mul hg
  apply summable_mul_of_summable_norm
  · simpa only [Real.norm_of_nonneg (pf _)] using hf.summable
  · simpa only [Real.norm_of_nonneg (pg _)] using hg.summable

private theorem weight_nonneg {A : Type*} (f : A → ℝ) (h : ∀ j, 0 ≤ f j) (v : History A) :
    0 ≤ weights f v := prod_nonneg (fun i _ => h (v.2 i))

private theorem ratePos {A : Type*} (a : A → ℝ) (ha : ∀ j, 0 ≤ a j) (z : ℝ) (hz : 0 ≤ z) (w : History A) :
    0 ≤ activity a z w := mul_nonneg (coeff_pos hz _) (weight_nonneg a ha w)

def wordWeight (r : J → ℝ) (s : C ⊕ J → ℝ) (w : Chip.Quad J C) :=
  weights r w.1.1.1 * weights s w.1.1.2 * weights r w.1.2 * weights s w.2

theorem four_sum (r : J → ℝ) (s : C ⊕ J → ℝ) (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    {β t : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ t) :
    HasSum (fun w : Chip.Quad J C => volumes β t w*wordWeight r s w)
      (Real.exp (3*β*(∑ j, r j)+2*t*(∑ j, s j))) := by
  have first := pair_sum (activity_sum r hr (show 0 ≤ 2*β by positivity)) (activity_sum s hs ht)
    (ratePos r hr _ (by positivity)) (ratePos s hs _ ht)
  have third := pair_sum first (activity_sum r hr hb)
    (fun p => mul_nonneg (ratePos r hr _ (by positivity) p.1) (ratePos s hs _ ht p.2)) (ratePos r hr _ hb)
  have allFour := pair_sum third (activity_sum s hs ht)
    (fun p => mul_nonneg (mul_nonneg (ratePos r hr _ (by positivity) p.1.1) (ratePos s hs _ ht p.1.2))
      (ratePos r hr _ hb p.2)) (ratePos s hs _ ht)
  convert allFour using 1
  · funext w; dsimp [volumes,wordWeight,activity]; ring
  · rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]; congr 1; ring

/-- In the energy basis the finite free Gibbs trace costs exactly its
partition times the product of the translated field norms. -/
theorem bath_product {T : Type*} [Fintype T] [DecidableEq T] (E : T → ℝ) (β : ℝ) (xs : List (Mat T)) :
    ‖(SpinWords.heat E β*xs.prod).trace‖ ≤ WorkNormalization.freeZ E β*(xs.map (fun x => ‖x‖)).prod := by
  have row (i : T) : ‖(SpinWords.heat E β*xs.prod) i i‖ ≤ Real.exp (-β*E i)*‖xs.prod‖ := by
    simp only [SpinWords.heat,Diagonal.realDiag,Matrix.diagonal_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (OrderedVolume.entry_le_norm _ _ _) (Real.exp_pos _).le
  have prodCap : ‖xs.prod‖ ≤ (xs.map (fun x => ‖x‖)).prod := by
    clear row
    induction xs with
    | nil => simpa using Diagonal.norm_unitary_le (G := (1:Mat T)) (by simp)
    | cons x xs ih =>
      simp only [List.prod_cons,List.map_cons]
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ => row i)).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_left prodCap (sum_nonneg (fun i _ => (Real.exp_pos _).le))

open scoped Kronecker in
omit [DecidableEq I] in
theorem separated_trace {T : Type*} [Fintype T] [DecidableEq T]
    (S : Mat I) (E : T → ℝ) (β : ℝ) (xs : List (Mat T)) :
    ‖(S ⊗ₖ (SpinWords.heat E β*xs.prod)).trace‖ ≤
      WorkNormalization.freeZ E β*(‖S.trace‖*(xs.map (fun x => ‖x‖)).prod) := by
  rw [Matrix.trace_kronecker,norm_mul]
  refine (mul_le_mul_of_nonneg_left (bath_product E β xs) (norm_nonneg _)).trans_eq ?_
  ring

/-- Class A: a product bound on ordered samples controls the actual normalized
work trace at all orders. No bound on a pre-summed numerator is an input. -/
theorem bounded_numerator (P : Chip I J C) (hd : P.driveFreeᴴ=P.driveFree) (phys : Bool)
    {β t B K : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ t) (hB : 0 < B) (hK : 0 ≤ K)
    (r : J → ℝ) (s : C ⊕ J → ℝ) (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (cap : ∀ w a b c d, Ordered (2*β) a → Ordered t b → Ordered β c → Ordered t d →
      ‖sample P phys β t w a b c d‖ ≤ B*(K*wordWeight r s w)) :
    ‖(heat P.H ((-2*β:ℝ):ℂ)*(P.X phys t)ᴴ*heat P.H (β:ℂ)*P.X phys t).trace/(B:ℂ)‖ ≤
      K*Real.exp (3*β*(∑ j, r j)+2*t*(∑ j, s j)) := by
  let p := P.workExpansion hd phys β t hb ht
  have wpos (w : Chip.Quad J C) : 0 ≤ wordWeight r s w := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (weight_nonneg r hr _) (weight_nonneg s hs _)) (weight_nonneg r hr _)) (weight_nonneg s hs _)
  have bound (w : Chip.Quad J C) : ‖(p.term w).trace/(B:ℂ)‖ ≤ K*(volumes β t w*wordWeight r s w) :=
    (history P hd phys hb ht hB (mul_nonneg hK (wpos w)) w (cap w)).trans_eq (by ring)
  have sum := (four_sum r s hr hs hb ht).mul_left K
  have major := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound sum.summable
  have traceSum := p.identity.map (Matrix.traceAddMonoidHom I ℂ)
    (by change Continuous (fun X : Mat I => ∑ i, X i i); fun_prop)
  have iden : (∑' w, (p.term w).trace/(B:ℂ)) =
      (heat P.H ((-2*β:ℝ):ℂ)*(P.X phys t)ᴴ*heat P.H (β:ℂ)*P.X phys t).trace/(B:ℂ) :=
    (traceSum.div_const (B:ℂ)).tsum_eq
  rw [← iden]
  exact (norm_tsum_le_tsum_norm major).trans ((major.tsum_le_tsum bound sum.summable).trans_eq sum.tsum_eq)

/-- The paired scalar and field counts partition the slots on each native branch. -/
theorem grade_length {A : Type*} (field : A → Bool) (w : History A) :
    (Chip.counts field w).1 + (Chip.counts field w).2 = w.1 := by
  classical
  have h := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin w.1)))
    (fun i => field (w.2 i) = false)
  simpa [Chip.counts] using h

omit [Fintype J] [Fintype C] in
theorem total_length (field : J → Bool) (w : Chip.Quad J C) :
    (Chip.workDegree field w).1 + (Chip.workDegree field w).2 =
      w.1.1.1.1+w.1.1.2.1+w.1.2.1+w.2.1 := by
  have a := grade_length field w.1.1.1
  have b := grade_length (Sum.elim (fun _ : C => false) field) w.1.1.2
  have c := grade_length field w.1.2
  have d := grade_length (Sum.elim (fun _ : C => false) field) w.2
  simp only [Chip.workDegree,Prod.fst_add,Prod.snd_add]; omega

private abbrev Short (A : Type*) (N : ℕ) := (n : Fin (N+1)) × (Fin n.val → A)
private def forget {A : Type*} {N : ℕ} (w : Short A N) : History A := ⟨w.1,w.2⟩
private def trim {A : Type*} {N : ℕ} (w : History A) (h : w.1 ≤ N) : Short A N :=
  ⟨⟨w.1,Nat.lt_succ_of_le h⟩,w.2⟩

abbrev Fiber (field : J → Bool) (k n : ℕ) := (Chip.workDegree (C := C) field) ⁻¹' {(k,n)}

instance finiteFiber (field : J → Bool) (k n : ℕ) : Finite (Fiber (C := C) field k n) := by
  let N := k+n
  let source := Fiber (C := C) field k n
  let target := ((Short J N × Short (C ⊕ J) N) × Short J N) × Short (C ⊕ J) N
  have degrees (w : source) := total_length field w.val
  have h (w : source) : Chip.workDegree field w.val=(k,n) := w.property
  let enc (w : source) : target := by
    have eq := degrees w; rw [h w] at eq; dsimp at eq
    exact (((trim w.val.1.1.1 (by dsimp [N]; omega),trim w.val.1.1.2 (by dsimp [N]; omega)),
      trim w.val.1.2 (by dsimp [N]; omega)),trim w.val.2 (by dsimp [N]; omega))
  let dec (v : target) : Chip.Quad J C := (((forget v.1.1.1,forget v.1.1.2),forget v.1.2),forget v.2)
  exact Finite.of_injective enc (fun a b eq => Subtype.ext (congrArg dec eq))

/-- A word-dependent Wick bound can be integrated first and summed over the
actual finite degree fiber. It need not factor across the four branches. -/
theorem fiber_bound (P : Chip I J C) (hd : P.driveFreeᴴ=P.driveFree) (phys : Bool)
    {β t B : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ t) (hB : 0 < B) (field : J → Bool) (k n : ℕ)
    (K : Fiber (C := C) field k n → ℝ) (pos : ∀ w, 0 ≤ K w)
    (cap : ∀ w a b c d, Ordered (2*β) a → Ordered t b → Ordered β c → Ordered t d →
      ‖sample P phys β t w.val a b c d‖ ≤ B*K w) :
    ‖(P.workExpansion hd phys β t hb ht).byOrder (Chip.workDegree field) B k n‖ ≤
      ∑' w : Fiber (C := C) field k n, volumes β t w.val * K w := by
  classical
  letI := Fintype.ofFinite (Fiber (C := C) field k n)
  unfold Expansion.byOrder
  rw [tsum_fintype,tsum_fintype]
  exact (norm_sum_le ..).trans (sum_le_sum (fun w _ => history P hd phys hb ht hB (pos w) w.val (cap w)))

/-- The actual finite-box Petz work for class A, using the same trial
denominator as the sampled numerator. -/
theorem bounded_petz {T : Type*} [Fintype T] [Nonempty T]
    (P : Chip I J C) (hH : P.H.IsHermitian) (hd : P.driveFreeᴴ=P.driveFree)
    (hh : (P.H+P.control)ᴴ=P.H+P.control) (phys : Bool)
    {β t K δ : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ t) (hK : 0 ≤ K) (trial : T ↪ I) (E : T → ℝ)
    (cost : β*(∑ b, WorkNormalization.prob E β b*((P.H (trial b) (trial b)).re-E b)) ≤ δ)
    (r : J → ℝ) (s : C ⊕ J → ℝ) (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (cap : ∀ w a b c d, Ordered (2*β) a → Ordered t b → Ordered β c → Ordered t d →
      ‖sample P phys β t w a b c d‖ ≤ WorkNormalization.freeZ E β*(K*wordWeight r s w)) :
    let Z := (heat P.H (-(β:ℂ))).trace.re
    Thermal.expect ((push (P.X phys t) (Gibbs.equilibrium P.H β Z))^2) (Gibbs.equilibrium P.H β Z)⁻¹ ≤
      K*Real.exp (3*β*(∑ j, r j)+2*t*(∑ j, s j)+δ) := by
  let B := WorkNormalization.freeZ E β
  let Z := (heat P.H (-(β:ℂ))).trace.re
  have bp : 0 < B := WorkNormalization.free_pos E β
  have den : Real.exp (-δ) ≤ Z/B :=
    (Real.exp_le_exp.mpr (by linarith)).trans (WorkNormalization.thermal_trial P.H hH trial E β)
  have rp := (Real.exp_pos _).trans_le den
  have zp : 0 < Z := (div_pos_iff_of_pos_right bp).mp rp
  dsimp only
  rw [P.petz_work hd hh phys β t hb ht bp zp (fun _ => false),P.work_series]
  have num := bounded_numerator P hd phys hb ht bp hK r s hr hs cap
  apply ((div_le_div_of_nonneg_right (Complex.re_le_norm _) rp.le).trans
    ((div_le_div_of_nonneg_right num rp.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hK (Real.exp_pos _).le) (Real.exp_pos _) den))).trans_eq
  simp only [Real.exp_neg, div_inv_eq_mul, Real.exp_add, mul_assoc]

/-- Gaussian class: only the sampled bound and a finite weighted count at each
grade are required. The full Wick weight may depend on all four words. -/
theorem gaussian_from_fibers {A F T : Type*} [Fintype A] [Fintype F] [Fintype T] [Nonempty T]
    (P : Chip I (A ⊕ F) C) (u : PhysicalMoments.Params) (hH : P.H.IsHermitian)
    (hd : P.driveFreeᴴ=P.driveFree) (hh : (P.H+P.control)ᴴ=P.H+P.control)
    (phys : Bool) {t : ℝ} (hb : 0 ≤ u.β) (ht : 0 ≤ t) (trial : T ↪ I) (E : T → ℝ)
    (cost : u.β*(∑ b, WorkNormalization.prob E u.β b*((P.H (trial b) (trial b)).re-E b)) ≤
      u.M*(u.β*u.ε+u.Lb))
    (K : Chip.Quad (A ⊕ F) C → ℝ) (hK : ∀ w, 0 ≤ K w)
    (sampled : ∀ w a b c d, Ordered (2*u.β) a → Ordered t b → Ordered u.β c → Ordered t d →
      ‖sample P phys u.β t w a b c d‖ ≤ WorkNormalization.freeZ E u.β*K w)
    (count : ∀ k n, (∑' w : Fiber (C := C) (ProtocolMoments.isField (A := A) (F := F)) k n,
      volumes u.β t w.val*K w.val) ≤ (2:ℝ)^u.M*
      envelope u.M u.v₂ (u.M*u.A*(u.L*u.ε+2*u.q*u.τ)) (u.g*u.A*u.L) 0 k n) :
    let Z := ProtocolMoments.partition P u.β
    Thermal.expect ((push (P.X phys t) (Gibbs.equilibrium P.H u.β Z))^2) (Gibbs.equilibrium P.H u.β Z)⁻¹
      ≤ Real.exp (u.M*u.w) := by
  apply WorkNormalization.pulse P u hH hd hh phys hb ht trial E cost
  intro k n
  exact (fiber_bound P hd phys hb ht (WorkNormalization.free_pos E _) _ k n
    (fun w => K w.val) (fun w => hK w.val) (fun w => sampled w.val)).trans (count k n)

end
end MemoryProofs.NativeWorkSum

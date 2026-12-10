import MemoryProofs.GaussianVectors

namespace MemoryProofs.VectorBranch
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.GaussianVectors MemoryProofs.EntireWeights
open MemoryProofs.ContourBranch MemoryProofs.MomentEstimates MemoryProofs.OrderedIntegrals
open scoped Matrix.L2OpNorm Topology BigOperators
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable {P : Type} [TopologicalSpace P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev Model (P S J E : Type*) := P → Mat S → RWord J → E

structure Regular (F : Model P S J E) : Prop where
  bound : ∀ a : ℝ, 0<a → ∃ C : ℝ, 0≤C ∧ ∀ p X w, ‖F p X w‖≤‖X‖*C*weight a w.length
  varies : ∀ (Q : Type) [TopologicalSpace Q] (p : C(Q,P)) (X : C(Q,Mat S)) (w : List (J×C(Q,ℝ))),
    Continuous (fun x => F (p x) (X x) (times w x))

def pull {Q R : Type} [TopologicalSpace Q] [TopologicalSpace R] (w : List (J×C(Q,ℝ))) (f : C(R,Q)) :
    List (J×C(R,ℝ)) := w.map fun z => (z.1,z.2.comp f)

omit [Fintype J] [DecidableEq J] in
theorem pull_at {Q R : Type} [TopologicalSpace Q] [TopologicalSpace R] (w : List (J×C(Q,ℝ))) (f : C(R,Q)) (r : R) :
    times (pull w f) r=times w (f r) := by simp [times,pull,List.map_map,Function.comp_def]

structure Driver (P S J : Type*) [TopologicalSpace P] [Fintype S] [DecidableEq S] where
  branch : P → Branch S J
  duration : ∀ p, (branch p).duration=1
  spin : ∀ j, Continuous (fun x : P×ℝ => (branch x.1).spin j x.2)
  time : Continuous (fun x : P×ℝ => ((branch x.1).time x.2).im)
  cap : ∃ g : ℝ, 0≤g ∧ ∀ p j t, t∈Set.Icc (0:ℝ) 1 → ‖(branch p).spin j t‖≤g

variable (D : Driver P S J) (F : Model P S J E)

def extra (p : P) {n : ℕ} (l : Fin n → J) (s : Fin n → ℝ) : RWord J :=
  List.ofFn fun i => (l i,((D.branch p).time (s i)).im)

def integrand (p : P) (X : Mat S) (w : RWord J) {n : ℕ} (l : Fin n → J) (s : Fin n → ℝ) :=
  F p (X*spins (D.branch p) l s) (w++extra D p l s)

def grade (p : P) (X : Mat S) (w : RWord J) (n : ℕ) :=
  ∑ l : Fin n → J, VectorSimplex.value n (integrand D F p X w l) 1
def act : Model P S J E := fun p X w => ∑' n, grade D F p X w n

omit [Fintype J] [DecidableEq J] [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_sample (h : Regular F) {Q : Type} [TopologicalSpace Q] (p : C(Q,P)) (X : C(Q,Mat S))
    (w : List (J×C(Q,ℝ))) {n : ℕ} (l : Fin n → J) :
    Continuous fun q : Q×(Fin n → ℝ) => integrand D F (p q.1) (X q.1) (times w q.1) l q.2 := by
  let R := Q×(Fin n → ℝ)
  let pr : C(R,Q) := ⟨Prod.fst,continuous_fst⟩
  let coord (i : Fin n) : C(R,P×ℝ) := ⟨fun q => (p q.1,q.2 i),(p.continuous.comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)⟩
  let signal : List (J×C(R,ℝ)) := List.ofFn fun i => (l i,⟨_,D.time.comp (coord i).continuous⟩)
  have eqw (q : R) : times (pull w pr++signal) q=times w q.1++extra D (p q.1) l q.2 := by
    simp only [times,List.map_append]; rw [show (pull w pr).map _=times w (pr q) from pull_at w pr q]
    simp [signal,extra,List.map_ofFn,Function.comp_def,pr,coord,times]
  let A (i : Fin n) (q : R) := (D.branch (p q.1)).spin (l i) (q.2 i)
  have cs : Continuous (fun q : R => spins (D.branch (p q.1)) l q.2) :=
    ReverseGibbs.finite_product n A (fun i => (D.spin (l i)).comp (coord i).continuous)
  let Y : C(R,Mat S) := ⟨_,(X.continuous.comp continuous_fst).mul cs⟩
  have hh := h.varies R (p.comp pr) Y (pull w pr++signal)
  simpa only [eqw,Y,pr,ContinuousMap.comp_apply,ContinuousMap.coe_mk,integrand] using hh

omit [DecidableEq J] [CompleteSpace E] in
theorem grade_cont (h : Regular F) {Q : Type} [TopologicalSpace Q] (p : C(Q,P)) (X : C(Q,Mat S))
    (w : List (J×C(Q,ℝ))) (n : ℕ) : Continuous fun q => grade D F (p q) (X q) (times w q) n :=
  continuous_finset_sum _ fun l _ => VectorSimplex.continuous n _ _ (continuous_sample D F h p X w l) continuous_const

omit [Fintype J] [DecidableEq J] [NormedSpace ℝ E] [CompleteSpace E] in
theorem constant_sample (h : Regular F) (p : P) (X : Mat S) (w : RWord J) {n : ℕ} (l : Fin n → J) :
    Continuous (integrand D F p X w l) := by
  let v : List (J×C(Unit,ℝ)) := w.map fun x => (x.1,ContinuousMap.const _ x.2)
  have cv : times v ()=w := by simp [v,times,List.map_map,Function.comp_def]
  have c := (continuous_sample D F h (ContinuousMap.const Unit p) (ContinuousMap.const Unit X) v l).comp (continuous_const (y := () ) |>.prodMk continuous_id)
  simpa only [Function.comp_def,ContinuousMap.const_apply,cv] using c

omit [DecidableEq J] [CompleteSpace E] in
theorem grades (h : Regular F) {a : ℝ} (ha : 0<a) : ∃ C : ℝ, 0≤C ∧ ∀ p X w n,
    ‖grade D F p X w n‖≤(‖X‖*C*weight a w.length)*(1/2:ℝ)^n := by
  obtain ⟨g,hg,cap⟩ := D.cap
  let B := (Fintype.card J:ℝ)*g
  have hB : 0≤B := mul_nonneg (Nat.cast_nonneg _) hg
  obtain ⟨u,hu,small,geo⟩ := radius ha hB
  obtain ⟨C,hC,hF⟩ := h.bound u hu
  refine ⟨C,hC,?_⟩; intro p X w n
  have s (l : Fin n → J) (v : Fin n → ℝ) (ord : Ordered 1 v) :
      ‖integrand D F p X w l v‖≤(‖X‖*C*g^n)*weight u (w.length+n) := by
    have sp := spin_bound (D.branch p) hg (fun j t ht => cap p j t (by simpa [D.duration] using ht)) n l v (by simpa [D.duration] using ord.2)
    have hh := hF p (X*spins (D.branch p) l v) (w++extra D p l v)
    simp only [List.length_append,extra,List.length_ofFn] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left sp (norm_nonneg X))) hC) (nonneg hu.le _)).trans_eq (by ring))
  apply (norm_sum_le _ _).trans ((sum_le_sum (fun l _ => VectorSimplex.bound n _ (by norm_num : (0:ℝ)≤1) (constant_sample D F h p X w l) (s l))).trans ?_)
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  calc _ = (‖X‖*C)*(coeff B n*weight u (w.length+n)) := by simp [B,coeff,mul_pow]; ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left (EntireWeights.branch hu.le hB small geo w.length n) (by positivity)).trans_eq (by ring)

omit [DecidableEq J] in
theorem sums (h : Regular F) (p : P) (X : Mat S) (w : RWord J) : Summable (grade D F p X w) := by
  obtain ⟨C,_,cap⟩ := grades D F h (by norm_num : (0:ℝ)<1)
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (cap p X w) (geometric.mul_left _).summable).of_norm

omit [DecidableEq J] in
theorem regular (h : Regular F) : Regular (act D F) := by
  constructor
  · intro a ha; obtain ⟨C,hC,cap⟩ := grades D F h ha
    refine ⟨C*2,by positivity,?_⟩; intro p X w
    have g := geometric.mul_left (‖X‖*C*weight a w.length)
    have su := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (cap p X w) g.summable
    exact (norm_tsum_le_tsum_norm su).trans ((su.tsum_le_tsum (cap p X w) g.summable).trans_eq (g.tsum_eq.trans (by ring)))
  · intro Q _ p X w; apply continuous_iff_continuousAt.mpr; intro x
    obtain ⟨C,hC,cap⟩ := grades D F h (by norm_num : (0:ℝ)<1)
    have g := geometric.mul_left ((‖X x‖+1)*C*weight 1 w.length)
    apply tendsto_tsum_of_dominated_convergence g.summable (fun n => (grade_cont D F h p X w n).continuousAt)
    have ev := X.continuous.norm.continuousAt (x := x) |>.tendsto
    filter_upwards [ev.eventually (gt_mem_nhds (lt_add_one ‖X x‖))] with y hy n
    have hh := cap (p y) (X y) (times w y) n
    simp only [times,List.length_map] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy.le hC)
      (nonneg (by norm_num : (0:ℝ)≤1) _)) (pow_nonneg (by norm_num) _))

end
end MemoryProofs.VectorBranch

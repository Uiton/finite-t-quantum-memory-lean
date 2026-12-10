import MemoryProofs.ContourBranch

namespace MemoryProofs.BranchLimit
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.ContourBranch
open MemoryProofs.EntireWeights MemoryProofs.MomentEstimates MemoryProofs.OrderedIntegrals
open scoped Matrix.L2OpNorm BigOperators Topology Kronecker
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
variable (μ : J → Measure ℝ) (β : ℝ)
variable {D D' : Word J → Prop} {R : Family S J} {v : Value S J}

theorem fixed (h : Tracks μ β D R v) (Y : Mat S) (u : Word J)
    (fits : ∀ w, D' w → D (w++u)) :
    Tracks μ β D' (fun d => (Y ⊗ₖ PhysicalBank.product μ β d.1 (d.2+1) u)*R d)
      (fun X w => v (X*Y) (w++u)) := by
  constructor
  · intro a ha
    obtain ⟨C,hC,cap⟩ := h.bound (a/2) (by positivity)
    refine ⟨‖Y‖*C*weight a u.length,mul_nonneg (mul_nonneg (norm_nonneg Y) hC) (nonneg ha.le u.length),?_⟩
    intro d X w hw; rw [ThermalTests.insert]
    have b := cap d (X*Y) (w++u) (fits w hw)
    rw [List.length_append] at b
    have e := EntireWeights.add (show 0≤a/2 by positivity) w.length u.length
    rw [show 2*(a/2)=a from by ring] at e
    exact b.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (norm_mul_le X Y) hC) e
      (nonneg (by positivity) _) (by positivity)).trans_eq (by ring))
  · intro X w hw; simp_rw [ThermalTests.insert]; exact h.converges _ _ (fits w hw)

variable (b : Branch S J)
omit [DecidableEq J] in
theorem spin_cap : ∃ g : ℝ, 0≤g ∧ ∀ j t, t∈Set.Icc 0 b.duration → ‖b.spin j t‖≤g := by
  choose u hu hmax using fun j => isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr b.duration_nonneg) (b.spin_cont j).norm.continuousOn
  refine ⟨∑ j, ‖b.spin j (u j)‖,sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro j t ht; exact (hmax j ht).trans (single_le_sum (fun i _ => norm_nonneg (b.spin i (u i))) (mem_univ j))

private def grade (d : Cut) (R : Family S J) (X : Mat S) (w : Word J) (n : ℕ) :=
  ∑ l : Fin n → J, simplex n (fun s => evalBox μ β d (X*spins b l s) (w++fields b l s) (R d)) b.duration

/-- One physical Dyson branch can precede any already controlled contour.
The proof sums over labels and all Dyson orders before removing either cutoff. -/
theorem branch (h : Tracks μ β D R v)
    (fits : ∀ w, D' w → ∀ n (l : Fin n → J) s, Ordered b.duration s → D (w++fields b l s)) :
    Tracks μ β D' (fun d => dyson b μ β d*R d) (integrate b v) := by
  obtain ⟨g,hg,hspin⟩ := spin_cap b
  let B := (Fintype.card J:ℝ)*g*b.duration
  have hB : 0≤B := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hg) b.duration_nonneg
  have sample_bound {u C : ℝ} (hu : 0<u) (hc : 0≤C)
      (cap : ∀ d X w, D w → ‖evalBox μ β d X w (R d)‖≤‖X‖*C*weight u w.length)
      (d : Cut) (X : Mat S) (w : Word J) (hw : D' w) (n : ℕ) (l : Fin n → J) (s : Fin n → ℝ) (ord : Ordered b.duration s) :
      ‖evalBox μ β d (X*spins b l s) (w++fields b l s) (R d)‖ ≤ (‖X‖*C*g^n)*weight u (w.length+n) := by
    have p := cap d (X*spins b l s) _ (fits w hw n l s ord)
    simp only [List.length_append,fields,List.length_ofFn] at p
    have sp := (norm_mul_le X _).trans (mul_le_mul_of_nonneg_left (spin_bound b hg hspin n l s ord.2) (norm_nonneg X))
    exact p.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sp hc) (nonneg hu.le _)).trans_eq (by ring))
  have grades (a : ℝ) (ha : 0<a) : ∃ C : ℝ, 0≤C ∧ ∀ d X w, D' w → ∀ n,
      ‖grade μ β b d R X w n‖ ≤ (‖X‖*C*weight a w.length)*(1/2:ℝ)^n := by
    obtain ⟨u,hu,small,geo⟩ := radius ha hB
    obtain ⟨C,hC,cap⟩ := h.bound u hu
    refine ⟨C,hC,?_⟩
    intro d X w hw n
    have s (l : Fin n → J) := ReverseGibbs.simplex_bound n _ b.duration_nonneg (continuous_sample b μ β d X w R n l)
      (sample_bound hu hC cap d X w hw n l)
    apply (norm_sum_le _ _).trans ((sum_le_sum (fun l _ => s l)).trans ?_)
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    calc _ = (‖X‖*C)*(coeff B n*weight u (w.length+n)) := by simp [B,coeff,mul_pow]; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left (EntireWeights.branch hu.le hB small geo w.length n) (by positivity)).trans_eq (by ring)
  constructor
  · intro a ha; obtain ⟨C,hC,cap⟩ := grades a ha
    refine ⟨C*2,by positivity,?_⟩; intro d X w hw
    rw [exact_series]
    let A := ‖X‖*C*weight a w.length
    have geo := geometric.mul_left A
    have s := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (cap d X w hw) geo.summable
    exact (norm_tsum_le_tsum_norm s).trans ((s.tsum_le_tsum (cap d X w hw) geo.summable).trans_eq (geo.tsum_eq.trans (by dsimp [A]; ring)))
  · intro X w hw
    simp_rw [exact_series]
    apply tendsto_iff_seq_tendsto.mpr; intro seq hseq
    obtain ⟨C,hC,cap⟩ := grades 1 (by norm_num)
    apply tendsto_tsum_of_dominated_convergence (geometric.mul_left (‖X‖*C*weight 1 w.length)).summable
    · intro n; apply tendsto_finset_sum; intro l _
      obtain ⟨A,hA,bound⟩ := h.bound 1 (by norm_num)
      apply OrderedIntegrals.limit n _ _ b.duration_nonneg
        (mul_nonneg (show 0≤‖X‖*A*g^n by positivity) (nonneg (by norm_num : (0:ℝ)≤1) (w.length+n)))
        (fun i => continuous_sample b μ β (seq i) X w R n l)
      · intro i s ord; exact sample_bound (by norm_num) hA bound (seq i) X w hw n l s ord
      · intro s ord; exact (h.converges _ _ (fits w hw n l s ord)).comp hseq
    · exact Eventually.of_forall (fun i n => cap (seq i) X w hw n)

end
end MemoryProofs.BranchLimit

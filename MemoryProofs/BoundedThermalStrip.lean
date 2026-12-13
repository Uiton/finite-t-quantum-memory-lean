import MemoryProofs.ThermalHolder
import MemoryProofs.NativeStripSpin

namespace MemoryProofs.BoundedThermalStrip
open Matrix Finset MemoryProofs.Thermal MemoryProofs.ThermalHolder MemoryProofs.SpinWords
open MemoryProofs.NativeStripSpin MemoryProofs.OrderedIntegrals
open scoped Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 360000
variable {I : Type*} [Fintype I] [DecidableEq I]

private def adj (v : ℝ × Mat I) := (v.1,v.2ᴴ)

omit [Fintype I] in
private theorem heat_adj (e : I → ℝ) (t : ℝ) : (heat e t)ᴴ=heat e t := by
  ext i j
  by_cases h : i=j
  · subst j; simp only [heat,Diagonal.realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq,
      Complex.star_def,Complex.conj_ofReal]
  · simp [heat,Diagonal.realDiag,Matrix.diagonal_apply,Matrix.conjTranspose_apply,h,Ne.symm h]

private theorem adj_history (e : I → ℝ) (l : List (ℝ × Mat I)) (Q : Mat I) :
    (history e l Q)ᴴ = Qᴴ * word e (l.map adj) := by
  induction l generalizing Q with
  | nil => simp [history,word]
  | cons a l ih =>
    obtain ⟨t,X⟩ := a
    rw [history,ih]
    simp only [Matrix.conjTranspose_mul,heat_adj,word,List.map_cons,List.prod_cons,adj,
      Matrix.mul_assoc]

/-- Thermal trace of the two joined forward strips. The two insertion
lists have independent clocks, and the join carries the identity. -/
theorem joined (e : I → ℝ) (l r : List (ℝ × Mat I)) (Q : Mat I)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hl : ∀ v ∈ l, 0 ≤ v.1) (hr : ∀ v ∈ r, 0 ≤ v.1) :
    ‖(heat e t * history e l 1 * (heat e s * history e r Q)).trace‖ ≤
      partition e (((l.map Prod.fst).sum+t)+((r.map Prod.fst).sum+s)) *
        ‖Q‖ * cost l * cost r := by
  let w := r.map adj ++ (s,(1:Mat I))::l.map adj
  have hw : ∀ v ∈ w, 0 ≤ v.1 := by
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact hr a ha
    · rcases List.mem_cons.mp h with h|h
      · exact h.symm ▸ hs
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
        exact hl a ha
  have eq : t+(w.map Prod.fst).sum=((l.map Prod.fst).sum+t)+((r.map Prod.fst).sum+s) := by
    simp only [w,List.map_append,List.map_map,List.map_cons,List.sum_append,List.sum_cons,
      show Prod.fst ∘ (adj (I := I)) = Prod.fst from rfl]
    ring
  have costeq : cost w = cost r * (‖(1:Mat I)‖ * cost l) := by
    simp [w,cost,Function.comp_def,adj,Matrix.l2_opNorm_conjTranspose]
  have b := thermal_holder e t Qᴴ 1 w ht hw
  rw [Matrix.mul_one,eq,costeq,Matrix.l2_opNorm_conjTranspose] at b
  have unit : ‖(1:Mat I)‖ ≤ 1 := Diagonal.norm_unitary_le (by simp)
  have pc (a : List (ℝ × Mat I)) : 0 ≤ cost a := by
    induction a with
    | nil => simp [cost]
    | cons x xs ih => exact mul_nonneg (norm_nonneg _) ih
  have pz (u : ℝ) : 0 ≤ partition e u := sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have z := pz (((l.map Prod.fst).sum+t)+((r.map Prod.fst).sum+s))
  have cl := pc l
  have cr := pc r
  rw [← norm_star,← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul,adj_history,heat_adj,Matrix.conjTranspose_one,Matrix.one_mul]
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ (heat e t)]
  have ww : word e w=word e (r.map adj)*(heat e s*word e (l.map adj)) := by
    simp [w,word]
  rw [ww] at b
  simp only [Matrix.mul_assoc] at b ⊢
  apply b.trans
  exact (mul_le_of_le_one_right (by positivity) unit).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left cl unit) cr) (mul_nonneg z (norm_nonneg _))).trans_eq (by ring))

open MemoryProofs.NativeStripSamples
/-- Ordered Dyson samples, with the actual free heat operators at both
strip lengths. No norm bound on any imaginary-time conjugation enters. -/
theorem ordered_sample {J K : Type*} (e : I → ℝ) (L : J → Mat I) (R : K → Mat I)
    {n m : ℕ} (v : Fin n → J) (w : Fin m → K) (a : Fin n → ℝ) (b : Fin m → ℝ)
    {β T : ℝ} (ht : 0 ≤ T) (hb : T ≤ β) (ha : Ordered (β-T) a) (hc : Ordered T b)
    (Q : Mat I) :
    let H := Diagonal.realDiag e
    ‖(ForwardSamples.drift H (β-T) * spinWord H L ⟨n,v⟩ a *
        (ForwardSamples.drift H T * spinWord H R ⟨m,w⟩ b * Q)).trace‖ ≤
      partition e β * ‖Q‖ * (∏ i, ‖L (v i)‖) * (∏ i, ‖R (w i)‖) := by
  dsimp only
  obtain ⟨_,hl,lt,lmem,lc⟩ := gap_data L n v a (sub_nonneg.mpr hb) ha
  obtain ⟨_,hr,rt,rmem,rc⟩ := gap_data R m w b ht hc
  have l := short_heat_gaps e L 1 n v a (β-T)
  rw [Matrix.mul_one] at l
  rw [l,short_heat_gaps]
  have cap := joined e _ _ Q hl hr (fun i hi => (lmem i hi).1) (fun i hi => (rmem i hi).1)
  rw [lt,rt,sub_add_cancel,cost,cost,lc,rc] at cap
  exact cap

/-- Class A pinned field at a real clock time. For p=0 and p=8 the
same partition cancels. Each bare field letter pays at most M. -/
theorem pinned_sample [Nonempty I] {J K : Type*} (e : I → ℝ)
    (L : J → Mat I) (R : K → Mat I)
    {n m : ℕ} (v : Fin n → J) (w : Fin m → K) (a : Fin n → ℝ) (b : Fin m → ℝ)
    {β T : ℝ} (ht : 0 ≤ T) (hb : T ≤ β) (ha : Ordered (β-T) a) (hc : Ordered T b)
    (B : Mat I) (p : ℕ) (u : ℝ) {M : ℝ}
    (hB : ‖B‖ ≤ M) (hl : ∀ i, ‖L (v i)‖ ≤ M) (hr : ∀ i, ‖R (w i)‖ ≤ M) :
    let H := Diagonal.realDiag e
    let U := Gibbs.evolution H u
    ‖(ForwardSamples.drift H (β-T) * spinWord H L ⟨n,v⟩ a *
        (ForwardSamples.drift H T * spinWord H R ⟨m,w⟩ b * (Uᴴ*B*U)^p)).trace‖ /
        partition e β ≤ M^p * M^(n+m) := by
  intro H U
  have herm : Hᴴ=H := by
    ext i j
    by_cases h : i=j
    · subst j; simp [H,Diagonal.realDiag]
    · simp [H,Diagonal.realDiag,Matrix.diagonal_apply,Matrix.conjTranspose_apply,h,Ne.symm h]
  have one : U*Uᴴ=1 := Gibbs.evolution_unitary H herm u
  have hm := (norm_nonneg _).trans hB
  have normU : ‖Uᴴ*B*U‖ ≤ M := by
    rw [Sylvester.right_norm one,Sylvester.left_norm (by simpa using one)]
    exact hB
  have pin : ‖(Uᴴ*B*U)^p‖ ≤ M^p := by
    induction p with
    | zero => rw [pow_zero,pow_zero]; exact Diagonal.norm_unitary_le (by simp)
    | succ p ih =>
      rw [pow_succ,pow_succ]
      exact (Matrix.l2_opNorm_mul ..).trans (mul_le_mul ih normU (norm_nonneg _) (by positivity))
  have pz := partition_pos e β
  have letters {k : ℕ} (f : Fin k → Mat I) (h : ∀ i, ‖f i‖ ≤ M) :
      (∏ i, ‖f i‖) ≤ M^k := by
    simpa using prod_le_prod (s := univ) (fun i _ => norm_nonneg (f i)) (fun i _ => h i)
  rw [div_le_iff₀ pz,pow_add,mul_comm _ (partition e β),← mul_assoc (partition e β),← mul_assoc (partition e β * M^p)]
  apply (ordered_sample e L R v w a b ht hb ha hc ((Uᴴ*B*U)^p)).trans
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left pin pz.le)
    (letters (L ∘ v) hl) (by positivity) (by positivity)) (letters (R ∘ w) hr)
    (by positivity) (by positivity)

end
end MemoryProofs.BoundedThermalStrip

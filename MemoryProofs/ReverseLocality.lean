import MemoryProofs.ReverseSpin

namespace MemoryProofs.ReverseLocality
open Finset Matrix MemoryProofs.Thermal MemoryProofs.Dyson MemoryProofs.ReverseSpin
open scoped Matrix.L2OpNorm BigOperators ComplexOrder
noncomputable section
variable {S L : Type*} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
local instance : NormedAlgebra ℝ (Mat S) := NormedAlgebra.restrictScalars ℝ ℂ (Mat S)

private theorem prop_sum (P Q : Mat S) (comm : Commute P Q) (t : ℝ) :
    Dyson.prop (P+Q) t=Dyson.prop P t*Dyson.prop Q t := by
  unfold Dyson.prop; rw [smul_add,NormedSpace.exp_add_of_commute ((comm.smul_left t).smul_right t)]

theorem remove_remote (N F A : Mat S) (compatible : Commute N F) (remote : Commute F A) (t : ℝ) :
    letter (N+F) A t=letter N A t := by
  have c : Commute (Dyson.prop (-F) t) A := ((remote.neg_left.smul_left t).exp_left ℝ)
  have unit : Dyson.prop (-F) t*Dyson.prop F t=1 := by simpa only [neg_neg] using cancel_prop (-F) t
  unfold letter
  rw [neg_add,prop_sum (-N) (-F) (compatible.neg_left.neg_right),add_comm N F,prop_sum F N compatible.symm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Dyson.prop (-F) t) A,c.eq,Matrix.mul_assoc A,← Matrix.mul_assoc (Dyson.prop (-F) t) (Dyson.prop F t),unit,Matrix.one_mul]

theorem single (N F A : Mat S) (positive : N.PosSemidef) (compatible : Commute N F) (remote : Commute F A)
    {q β t : ℝ} (normN : ‖N‖≤q) (time : t∈Set.Icc 0 β) :
    ‖letter (N+F) A t‖≤Real.exp (β*q)*‖A‖ := by
  have pos := segment_bound (0:Mat S) N (d := q) time.1 (fun s _ => by simpa [letter,Dyson.prop] using normN)
  have heatplus : ‖Dyson.prop N t‖≤Real.exp (q*t) := by simpa [ReverseSpin.segment,Dyson.prop] using pos
  have heatminus : ‖Dyson.prop (-N) t‖≤1 := (neg_heat N t) ▸ CheckGate.negative_exp_contraction positive time.1
  rw [remove_remote N F A compatible remote,letter]
  have step : ‖Dyson.prop (-N) t*A‖≤‖A‖ := (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) heatminus)
  have order : Real.exp (q*t)≤Real.exp (β*q) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left time.2 ((norm_nonneg N).trans normN)])
  exact (norm_mul_le ..).trans ((mul_le_mul step (heatplus.trans order) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm ..))

omit [DecidableEq S] [Fintype L] in
theorem sum_positive (checks : L → Mat S) (pos : ∀ j, (checks j).PosSemidef) (s : Finset L) :
    (∑ j ∈ s, checks j).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Matrix.PosSemidef.zero (n := S) (R := ℂ))
  | @insert j s ne ih => rw [sum_insert ne]; exact (pos j).add ih

/-- The incident set may contain extra checks. All checks off it commute with
the insertion; dependence on the chip volume drops out of the exponent. -/
theorem checks (P : L → Mat S) (pos : ∀ j, (P j).PosSemidef) (unit : ∀ j, ‖P j‖≤1)
    (comm : ∀ i j, Commute (P i) (P j)) (A : Mat S) (incident : Finset L)
    (remote : ∀ j, j∉incident → Commute (P j) A) {q β t : ℝ}
    (width : (incident.card:ℝ)≤q) (time : t∈Set.Icc 0 β) :
    ‖letter (∑ j, P j) A t‖≤Real.exp (β*q)*‖A‖ := by
  let other := univ \ incident
  let N := ∑ j ∈ incident, P j
  let F := ∑ j ∈ other, P j
  have split : N+F=∑ j, P j := by
    rw [add_comm]; exact sum_sdiff (subset_univ incident)
  have c : Commute N F := Commute.sum_left _ _ _ (fun i _ => Commute.sum_right _ _ _ (fun j _ => comm i j))
  have r : Commute F A := Commute.sum_left _ _ _ (fun j hj => remote j (mem_sdiff.mp hj).2)
  have n : ‖N‖≤q := (norm_sum_le _ _).trans ((sum_le_sum (fun j (_ : j∈incident) => unit j)).trans (by simpa using width))
  rw [← split]; exact single N F A (sum_positive P pos incident) c r n time

omit [DecidableEq L] in
theorem summed_drift (H : Mat S) (V : L → Mat S) {δ t : ℝ} (each : ∀ j, ‖letter H (V j) t‖≤δ) :
    ‖letter H (∑ j, V j) t‖≤Fintype.card L*δ := by
  simp only [letter,Matrix.mul_sum,Matrix.sum_mul] at each ⊢
  exact (norm_sum_le ..).trans ((sum_le_sum (fun j _ => each j)).trans_eq (by simp))

end
end MemoryProofs.ReverseLocality

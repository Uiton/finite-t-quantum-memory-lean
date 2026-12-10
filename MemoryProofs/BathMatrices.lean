import MemoryProofs.BoxOscillator
import MemoryProofs.ModeTensor
import MemoryProofs.TensorReservoir

namespace MemoryProofs.BathMatrices
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.Modes MemoryProofs.GridBath
open MemoryProofs.NumberCore MemoryProofs.CutoffLimit MemoryProofs.ReservoirSeries
open MemoryProofs.TensorReservoir MemoryProofs.LabelledDyson MemoryProofs.BranchExpansion
open scoped Matrix.L2OpNorm BigOperators Topology
noncomputable section
variable {J A : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] in
theorem list_product (k : ℕ) (s : J → A → Field) (u : List (J×A)) (j : J) :
    ((letters u j).map (fun p => BoxOscillator.field k (s j p.2))).prod =
      BoxOscillator.product k (letters u j).length (fun i => s j ((letters u j).get i).2) := by
  unfold BoxOscillator.product
  rw [show (List.ofFn (fun i : Fin (letters u j).length => BoxOscillator.field k (s j ((letters u j).get i).2))) =
    (letters u j).map (fun p => BoxOscillator.field k (s j p.2)) from by
      change List.ofFn ((fun p : J×A => BoxOscillator.field k (s j p.2)) ∘ (letters u j).get)=_
      rw [← List.map_ofFn,List.ofFn_get]]

def weight (r : J → ℝ) (k : ℕ) := ModeTensor.tensor (fun j => BoxOscillator.weight (r j) k)
def sumField (s : J → A → Field) (k : ℕ) (a : A) :=
  ∑ j, ModeTensor.localOp j (BoxOscillator.field k (s j a))
def word (s : J → A → Field) (k n : ℕ) (w : Fin n → A) := (List.ofFn (fun i => sumField s k (w i))).prod

theorem centered (s : J → A → Field) (k : ℕ) (a : A) (x : J → Fin k) : sumField s k a x x=0 := by
  simp [sumField,Matrix.sum_apply,ModeTensor.diag_local]

theorem assigned_trace (r : J → ℝ) (s : J → A → Field) (k : ℕ) (u : List (J×A)) :
    (weight r k * ModeTensor.word (fun j a => BoxOscillator.field k (s j a)) u).trace =
      ∏ j, ∑' i : ℕ, (r j:ℂ)^i*NumberCutoff.compressed k (letters u j).length
        (fun t => s j ((letters u j).get t).2) i i := by
  unfold weight
  rw [ModeTensor.weighted]
  simp_rw [list_product,BoxOscillator.trace_paths]

theorem total_trace (r : J → ℝ) (s : J → A → Field) (k n : ℕ) (w : Fin n → A) :
    (weight r k * word s k n w).trace =
      ∑ a : Fin n → J, (weight r k * ModeTensor.word (fun j t => BoxOscillator.field k (s j t))
        (List.ofFn (fun i => (a i,w i)))).trace := by
  unfold word sumField
  rw [ModeTensor.assignments (fun j t => BoxOscillator.field k (s j t)) n w,Matrix.mul_sum,Matrix.trace_sum]

theorem weight_trace (r : J → ℝ) (k : ℕ) :
    (weight r k).trace=∏ j,(NumberCutoff.partition (r j) k:ℂ) := by
  unfold weight; rw [ModeTensor.trace]; simp only [BoxOscillator.partition_eq]

theorem raw_words (r : J → ℝ) (s : J → A → Field) (k n : ℕ) (w : Fin n → A) :
    (∏ j,((1-r j:ℝ):ℂ))*(weight r k * word s k n w).trace=sumRaw r s k n w := by
  rw [total_trace,Finset.mul_sum]
  unfold sumRaw
  apply sum_congr rfl; intro a _
  rw [assigned_trace,← prod_mul_distrib]; rfl

theorem grid_words (ν : Measure ℝ) (β : ℝ) (m k n : ℕ) (w : Fin n → ℂ) :
    (weight (boltz β m) k * word (source ν β m) k n w).trace / (weight (boltz β m) k).trace =
      traceWord ν β m k n w := by
  rw [total_trace,weight_trace,Finset.sum_div]
  unfold traceWord
  apply sum_congr rfl; intro a _
  rw [assigned_trace,← prod_div_distrib]; rfl

def energies (ω : J → ℝ) (k : ℕ) (x : J → Fin k) := ∑ j, ω j*(x j).val
def free (ω : J → ℝ) (k : ℕ) := MemoryProofs.Diagonal.realDiag (energies ω k)

/-- At a complex time, the joint free propagator factors into the true
single-mode diagonal heat matrices. -/
theorem heat_tensor (ω : J → ℝ) (k : ℕ) (z : ℂ) :
    heat (free ω k) z=ModeTensor.tensor (fun j => heat (BoxOscillator.levels k (ω j)) z) := by
  simp only [free,BoxOscillator.levels,BoxOscillator.diagonal_heat]
  ext x y
  by_cases h : x=y
  · subst y; simp only [ModeTensor.tensor,Matrix.diagonal_apply_eq,energies,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  · obtain ⟨j,ne⟩ := Function.ne_iff.mp h
    rw [Matrix.diagonal_apply_ne _ h]
    symm
    apply prod_eq_zero (mem_univ j)
    exact Matrix.diagonal_apply_ne _ ne

theorem gibbs_weight (ω : J → ℝ) (k : ℕ) (β : ℝ) :
    heat (free ω k) (-(β:ℂ))=weight (fun j => Real.exp (-β*ω j)) k := by
  rw [heat_tensor]
  apply congrArg ModeTensor.tensor; funext j
  rw [BoxOscillator.levels,BoxOscillator.diagonal_heat]
  unfold BoxOscillator.weight
  apply congrArg Matrix.diagonal; funext i
  rw [Complex.ofReal_exp,← Complex.exp_nat_mul]
  push_cast; congr 1; ring

private theorem inverse_heat {D : Type*} [Fintype D] [DecidableEq D] (E : Mat D) (z : ℂ) :
    heat E z*heat E (-z)=1 := by
  unfold heat
  rw [← Matrix.exp_add_of_commute ℂ _ _ (((Commute.refl E).smul_left z).smul_right (-z)),← add_smul,add_neg_cancel,zero_smul,NormedSpace.exp_zero]

theorem rotated_local (ω : J → ℝ) (k : ℕ) (z : ℂ) (j : J) (a : Field) :
    heat (free ω k) z*ModeTensor.localOp j (BoxOscillator.field k a)*heat (free ω k) (-z)=
      ModeTensor.localOp j (BoxOscillator.field k (BoxOscillator.translate z (ω j) a)) := by
  rw [heat_tensor,heat_tensor,ModeTensor.localOp,ModeTensor.localOp,ModeTensor.mul,ModeTensor.mul]
  apply congrArg ModeTensor.tensor; funext i
  by_cases h : j=i
  · subst i; simpa only [if_true] using BoxOscillator.rotated k (ω j) z a
  · simp only [if_neg h,Matrix.mul_one]; exact inverse_heat _ _

theorem mesh_rotation (ν : Measure ℝ) (β : ℝ) (m k : ℕ) (z : ℂ) :
    heat (free (freq m) k) z*sumField (source ν β m) k 0*heat (free (freq m) k) (-z)=
      sumField (source ν β m) k z := by
  unfold sumField
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply sum_congr rfl; intro j _
  rw [rotated_local]
  apply congrArg (fun a => ModeTensor.localOp j (BoxOscillator.field k a))
  simp [BoxOscillator.translate,source,cellField,timed,mul_comm]

end
end MemoryProofs.BathMatrices

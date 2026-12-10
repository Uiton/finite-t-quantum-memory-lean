import MemoryProofs.ReservoirSeries

namespace MemoryProofs.OccupationMajorant
open Finset Filter MemoryProofs.NumberCore MemoryProofs.NumberCutoff MemoryProofs.Modes
open MemoryProofs.FreeOscillator MemoryProofs.ReservoirSeries
open scoped BigOperators Topology
noncomputable section

def full (r : ℝ) (n : ℕ) (w : Fin n → Field) := thermal r (word n w)
def mass (r : ℝ) (n : ℕ) (w : Fin n → Field) := (1-r)*∑' i : ℕ, r^i*paths n w i i

theorem paths_shift : ∀ n w i j, paths n w i j≤paths n w (i+1) (j+1)
  | 0,w,i,j => by simp [paths]
  | n+1,w,i,j => by
    simp only [paths,positiveStep,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_mul (by push_cast; linarith) (paths_shift n _ (i+1) j) (paths_nonneg ..) (by positivity)
    · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      cases i with
      | zero => simpa only [if_pos rfl] using paths_nonneg n (Fin.tail w) 0 (j+1)
      | succ i => simpa only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one] using paths_shift n (Fin.tail w) i j

theorem paths_mono (n : ℕ) (w : Fin n → Field) : Monotone (fun i => paths n w i i) :=
  monotone_nat_of_le_succ (fun i => paths_shift n w i i)

theorem partition_eq (r : ℝ) (k : ℕ) : (1-r)*partition r k=1-r^k := by
  induction k with
  | zero => simp [partition]
  | succ k ih =>
    rw [partition,sum_range_succ,mul_add,pow_succ]
    change (1-r)*partition r k+_=_
    rw [ih]; ring

theorem partition_pos {r : ℝ} (hr : 0≤r) {k : ℕ} (hk : 0<k) : 0<partition r k :=
  sum_pos' (fun i _ => pow_nonneg hr i) ⟨0,mem_range.mpr hk,by simp⟩

theorem summable_paths {r : ℝ} (hr : 0<r) (hl : r<1) (n : ℕ) (w : Fin n → Field) :
    Summable (fun i : ℕ => r^i*paths n w i i) := by
  have tr := (sum_weight hr hl (growth_word n (absolute ∘ w))).norm
  simpa only [diagWeight,absolute_paths,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hr.le,Real.norm_of_nonneg (paths_nonneg ..)] using tr

theorem mass_nonneg {r : ℝ} (hr : 0≤r) (hl : r≤1) (n : ℕ) (w : Fin n → Field) : 0≤mass r n w :=
  mul_nonneg (sub_nonneg.mpr hl) (tsum_nonneg (fun i => mul_nonneg (pow_nonneg hr i) (paths_nonneg ..)))

theorem abs_full {r : ℝ} (hr : 0<r) (hl : r<1) (n : ℕ) (w : Fin n → Field) :
    Wick.word (contraction r) n (absolute ∘ w)=(mass r n w:ℂ) := by
  rw [← oscillator_wick hr hl]
  simp only [thermal,mass,diagWeight,absolute_paths,Complex.ofReal_mul,Complex.ofReal_tsum,Complex.ofReal_pow]

theorem entry_bound (n : ℕ) (w : Fin n → Field) (i j : ℕ) : ‖entry (word n w) i j‖≤paths n w i j := by
  rw [← inside_exact n w i j (i+n+1) (by omega)]
  exact path_domination ..

theorem full_bound {r : ℝ} (hr : 0<r) (hl : r<1) (n : ℕ) (w : Fin n → Field) : ‖full r n w‖≤mass r n w := by
  have est (i : ℕ) : ‖diagWeight r (word n w) i‖≤r^i*paths n w i i := by
    rw [diagWeight,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (entry_bound ..) (pow_nonneg hr.le _)
  have hs := (sum_weight hr hl (growth_word n w)).norm
  unfold full thermal mass
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hl.le)]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum est (summable_paths hr hl n w))) (sub_nonneg.mpr hl.le)

/-- Conditioning a geometric variable on being below k decreases the
expectation of every increasing nonnegative occupation observable. -/
theorem geometric_prefix {r : ℝ} (hr : 0<r) (f : ℕ → ℝ)
    (mono : Monotone f) (hs : Summable (fun i => r^i*f i)) (k : ℕ) :
    (∑ i ∈ range k, r^i*f i)≤partition r k*((1-r)*∑' i, r^i*f i) := by
  let a := fun i : ℕ => r^i*f i
  have shifted := (summable_nat_add_iff k).2 hs
  have dom (i : ℕ) : r^k*a i≤a (i+k) := by
    unfold a; rw [pow_add,mul_left_comm,← mul_assoc (r^i) _ _]
    exact mul_le_mul_of_nonneg_left (mono (Nat.le_add_right ..)) (by positivity)
  have tail := ((hs.mul_left (r^k)).tsum_le_tsum dom shifted)
  rw [tsum_mul_left] at tail
  have split := hs.sum_add_tsum_nat_add k
  rw [← mul_assoc, mul_comm (partition r k),partition_eq r]
  change (∑ i ∈ range k, a i) ≤ (1-r^k)*∑' i, a i
  change (∑ i ∈ range k, a i)+(∑' i, a (i+k))=∑' i, a i at split
  linarith

theorem outside (k n : ℕ) (w : Fin n → Field) {i j : ℕ} (h : k ≤ i) : compressed k n w i j=0 := by
  cases n <;> simp [compressed,Nat.not_lt.mpr h]

theorem trace_prefix (r : ℝ) (k n : ℕ) (w : Fin n → Field) :
    (∑' i : ℕ, (r:ℂ)^i*compressed k n w i i)=∑ i ∈ range k, (r:ℂ)^i*compressed k n w i i := by
  apply tsum_eq_sum; intro i hi
  rw [outside k n w (Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))),mul_zero]

/-- Majorization holds in the physical truncated Gibbs normalization even
when the untruncated partition of all the soft modes is much larger. -/
theorem finite_bound {r : ℝ} (hr : 0<r) (hl : r<1) {k : ℕ} (hk : 0<k) (n : ℕ) (w : Fin n → Field) :
    ‖finiteTrace r k n w‖≤mass r n w := by
  rw [finiteTrace,trace_prefix,norm_div,Complex.norm_real,Real.norm_of_nonneg (partition_pos hr.le hk).le]
  apply (div_le_iff₀ (partition_pos hr.le hk)).2
  apply (norm_sum_le _ _).trans
  have est (i : ℕ) : ‖(r:ℂ)^i*compressed k n w i i‖≤r^i*paths n w i i := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (path_domination ..) (pow_nonneg hr.le _)
  exact ((sum_le_sum (fun i _ => est i)).trans (geometric_prefix hr _ (paths_mono n w) (summable_paths hr hl n w) k)).trans_eq (mul_comm ..)

theorem finite_empty {r : ℝ} (hr : 0≤r) {k : ℕ} (hk : 0<k) (w : Fin 0 → Field) : finiteTrace r k 0 w=1 := by
  rw [finiteTrace,trace_prefix]
  have e (i : ℕ) (h : i∈range k) : (r:ℂ)^i*compressed k 0 w i i=(r:ℂ)^i := by simp [compressed,mem_range.mp h]
  rw [sum_congr rfl e,show (∑ i ∈ range k,(r:ℂ)^i)=(partition r k:ℂ) by simp [partition,Complex.ofReal_sum]]
  exact div_self (by exact_mod_cast (partition_pos hr hk).ne')

end
end MemoryProofs.OccupationMajorant

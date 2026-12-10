import MemoryProofs.FreeOscillator
namespace MemoryProofs.NumberCutoff
open MemoryProofs.NumberCore MemoryProofs.FreeOscillator Finset Filter
open scoped Topology BigOperators
noncomputable section

def step (s : Field) (f : ℕ → ℂ) (i : ℕ) :=
  s.1*((i+1:ℂ)*f (i+1)) + s.2*(if i=0 then 0 else f (i-1))
def positiveStep (s : Field) (f : ℕ → ℝ) (i : ℕ) :=
  ‖s.1‖*((i+1:ℝ)*f (i+1)) + ‖s.2‖*(if i=0 then 0 else f (i-1))

theorem field_entry (s : Field) (U : Op) (i j : ℕ) :
    entry (field s*U) i j=step s (fun t => entry U t j) i := by
  rw [field,add_mul,smul_mul_assoc,smul_mul_assoc,entry_plus,entry_scale,entry_scale,left_lower,step]
  cases i <;> simp [left_raise,left_raise_zero,mul_comm]

/-- The padded tridiagonal product with Pₖ on both sides of every number-core field.
An initial, intermediate or final occupation outside 0,…,k−1 contributes zero. -/
def compressed (k : ℕ) : (n : ℕ) → (Fin n → Field) → ℕ → ℕ → ℂ
  | 0,_,i,j => if i=j ∧ i<k then 1 else 0
  | n+1,w,i,j => if i<k then step (w 0) (fun t => compressed k n (Fin.tail w) t j) i else 0

def paths : (n : ℕ) → (Fin n → Field) → ℕ → ℕ → ℝ
  | 0,_,i,j => if i=j then 1 else 0
  | n+1,w,i,j => positiveStep (w 0) (fun t => paths n (Fin.tail w) t j) i

theorem paths_nonneg : ∀ n w i j, 0≤paths n w i j
  | 0,_,i,j => by simp [paths]; split_ifs <;> norm_num
  | n+1,w,i,j => by
    have a := paths_nonneg n (Fin.tail w) (i+1) j
    have b := paths_nonneg n (Fin.tail w) (i-1) j
    simp only [paths,positiveStep]; split_ifs <;> positivity

private theorem step_bound (s : Field) (f : ℕ → ℂ) (g : ℕ → ℝ) (h : ∀ i, ‖f i‖≤g i) (i : ℕ) :
    ‖step s f i‖≤positiveStep s g i := by
  unfold step positiveStep
  apply (norm_add_le ..).trans
  simp only [norm_mul,show ‖(i:ℂ)+1‖=(i:ℝ)+1 by rw [← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h _) (by positivity)) (norm_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    split_ifs <;> simp [h]

theorem path_domination (k : ℕ) : ∀ n w i j, ‖compressed k n w i j‖≤paths n w i j
  | 0,_,i,j => by simp only [compressed,paths]; split_ifs <;> simp_all
  | n+1,w,i,j => by
    rw [compressed,paths]
    split_ifs with inside
    · exact step_bound _ _ _ (fun i => path_domination k n (Fin.tail w) i j) i
    · rw [norm_zero]; exact paths_nonneg (n+1) w i j

def absolute (s : Field) : Field := ((‖s.1‖:ℝ),(‖s.2‖:ℝ))

theorem absolute_paths : ∀ n w i j,
    entry (word n (absolute ∘ w)) i j=(paths n w i j:ℂ)
  | 0,_,i,j => by by_cases h : i=j <;> simp [word,entry,paths,Polynomial.coeff_X_pow,h,eq_comm]
  | n+1,w,i,j => by
    rw [word,field_entry,paths,step,positiveStep]
    have h (t : ℕ) : entry (word n (Fin.tail (absolute ∘ w))) t j = (paths n (Fin.tail w) t j:ℂ) :=
      absolute_paths n (Fin.tail w) t j
    simp only [h,Function.comp_apply,absolute]
    split_ifs <;> push_cast <;> rfl

theorem inside_exact : ∀ n w i j k, i+n<k → compressed k n w i j=entry (word n w) i j
  | 0,_,i,j,k,h => by
    simp only [compressed,word,entry,Module.End.one_apply,Polynomial.coeff_X_pow]
    simp [show i<k by omega,eq_comm]
  | n+1,w,i,j,k,h => by
    rw [compressed,if_pos (by omega),word,field_entry,step,step]
    rw [inside_exact n (Fin.tail w) (i+1) j k (by omega),
      inside_exact n (Fin.tail w) (i-1) j k (by omega)]

theorem trace_cutoff {r : ℝ} (hr : 0<r) (hlt : r<1) (n : ℕ) (w : Fin n → Field) :
    Tendsto (fun k => ∑' i : ℕ, (r:ℂ)^i*compressed k n w i i) atTop
      (𝓝 (∑' i, diagWeight r (word n w) i)) := by
  have hs := (sum_weight hr hlt (growth_word n (absolute ∘ w))).norm
  apply tendsto_tsum_of_dominated_convergence hs
  · intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (i+n)] with k hk
    rw [inside_exact n w i i k hk]; rfl
  · apply Eventually.of_forall; intro k i
    simp only [diagWeight,norm_mul,absolute_paths,Complex.norm_real,Real.norm_of_nonneg (paths_nonneg ..)]
    exact mul_le_mul_of_nonneg_left (path_domination k n w i i) (norm_nonneg _)

def partition (r : ℝ) (k : ℕ) := ∑ i ∈ range k, r^i

theorem partition_limit {r : ℝ} (hr : 0<r) (hlt : r<1) :
    Tendsto (partition r) atTop (𝓝 (1-r)⁻¹) := (hasSum_geometric_of_lt_one hr.le hlt).tendsto_sum_nat

theorem normalized_cutoff {r : ℝ} (hr : 0<r) (hlt : r<1) (n : ℕ) (w : Fin n → Field) :
    Tendsto (fun k => (∑' i : ℕ, (r:ℂ)^i*compressed k n w i i)/(partition r k:ℂ)) atTop
      (𝓝 (MemoryProofs.Wick.word (contraction r) n w)) := by
  have hz := Complex.continuous_ofReal.continuousAt.tendsto.comp (partition_limit hr hlt)
  have positive : (((1-r)⁻¹:ℝ):ℂ)≠0 := by exact_mod_cast inv_ne_zero (sub_ne_zero.mpr hlt.ne')
  have h := (trace_cutoff hr hlt n w).div hz positive
  have target : (∑' i, diagWeight r (word n w) i)/(((1-r)⁻¹:ℝ):ℂ)=thermal r (word n w) := by
    simp [thermal,div_eq_mul_inv,mul_comm]
  rw [← oscillator_wick hr hlt n w,← target]
  exact h

/-- The occupation matrix in the orthonormal physical Fock basis. This
recurrence uses square-root ladder entries at every intermediate occupation. -/
def root (i : ℕ) : ℂ := Real.sqrt (i:ℝ)
def normalization (i : ℕ) : ℂ := Real.sqrt (i.factorial:ℝ)
def fock (k : ℕ) : (n : ℕ) → (Fin n → Field) → ℕ → ℕ → ℂ
  | 0,_,i,j => if i=j ∧ i<k then 1 else 0
  | n+1,w,i,j => if i<k then
      (w 0).1*(root (i+1)*fock k n (Fin.tail w) (i+1) j) +
      (w 0).2*(if i=0 then 0 else root i*fock k n (Fin.tail w) (i-1) j) else 0

private theorem norm_succ (i : ℕ) : normalization (i+1)=root (i+1)*normalization i := by
  simp only [normalization,root,Nat.factorial_succ,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),Complex.ofReal_mul]

private theorem root_sq (i : ℕ) : root i*root i=(i:ℂ) := by
  unfold root; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg i : 0≤(i:ℝ))

/-- Diagonal similarity converts every compressed polynomial matrix entry into
the physical square-root entry. The similarity cancels in every thermal diagonal. -/
theorem fock_similarity (k : ℕ) : ∀ n w i j,
    fock k n w i j=normalization i/normalization j*compressed k n w i j
  | 0,_,i,j => by
    simp only [fock,compressed]; split_ifs with h
    · rw [h.1]; have ne : normalization j≠0 := by unfold normalization; exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos j))).ne'
      simp [ne]
    · simp
  | n+1,w,i,j => by
    rw [fock,compressed]; by_cases h : i<k
    · rw [if_pos h,if_pos h]; unfold step
      simp only [fock_similarity k n]
      have lower : root (i+1)*normalization (i+1)=((i:ℂ)+1)*normalization i := by
        rw [norm_succ,← mul_assoc,root_sq,Nat.cast_succ]
      cases i with
      | zero =>
        simp only [if_true,mul_zero,add_zero,Nat.cast_zero,zero_add,one_mul] at lower ⊢
        linear_combination (norm := ring_nf) (w 0).1 * (normalization j)⁻¹ * compressed k n (Fin.tail w) 1 j * lower
      | succ l =>
        simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one] at ⊢
        linear_combination (norm := ring_nf)
          (w 0).1 * (normalization j)⁻¹ * compressed k n (Fin.tail w) (l+1+1) j * lower -
          (w 0).2 * (normalization j)⁻¹ * compressed k n (Fin.tail w) l j * norm_succ l
    · rw [if_neg h,if_neg h,mul_zero]

theorem fock_diagonal (k n : ℕ) (w : Fin n → Field) (i : ℕ) :
    fock k n w i i=compressed k n w i i := by
  rw [fock_similarity]
  have ne : normalization i≠0 := by unfold normalization; exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos i))).ne'
  simp [ne]

theorem physical_number_limit {r : ℝ} (hr : 0<r) (hl : r<1) (n : ℕ) (w : Fin n → Field) :
    Tendsto (fun k => (∑' i : ℕ, (r:ℂ)^i*fock k n w i i)/(partition r k:ℂ)) atTop
      (𝓝 (MemoryProofs.Wick.word (contraction r) n w)) := by
  simp only [fock_diagonal]; exact normalized_cutoff hr hl n w

end
end MemoryProofs.NumberCutoff

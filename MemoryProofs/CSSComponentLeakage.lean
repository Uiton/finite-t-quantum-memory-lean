import MemoryProofs.CSSComponentCompression

namespace MemoryProofs.CSSComponentLeakage
open Matrix Finset Barrier CSSComponentCompression
open scoped Classical Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {J R : Type*} [Fintype J] [Fintype R]

def trajectory (A : ℕ → Matrix J J ℂ) (u : Matrix J R ℂ) : ℕ → Matrix J R ℂ
  | 0 => u
  | n+1 => A n * trajectory A u n

theorem selector_norm (p : J → Prop) : ‖selector p‖≤1 := by
  unfold selector
  apply Diagonal.diag_norm_le _ (by norm_num)
  intro i
  by_cases hi : p i <;> simp [hi]

theorem selector_mul_subset (p q : J → Prop) (sub : ∀ i, p i → q i) :
    selector p*selector q=selector p := by
  unfold selector
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : p i
  · simp [h,sub i h]
  · simp [h]

theorem selector_mul_disjoint (p q : J → Prop) (disj : ∀ i, p i → ¬ q i) :
    selector p*selector q=0 := by
  unfold selector
  rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_zero]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : p i <;> simp [h,disj i]

variable (p : J → Prop)
local notation "P₀" => selector p
local notation "Q₀" => selector (fun i => ¬ p i)

theorem compress_norm (A : Matrix J J ℂ) (h : ‖A‖≤1) : ‖compress p A‖≤1 := by
  unfold compress
  calc
    _ ≤ ‖P₀*A‖ * ‖P₀‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1*1 := mul_le_mul (Matrix.l2_opNorm_mul _ _ |>.trans
      (by simpa using mul_le_mul (selector_norm p) h (norm_nonneg _) zero_le_one))
      (selector_norm p) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

omit [Fintype R] in
private theorem project_step (A : Matrix J J ℂ) (v : Matrix J R ℂ) :
    P₀*(A*v)=(compress p A)*(P₀*v)+(P₀*A*Q₀)*(Q₀*v) := by
  have ap : (P₀*A*P₀)*(P₀*v)=P₀*A*(P₀*v) := by
    rw [Matrix.mul_assoc (P₀*A) P₀,← Matrix.mul_assoc P₀ P₀,selector_square]
  have aq : (P₀*A*Q₀)*(Q₀*v)=P₀*A*(Q₀*v) := by
    rw [Matrix.mul_assoc (P₀*A) Q₀,← Matrix.mul_assoc Q₀ Q₀,selector_square]
  unfold compress
  rw [ap,aq,← Matrix.mul_add,← Matrix.add_mul,selector_compl,Matrix.one_mul,Matrix.mul_assoc]

/-- Finite steps of the full evolution are compared with a trajectory
that compresses each factor. The weights are actual high-band
amplitudes of the full trajectory, multiplied by the return block norm. -/
theorem weighted_telescope (A : ℕ → Matrix J J ℂ) (u : Matrix J R ℂ) (n : ℕ)
    (bounded : ∀ j<n, ‖A j‖≤1) :
    ‖P₀*trajectory A u n - trajectory (fun j => compress p (A j)) (P₀*u) n‖ ≤
      ∑ j ∈ range n, ‖P₀*A j*Q₀‖*‖Q₀*trajectory A u j‖ := by
  induction n with
  | zero => simp [trajectory]
  | succ n ih =>
    have prev := ih (fun j h => bounded j (Nat.lt.step h))
    have con := compress_norm p (A n) (bounded n (Nat.lt_succ_self _))
    let err := P₀*trajectory A u n - trajectory (fun j => compress p (A j)) (P₀*u) n
    let extra := (P₀*A n*Q₀)*(Q₀*trajectory A u n)
    have eq :
      P₀*trajectory A u (n+1) - trajectory (fun j => compress p (A j)) (P₀*u) (n+1)
        = (compress p (A n))*err+extra := by
      simp only [trajectory]
      rw [project_step p]
      unfold err extra
      rw [Matrix.mul_sub,add_sub_right_comm]
    rw [eq,sum_range_succ]
    calc
      _ ≤ ‖compress p (A n)*err‖+‖extra‖ := norm_add_le _ _
      _ ≤ ‖compress p (A n)‖*‖err‖ + ‖P₀*A n*Q₀‖*‖Q₀*trajectory A u n‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ ‖err‖+_ := add_le_add_right
        (by simpa using mul_le_mul_of_nonneg_right con (norm_nonneg err)) _
      _ ≤ _ := add_le_add_right prev _

section Component
variable {P Z X : Type*} [Fintype P] [Fintype Z] [Fintype X]
variable (H : Bits P →+ Bits Z) (K : Bits P →+ Bits X)
variable (label : J → CSSSyndromePath.State H K) (wz wx : ℕ) (E : ℝ)

local notation "lo" => low H K label E
local notation "co" => component H K label wz wx E
local notation "off" => (fun i => lo i ∧ ¬ co i)

/-- For initial data in the zero component, occupation of a different
low-energy component is controlled by intermediate high-band mass.
This estimate is on the uncompressed finite trajectory. -/
theorem disconnected_bound (A : ℕ → Matrix J J ℂ) (v : Matrix J R ℂ) (n : ℕ)
    (bounded : ∀ j<n, ‖A j‖≤1)
    (localA : ∀ j<n, LocalEntries H K label wz wx (A j)) :
    let u := selector co*v
    ‖selector off * trajectory A u n‖ ≤
      ∑ j ∈ range n, ‖selector lo*A j*selector (fun i => ¬ lo i)‖*
        ‖selector (fun i => ¬ lo i)*trajectory A u j‖ := by
  let C := selector co
  let D := selector off
  let L := selector lo
  let u := C*v
  let B : ℕ → Matrix J J ℂ := fun j => compress lo (A j)
  have dc : D*C=0 := selector_mul_disjoint _ _ (fun _ h => h.2)
  have dl : D*L=D := selector_mul_subset _ _ (fun _ h => h.1)
  have flip : L*C=C*L := by
    change selector lo*selector co=selector co*selector lo
    simp only [selector,Matrix.diagonal_mul_diagonal,mul_comm]
  have lc : L*C=C := flip.trans (selector_mul_subset co lo (fun _ h => h.1))
  have stays (j : ℕ) (hj : j≤n) : C*trajectory B (L*u) j=trajectory B (L*u) j := by
    induction j with
    | zero =>
      change C*(L*(C*v))=L*(C*v)
      rw [← Matrix.mul_assoc L C,lc,← Matrix.mul_assoc,selector_square]
    | succ j ih =>
      have c := compressed_commute H K label wz wx E (localA j (Nat.lt_of_succ_le hj))
      change C*(B j*trajectory B (L*u) j)=B j*trajectory B (L*u) j
      rw [← Matrix.mul_assoc C,(show B j*C=C*B j from c.eq).symm,Matrix.mul_assoc,ih (by omega)]
  have vanishes : D*trajectory B (L*u) n=0 := by
    rw [← stays n le_rfl,← Matrix.mul_assoc D,dc,Matrix.zero_mul]
  have eq : D*(L*trajectory A u n - trajectory B (L*u) n)=D*trajectory A u n := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc D L,dl,vanishes,sub_zero]
  dsimp only
  rw [← eq]
  have h := weighted_telescope lo A u n bounded
  calc
    _ ≤ ‖D‖*‖L*trajectory A u n - trajectory B (L*u) n‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖L*trajectory A u n - trajectory B (L*u) n‖ := by
      simpa using mul_le_mul_of_nonneg_right (selector_norm off) (norm_nonneg _)
    _ ≤ _ := h

end Component
end
end MemoryProofs.CSSComponentLeakage

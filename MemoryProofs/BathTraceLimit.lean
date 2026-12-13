import MemoryProofs.NormalBath

namespace MemoryProofs.BathTraceLimit
open MemoryProofs.NormalBath MemoryProofs.OperationalLimit MemoryProofs.TensorDynamics
open MemoryProofs.BathDyson MemoryProofs.BoundedCNOTWork
open MemoryProofs.BathRows MemoryProofs.BranchExpansion MemoryProofs.Diagonal MemoryProofs.Gibbs
open MemoryProofs.DrivenContour
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.Dyson
open scoped Matrix.L2OpNorm Kronecker Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {S Ω : Type*} [Fintype S] [DecidableEq S] [DecidableEq Ω]

variable {F : Type*} {β Λ m : ℝ} (b : Model F Ω β Λ m)

def weight (x : Ω) := Real.exp (-β*b.E x)

def Z := ∑' x, weight b x

theorem partition :
    Tendsto (fun d => WorkNormalization.freeZ (b.box d).energy β) atTop (𝓝 (Z b)) := by
  have h : HasSum (weight b) (Z b) := b.normal.hasSum
  apply h.congr' (Eventually.of_forall ?_)
  intro d
  exact (sum_attach d (weight b)).symm

theorem Z_pos [Nonempty Ω] : 0 < Z b :=
  b.normal.tsum_pos (fun _ => (Real.exp_pos _).le) (Classical.arbitrary Ω) (Real.exp_pos _)

def kernel (X : Family S Ω) (x y : Ω) (i j : S) :=
  limUnder atTop (fun d => entry X d x y i j)

def value (K : Mat S) (X : Family S Ω) :=
  (Z b:ℂ)⁻¹ * ∑ i, ∑ j, ∑' x, (weight b x:ℂ)*(K i j * kernel X x x j i)

theorem weighted_limit (X : Family S Ω) (h : Regular X) (i j : S) (c : ℂ) :
    Tendsto (fun d : Finset Ω => ∑ x : ↥d, (weight b x:ℂ)*(c*X d (j,x) (i,x))) atTop
      (𝓝 (∑' x, (weight b x:ℂ)*(c*kernel X x x j i))) := by
  obtain ⟨M,mp,cap⟩ := h.1
  let f (d : Finset Ω) (x : Ω) := (weight b x:ℂ)*(c*entry X d x x j i)
  have lim (x : Ω) : Tendsto (fun d => f d x) atTop (𝓝 ((weight b x:ℂ)*(c*kernel X x x j i))) := by
    obtain ⟨a,ha⟩ := h.limit x x j i
    unfold kernel
    rw [ha.limUnder_eq]
    exact (ha.const_mul _).const_mul _
  have major (d : Finset Ω) (x : Ω) : ‖f d x‖ ≤ weight b x * (‖c‖ * M) := by
    have wp : 0 ≤ weight b x := (Real.exp_pos _).le
    unfold f
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg wp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((entry_bound X d x x j i).trans (cap d)) (norm_nonneg _)) wp
  have sum : Summable (fun x => weight b x*(‖c‖*M)) := b.normal.mul_right _
  apply (tendsto_tsum_of_dominated_convergence sum lim (Eventually.of_forall major)).congr'
  filter_upwards with d
  rw [tsum_eq_sum (s := d) (f := f d) (by intro x hx; simp [f,entry,hx]),← sum_attach]
  exact sum_congr rfl fun x _ => by simp [f,entry,x.property]

def test (K : Mat S) (X : Family S Ω) (d : Finset Ω) :=
  (((WorkNormalization.freeZ (b.box d).energy β : ℂ)⁻¹ •
    (K ⊗ₖ heat (realDiag (b.box d).energy) (-(β:ℂ)))) * X d).trace

omit [DecidableEq S] in
theorem test_eq (K : Mat S) (X : Family S Ω) (d : Finset Ω) :
    test b K X d = (WorkNormalization.freeZ (b.box d).energy β : ℂ)⁻¹ *
      ∑ i, ∑ j, ∑ x : ↥d, (weight b x:ℂ)*(K i j*X d (j,x) (i,x)) := by
  rw [test,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,BoundedBathWork.heat_real]
  congr 1
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,SpinWords.heat,realDiag,Matrix.diagonal_apply,mul_ite,ite_mul,
    mul_zero,zero_mul,sum_ite_eq,sum_ite_eq',mem_univ,if_true]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  unfold weight
  simp only [Model.box]
  ring

theorem trace_limit [Nonempty Ω] (K : Mat S) (X : Family S Ω) (h : Regular X) :
    Tendsto (test b K X) atTop (𝓝 (value b K X)) := by
  have nz : (Z b:ℂ) ≠ 0 := by exact_mod_cast (Z_pos b).ne'
  have t := ((Complex.continuous_ofReal.continuousAt.tendsto.comp (partition b)).inv₀ nz).mul
    (tendsto_finset_sum univ fun i _ =>
      tendsto_finset_sum univ fun j _ => weighted_limit b X h i j (K i j))
  exact t.congr' (Eventually.of_forall fun d => (test_eq b K X d).symm)


variable {L R : Type*} [Fintype L] [Fintype R]

def loop (V : Family S Ω) (A B C : Mat S) : Family S Ω :=
  fun d => (system (↥d) A)ᴴ*(V d)ᴴ*system (↥d) C*V d*system (↥d) B

theorem loop_regular (V : Family S Ω) (v : Regular V) (w : Regular (fun d => (V d)ᴴ))
    (A B C : Mat S) : Regular (loop V A B C) := by
  have adj : (fun d : Finset Ω => (system (↥d) A)ᴴ) =
      fun d : Finset Ω => system (↥d) Aᴴ := by
    funext d
    change (A ⊗ₖ (1:Mat (↥d)))ᴴ = _
    rw [CarrierSwap.adj_tensor,Matrix.conjTranspose_one]
    rfl
  have reg : Regular (fun d : Finset Ω => (system (↥d) A)ᴴ) := by
    rw [adj]; exact system_regular _
  exact (((reg.mul w).mul (system_regular C)).mul v).mul (system_regular B)

def output (V : Family S Ω) (K : Mat S) (op : R → L → Mat S) : Channel L S :=
  fun i j a c => ∑ r, value b K (loop V (op r j) (op r i) (SpinInstruments.unit c a))

omit [Fintype L] in
theorem spin_entries [Nonempty Ω] (V : Family S Ω) (v : Regular V)
    (w : Regular (fun d => (V d)ᴴ)) (K : Mat S) (op : R → L → Mat S)
    (P : Family S Ω)
    (prep : ∀ d : Finset Ω, P d * (P d)ᴴ = (WorkNormalization.freeZ (b.box d).energy β : ℂ)⁻¹ •
      (K ⊗ₖ heat (realDiag (b.box d).energy) (-(β:ℂ)))) (i j : L) (a c : S) :
    Tendsto (fun d : Finset Ω => ReducedChannel.reduced (SpinInstruments.columns
      (fun r l => V d * system (↥d) (op r l) * P d)) i j a c)
      atTop (𝓝 (output b V K op i j a c)) := by
  apply (tendsto_finset_sum univ (fun r _ => trace_limit b K _
    (loop_regular V v w (op r j) (op r i) (SpinInstruments.unit c a)))).congr'
  filter_upwards with d
  rw [SpinInstruments.entry]
  apply sum_congr rfl
  intro r _
  rw [SpinInstruments.rotate,prep]
  rfl


include b in
theorem cofinal [Nonempty Ω] :
    ∃ d : ℕ → Finset Ω, (∀ n, (d n).Nonempty) ∧ Tendsto d atTop atTop := by
  let a := Classical.arbitrary Ω
  let d (n : ℕ) := (b.finite_low (b.E a + n)).toFinset
  have mem (x : Ω) (n : ℕ) : x ∈ d n ↔ b.E x ≤ b.E a + n := by simp [d]
  refine ⟨d,fun n => ⟨a,(mem _ _).mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))⟩,?_⟩
  apply tendsto_atTop.2
  intro k
  change ∀ᶠ n : ℕ in atTop, k ⊆ d n
  induction k using Finset.induction_on with
  | empty => exact Eventually.of_forall (fun n => empty_subset _)
  | @insert x k _ ih =>
    obtain ⟨N,hN⟩ := exists_nat_gt (b.E x-b.E a)
    filter_upwards [ih,eventually_ge_atTop N] with n h hn
    exact insert_subset ((mem x n).mpr (by linarith [show (N:ℝ) ≤ n by exact_mod_cast hn])) h

omit [DecidableEq Ω] in
theorem diamond_net (T : Finset Ω → Channel S S) (A : Channel S S)
    (lim : ∀ i j a c, Tendsto (fun d => T d i j a c) atTop (𝓝 (A i j a c))) :
    Tendsto (fun d => diamond (T d-A)) atTop (𝓝 0) := by
  have h : Tendsto (fun d => entryBound (T d-A)) atTop (𝓝 0) := by
    have e i j a c : Tendsto (fun d => ‖T d i j a c-A i j a c‖) atTop (𝓝 0) := by
      simpa using ((lim i j a c).sub_const (A i j a c)).norm
    simpa [entryBound] using tendsto_finset_sum univ (fun i _ => tendsto_finset_sum univ fun j _ =>
      tendsto_finset_sum univ fun a _ => tendsto_finset_sum univ fun c _ => e i j a c)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => (diamond_bounds _).1) (fun _ => (diamond_bounds _).2)

include b in
theorem inherit_bound [Nonempty Ω] (T : Finset Ω → Channel S S) (A target : Channel S S)
    (lim : ∀ i j a c, Tendsto (fun d => T d i j a c) atTop (𝓝 (A i j a c)))
    {E : ℝ} (finite : ∀ d, d.Nonempty → CP (T d) ∧ TP (T d) ∧ diamond (T d - target) ≤ E) :
    CP A ∧ TP A ∧ Tendsto (fun d => diamond (T d-A)) atTop (𝓝 0) ∧ diamond (A-target) ≤ E := by
  obtain ⟨d,h,hd⟩ := cofinal b
  have phys (n) := finite (d n) (h n)
  have cp := cptp_closed (fun n => T (d n)) A (fun i j a c => (lim i j a c).comp hd)
    (fun n => ⟨(phys n).1,(phys n).2.1⟩)
  have ep := (diamond_bounds _).1.trans (phys 0).2.2
  exact ⟨cp.1,cp.2,diamond_net T A lim,closed_uniform_bound (fun n => T (d n)-target) _ ep
    (fun i j a c => ((lim i j a c).comp hd).sub_const _) (fun n => (phys n).2.2)⟩

end
end MemoryProofs.BathTraceLimit

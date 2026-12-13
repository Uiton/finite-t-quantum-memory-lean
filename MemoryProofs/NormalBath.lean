import MemoryProofs.BathDyson

namespace MemoryProofs.NormalBath
open MemoryProofs.BathDyson MemoryProofs.BoundedCNOTWork
open MemoryProofs.BathRows MemoryProofs.BranchExpansion MemoryProofs.Diagonal MemoryProofs.Gibbs
open MemoryProofs.DrivenContour
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.Dyson
open scoped Matrix.L2OpNorm Kronecker Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {S Ω : Type*} [Fintype S] [DecidableEq S] [DecidableEq Ω]

variable {F : Type*} {β Λ m : ℝ}

/-- A normal diagonal Gibbs bath. Boundedness of a field is expressed
on all finite coordinate compressions, without a total energy bound. -/
structure Model (F Ω : Type*) [DecidableEq Ω] (β Λ m : ℝ) where
  E : Ω → ℝ
  field : F → Ω → Ω → ℂ
  herm : ∀ j x y, star (field j y x) = field j x y
  bound : ∀ j (d : Finset Ω), ‖Matrix.of (fun x y : ↥d => field j x y)‖ ≤ m
  near : F → Ω → ℝ
  low : ∀ j x, 0 ≤ near j x
  high : ∀ j x, near j x ≤ Λ
  remote : ∀ j x y, field j x y ≠ 0 → E x - near j x = E y - near j y
  width : 0 ≤ Λ
  amplitude : 0 ≤ m
  temp : 0 < β
  normal : Summable (fun x => Real.exp (-β*E x))

namespace Model
variable (b : Model F Ω β Λ m)

def box (d : Finset Ω) : Bath F (↥d) Λ m where
  energy x := b.E x
  field j x y := b.field j x y
  herm j := by ext x y; exact b.herm j x y
  bound j := b.bound j d
  support j := by
    refine ⟨fun x => b.near j x,fun x => b.E x - b.near j x,?_,
      fun x => b.low j x,fun x => b.high j x,?_⟩
    · funext x; simp
    · show _ * _ = _ * _
      ext x y
      simp only [realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal]
      by_cases z : b.field j x y = 0
      · simp [z]
      · rw [b.remote j x y z,mul_comm]
  width := b.width
  amplitude := b.amplitude

/-- Every energy sublevel is finite. This follows from normality, even
when the spectrum has degeneracies and no specified spacing. -/
theorem finite_low (a : ℝ) : {x | b.E x ≤ a}.Finite := by
  have h := b.normal.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-β*a)))
  apply (Filter.mem_cofinite.mp h).subset
  intro x hx
  change ¬ Real.exp (-β*b.E x) < Real.exp (-β*a)
  exact not_lt.mpr (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr b.temp.le)))

theorem reach (j : F) (x y : Ω) (nz : b.field j x y ≠ 0) : b.E y ≤ b.E x + Λ := by
  linarith [b.remote j x y nz,b.low j x,b.high j y]

omit [Fintype S] [DecidableEq S] in
theorem local_tensor (j : F) (A : Mat S) :
    Stable (fun _ d => A ⊗ₖ (b.box d).field j) := by
  intro x
  let k := (b.finite_low (b.E x+Λ)).toFinset
  have mem (y : Ω) : y ∈ k ↔ b.E y ≤ b.E x + Λ := by simp [k]
  have hx := (mem x).mpr (le_add_of_nonneg_right b.width)
  refine ⟨k,fun d hd t y i l => ?_⟩
  by_cases hy : y ∈ k
  · rw [entry_of_mem _ d (hd hx) (hd hy),entry_of_mem _ k hx hy]
    rfl
  · have z : b.field j x y = 0 := by
      by_contra nz
      exact hy ((mem y).mpr (b.reach j x y nz))
    by_cases yy : y ∈ d <;> simp [entry,hy,yy,hd hx,box,Matrix.kronecker_apply,z]

variable [Fintype F]

def potential (K : Mat S) (A : F → Mat S) : Family S Ω :=
  fun d => TensorDynamics.system (↥d) K + ∑ j, A j ⊗ₖ (b.box d).field j

theorem potential_stable (K : Mat S) (A : F → Mat S) :
    Stable (fun _ => b.potential K A) := by
  have sy : Stable (fun _ (d : Finset Ω) => TensorDynamics.system (↥d) K) := by
    intro x
    refine ⟨{x},fun d hd t y i l => ?_⟩
    have hx := singleton_subset_iff.mp hd
    by_cases eq : y=x
    · subst y; simp [entry,hx,TensorDynamics.system,Matrix.kronecker_apply]
    · by_cases hy : y ∈ d <;>
        simp [entry,hx,hy,eq,Ne.symm eq,TensorDynamics.system,Matrix.kronecker_apply,Matrix.one_apply]
  exact sy.add (stable_sum univ (fun j _ d => A j ⊗ₖ (b.box d).field j)
    (fun j => b.local_tensor j _))

theorem potential_bound (K : Mat S) (A : F → Mat S) (d : Finset Ω) :
    ‖b.potential K A d‖ ≤ ‖K‖ + ∑ j, ‖A j‖*m := by
  exact (norm_add_le ..).trans (add_le_add (tensor_one_norm_le _)
    ((norm_sum_le ..).trans (sum_le_sum fun j _ => (tensor_bound ..).trans
      (mul_le_mul_of_nonneg_left (b.bound j d) (norm_nonneg _)))))

def joint (K : Mat S) (A : F → Mat S) : Family S Ω :=
  fun d => SpinPartition.joint K (b.box d).energy A (b.box d).field

theorem joint_eq (K : Mat S) (A : F → Mat S) (d : Finset Ω) :
    b.joint K A d = free S b.E d + b.potential K A d := by
  have eq : TensorDynamics.reservoir S (realDiag (b.box d).energy) = free S b.E d := by
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i=j <;> by_cases g : x=y <;>
      simp [TensorDynamics.reservoir,Matrix.kronecker_apply,Matrix.one_apply,free,realDiag,
        Matrix.diagonal_apply,h,g,box]
  simp only [joint,SpinPartition.joint,eq,potential]
  abel

theorem real_time (K : Mat S) (A : F → Mat S) {t : ℝ} (ht : 0 ≤ t)
    (hh : ∀ d, (b.joint K A d).IsHermitian) :
    Regular (fun d => evolution (b.joint K A d) t) ∧
    Regular (fun d => (evolution (b.joint K A d) t)ᴴ) := by
  have pos : 0 ≤ ‖K‖ + ∑ j, ‖A j‖*m :=
    add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) b.amplitude)
  have h := orbit b.E _ (b.potential_stable K A) pos (b.potential_bound K A)
  constructor
  · simp only [Chip.evolution_as_heat,joint_eq]
    exact h Chip.negI (by simp [Chip.negI]) (by simp [Chip.negI]) _ ht
  · rw [show (fun d => (evolution (b.joint K A d) t)ᴴ) =
        fun d => heat (b.joint K A d) ((t:ℂ)*(-Chip.negI)) from
        funext (fun d => Chip.inverse_time _ (hh d).eq t)]
    simp only [joint_eq]
    exact h (-Chip.negI) (by simp [Chip.negI]) (by simp [Chip.negI]) _ ht

end Model
end
end MemoryProofs.NormalBath

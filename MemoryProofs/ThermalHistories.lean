import MemoryProofs.RealProgram
import MemoryProofs.CyclicHilbert

namespace MemoryProofs.ThermalHistories
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.BathFrames
open MemoryProofs.BranchExpansion MemoryProofs.RealProgram MemoryProofs.TensorDynamics
open MemoryProofs.CarrierSwap
open scoped Kronecker Matrix.L2OpNorm Topology BigOperators ComplexConjugate
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

structure Bath (J : Type*) where
  μ : J → Measure ℝ
  finite : ∀ j, IsFiniteMeasure (μ j)
  β : ℝ
  beta_pos : 0<β
  v : ℝ
  nonneg : 0≤v
  mass : ∀ j, (μ j).real Set.univ≤v
  support : ∀ j, ∀ᵐ w ∂μ j, 0<w
  anchor : J
instance (b : Bath J) (j : J) : IsFiniteMeasure (b.μ j) := b.finite j

def adjOp : Op S J → Op S J
  | .spin X => .spin Xᴴ
  | .field j t => .field j t
  | .evolve H t => .evolve H (-t)

def dagger (p : List (Op S J)) := (p.map adjOp).reverse
theorem star_phase (t : ℝ) : star (phase t)= -phase t := by simp [phase,Complex.star_def]
theorem phase_neg (t : ℝ) : phase (-t)= -phase t := by simp [phase]
theorem phase_add (s t : ℝ) : phase (s+t)=phase s+phase t := by simp [phase,add_mul]

theorem heat_adj {I : Type*} [Fintype I] [DecidableEq I] (K : Mat I) (hk : K.IsHermitian) (z : ℂ) :
    (heat K z)ᴴ=heat K (star z) := by
  rw [heat,← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,show Kᴴ=K from hk]; rfl

theorem free_herm (d : Cut) : (PhysicalBank.free J d.1 (d.2+1)).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint; funext i; simp [Complex.star_def]

theorem boost_adj (d : Cut) (z : ℂ) : (boost S J d z)ᴴ=boost S J d (star z) := by
  change ((1:Mat S) ⊗ₖ _)ᴴ=_
  rw [adj_tensor,Matrix.conjTranspose_one,heat_adj _ (free_herm d)]; rfl

theorem field_adj (b : Bath J) (d : Cut) (j : J) (t : ℝ) :
    (PhysicalBank.insertion b.μ b.β d.1 (d.2+1) j (phase t))ᴴ=PhysicalBank.insertion b.μ b.β d.1 (d.2+1) j (phase t) := by
  rw [← PhysicalBank.rotate]
  simp only [Matrix.conjTranspose_mul,heat_adj _ (free_herm d),star_neg,star_phase,neg_neg,PhysicalBank.bare_hermitian,Matrix.mul_assoc]

theorem joint_herm (b : Bath J) (d : Cut) (H : Device S J) :
    (GibbsExhaustion.joint H.spin H.coupling b.μ b.β d.1 (d.2+1)).IsHermitian :=
  SpinPartition.joint_hermitian H.spin (PhysicalBank.energy d.1 (d.2+1)) H.coupling _ H.spinHerm H.couplingHerm
    (PhysicalBank.bare_hermitian b.μ b.β d.1 (d.2+1))

theorem matrix_adj (b : Bath J) (d : Cut) (o : Op S J) :
    matrix b.μ b.β d (adjOp o)=(matrix b.μ b.β d o)ᴴ := by
  cases o with
  | spin X =>
    change Xᴴ ⊗ₖ (1:Mat (Box J d))=(X ⊗ₖ 1)ᴴ
    rw [adj_tensor,Matrix.conjTranspose_one]
  | field j t =>
    change (1:Mat S) ⊗ₖ _=((1:Mat S) ⊗ₖ PhysicalBank.insertion b.μ b.β d.1 (d.2+1) j (phase t))ᴴ
    rw [adj_tensor,Matrix.conjTranspose_one,field_adj]
  | evolve H t => simp only [matrix,adjOp,heat_adj _ (joint_herm b d H),star_neg,star_phase,phase_neg]

theorem reversed (b : Bath J) (d : Cut) (p : List (Op S J)) :
    physical b.μ b.β d (dagger p)=(physical b.μ b.β d p)ᴴ := by
  induction p with
  | nil => simp [physical,dagger]
  | cons o p ih =>
    rw [show dagger (o::p)=dagger p++[adjOp o] by simp [dagger]]
    simp only [physical,List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,
      Matrix.mul_one,Matrix.conjTranspose_mul,matrix_adj] at ih ⊢
    rw [ih]

omit [Fintype J] [DecidableEq J] in
theorem reversed_length (p : List (Op S J)) : RealProgram.length (dagger p)= -RealProgram.length p := by
  induction p with
  | nil => simp [RealProgram.length,dagger]
  | cons o p ih =>
    rw [show dagger (o::p)=dagger p++[adjOp o] by simp [dagger]]
    have a : shift (adjOp o)= -shift o := by cases o <;> simp [adjOp,shift,phase_neg]
    simp only [RealProgram.length,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,a] at ih ⊢
    rw [ih]; abel

omit [Fintype J] [DecidableEq J] in
theorem length_re (p : List (Op S J)) : (RealProgram.length p).re=0 := by
  induction p with
  | nil => rfl
  | cons o p ih => change (shift o+RealProgram.length p).re=0; simp [shift_re,ih]

theorem imag_star {z : ℂ} (hz : z.re=0) : star z= -z := by apply Complex.ext <;> simp [Complex.star_def,hz]

theorem pair_history (b : Bath J) (d : Cut) (p q : List (Op S J)) :
    (dressed b.μ b.β d 0 p)ᴴ*dressed b.μ b.β d 0 q=dressed b.μ b.β d (RealProgram.length p) (dagger p++q) := by
  simp only [telescope,boost_zero,Matrix.one_mul,zero_add,Matrix.conjTranspose_mul,boost_adj,star_neg,
    imag_star (length_re p),neg_neg]
  have cat : physical b.μ b.β d (dagger p++q)=physical b.μ b.β d (dagger p)*physical b.μ b.β d q := by simp [physical]
  rw [cat,reversed]
  have len : RealProgram.length (dagger p++q)= -RealProgram.length p+RealProgram.length q := by
    simp only [RealProgram.length,List.map_append,List.sum_append]; exact congrArg (·+RealProgram.length q) (reversed_length p)
  rw [len,add_neg_cancel_left]; simp only [Matrix.mul_assoc]

end
end MemoryProofs.ThermalHistories

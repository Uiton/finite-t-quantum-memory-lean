import MemoryProofs.ThermalProtocols
import MemoryProofs.ThermalRepresentation
import MemoryProofs.ReducedLimits

namespace MemoryProofs.SpinInstruments
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.RealProgram
open MemoryProofs.TensorDynamics MemoryProofs.ThermalHistories MemoryProofs.ThermalRepresentation
open MemoryProofs.ReducedChannel MemoryProofs.OperationalLimit MemoryProofs.BranchExpansion
open scoped Matrix.L2OpNorm ComplexConjugate Kronecker Topology BigOperators
noncomputable section
variable {S I B D J : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B] [Fintype D] [Fintype J] [DecidableEq J]

def unit (i j : S) : Mat S := fun a c => if a=i then (if c=j then 1 else 0) else 0

omit [Fintype S] in
theorem unit_adj (i j : S) : (unit i j)ᴴ=unit j i := by
  ext a c; by_cases e : a=j <;> by_cases h : c=i <;> simp [unit,Matrix.conjTranspose_apply,e,h]

theorem unit_sum : (∑ a : S, unit a a)=(1:Mat S) := by
  ext i j; simp [Matrix.sum_apply,unit,Matrix.one_apply,eq_comm]

theorem unit_mul (i j k l : S) : unit i j*unit k l=if j=k then unit i l else 0 := by
  ext a c
  by_cases h : a=i <;> by_cases e : j=k <;> simp [Matrix.mul_apply,unit,h,e,eq_comm]

theorem unit_trace (i j : S) : (unit i j).trace=if i=j then 1 else 0 := by
  simp [Matrix.trace,Matrix.diag,unit,eq_comm]

/-- Blocks of a common purification. The outcome and both reservoir indices are discarded. -/
def columns (A : D → I → Mat (S×B)) : Dilation I S (D × B × (S×B)) :=
  fun a i => A a.2.1 i (a.1,a.2.2.1) a.2.2.2

theorem selected (X Y : Mat (S×B)) (a c : S) :
    (Xᴴ*system B (unit c a)*Y).trace=∑ e : B, ∑ q : S×B, Y (a,e) q*conj (X (c,e) q) := by
  change (Xᴴ*(unit c a ⊗ₖ (1:Mat B))*Y).trace=_
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Complex.star_def,Matrix.kronecker_apply,unit,Matrix.one_apply,ite_mul,mul_ite,mul_zero,
    zero_mul,one_mul,mul_one,sum_ite_irrel,sum_ite_eq,sum_ite_eq',mem_univ,if_true,sum_const_zero]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]; apply sum_congr rfl; intro e _
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  ring

omit [Fintype I] [DecidableEq I] in
theorem entry (A : D → I → Mat (S×B)) (i j : I) (a c : S) :
    reduced (columns A) i j a c=∑ m, ((A m j)ᴴ*system B (unit c a)*A m i).trace := by
  simp only [selected,reduced,cross,columns,Fintype.sum_prod_type]

omit [Fintype I] [DecidableEq I] in
theorem trace_sum (A : D → I → Mat (S×B)) (i j : I) :
    (∑ a, reduced (columns A) i j a a)=∑ m, ((A m j)ᴴ*A m i).trace := by
  simp_rw [entry]
  rw [sum_comm]; apply sum_congr rfl; intro m _
  rw [← Matrix.trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,← map_sum,unit_sum,map_one,Matrix.mul_one]

omit [DecidableEq S] [DecidableEq B] in
theorem rotate (U T R P O : Mat (S×B)) :
    ((U*T*P)ᴴ*O*(U*R*P)).trace=(P*Pᴴ*(Tᴴ*Uᴴ*O*U*R)).trace := by
  simp only [Matrix.conjTranspose_mul,← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ P]; simp only [Matrix.mul_assoc]

/-- Spin isometries and physical chip-bath holds, in matrix-product order. -/
inductive Stage (S J : Type*) [Fintype S] [DecidableEq S] where
  | pulse (H : Device S J) (t : ℝ)
  | gate (V : Mat S) (gram : Vᴴ*V=1)
def stage : Stage S J → Op S J
  | .pulse H t => .evolve H t
  | .gate V _ => .spin V
def fleet (l : List (Stage S J)) := l.map stage

theorem unitary (b : Bath J) (d : Cut) (l : List (Stage S J)) :
    let U := physical b.μ b.β d (fleet l)
    Uᴴ*U=1 := by
  have one (z : Stage S J) : (matrix b.μ b.β d (stage z))ᴴ*matrix b.μ b.β d (stage z)=1 := by
    cases z with
    | pulse H t =>
      simp only [stage,matrix,heat_adj _ (joint_herm b d H),star_neg,star_phase,neg_neg,BathFrames.heat_add,
        add_neg_cancel,BathFrames.heat_zero]
    | gate V h =>
      change (V ⊗ₖ (1:Mat (Box J d)))ᴴ*(V ⊗ₖ 1)=1
      rw [CarrierSwap.adj_tensor,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,h,Matrix.one_mul,Matrix.one_kronecker_one]
  induction l with
  | nil => simp [fleet,physical]
  | cons z l ih =>
    simp only [fleet,physical,List.map_cons,List.prod_cons,Matrix.conjTranspose_mul] at ih ⊢
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ _ (matrix b.μ b.β d (stage z)),one,Matrix.mul_one,ih]

def loop (l : List (Op S J)) (T R O : Mat S) := [.spin Tᴴ]++dagger l++[.spin O]++l++[.spin R]

omit [Fintype J] [DecidableEq J] in
theorem loop_length (l : List (Op S J)) (T R O : Mat S) : RealProgram.length (loop l T R O)=0 := by
  have cat (p q : List (Op S J)) : RealProgram.length (p++q)=RealProgram.length p+RealProgram.length q := by
    simp [RealProgram.length]
  simp only [loop,cat,reversed_length,show ∀ X : Mat S, RealProgram.length ([.spin X] : List (Op S J))=0 from fun _ => by simp [RealProgram.length,shift]]
  abel

theorem loop_matrix (b : Bath J) (d : Cut) (l : List (Op S J)) (T R O : Mat S) :
    physical b.μ b.β d (loop l T R O)=
      (system (Box J d) T)ᴴ*(physical b.μ b.β d l)ᴴ*system _ O*physical b.μ b.β d l*system _ R := by
  have cat (p q : List (Op S J)) : physical b.μ b.β d (p++q)=physical b.μ b.β d p*physical b.μ b.β d q := by simp [physical]
  simp only [loop,cat,reversed]
  have s (X : Mat S) : physical b.μ b.β d [.spin X]=system (Box J d) X := by simp [physical,matrix]
  simp only [s]; rw [show (system (Box J d) T)ᴴ=system (Box J d) Tᴴ by
    change (T ⊗ₖ (1:Mat (Box J d)))ᴴ=_; rw [CarrierSwap.adj_tensor,Matrix.conjTranspose_one]; rfl]

end
end MemoryProofs.SpinInstruments

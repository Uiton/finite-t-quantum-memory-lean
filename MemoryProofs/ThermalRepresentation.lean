import MemoryProofs.ThermalHistories

namespace MemoryProofs.ThermalRepresentation
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.BathFrames
open MemoryProofs.BranchExpansion MemoryProofs.RealProgram MemoryProofs.TensorDynamics MemoryProofs.ThermalHistories
open scoped Matrix.L2OpNorm Kronecker Topology BigOperators ComplexConjugate
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

abbrev HS (I : Type*) [Fintype I] := EuclideanSpace ℂ (I × I)
def flatten {I : Type*} [Fintype I] (A : Mat I) : HS I :=
  (EuclideanSpace.equiv (I × I) ℂ).symm fun i => A i.1 i.2

theorem inner_flat {I : Type*} [Fintype I] (A B : Mat I) :
    inner (𝕜 := ℂ) (flatten A) (flatten B)=(Aᴴ*B).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ q : I × I, B q.1 q.2*conj (A q.1 q.2))=_
  simp only [Fintype.sum_prod_type,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
  rw [Finset.sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; simp [mul_comm]

def rootWeight (b : Bath J) (d : Cut) : Mat (S × Box J d) :=
  ((Real.sqrt (CleanPetz.freeZ J b.β d.1 (d.2+1)):ℂ)⁻¹) • boost S J d (-(b.β:ℂ)/2)

theorem weight_square (b : Bath J) (d : Cut) :
    rootWeight (S := S) b d*(rootWeight (S := S) b d)ᴴ=
      (ReverseWords.bathHeat J b.β d.1 (d.2+1)).trace⁻¹ •
        ((1:Mat S) ⊗ₖ ReverseWords.bathHeat J b.β d.1 (d.2+1)) := by
  let Z := CleanPetz.freeZ J b.β d.1 (d.2+1)
  have pos : 0<Z := SpinPartition.bathZ_pos (PhysicalBank.energy (J := J) d.1 (d.2+1)) b.β
  have sq : ((Real.sqrt Z:ℂ)*(Real.sqrt Z:ℂ))=(Z:ℂ) := by exact_mod_cast Real.mul_self_sqrt pos.le
  rw [rootWeight,Matrix.conjTranspose_smul,boost_adj,Matrix.smul_mul,Matrix.mul_smul,smul_smul,boost_add,CleanPetz.free_trace]
  simp only [star_inv₀,star_div₀,star_neg,Complex.star_def,Complex.conj_ofReal,map_ofNat]
  change ((Real.sqrt Z:ℂ)⁻¹*(Real.sqrt Z:ℂ)⁻¹) • boost S J d (-(b.β:ℂ)/2 + -(b.β:ℂ)/2)=_
  rw [← mul_inv, sq, show -(b.β:ℂ)/2 + -(b.β:ℂ)/2= -(b.β:ℂ) by ring]; rfl

theorem weighted_inner (b : Bath J) (d : Cut) (A B : Mat (S × Box J d)) :
    inner (𝕜 := ℂ) (flatten (A*rootWeight b d)) (flatten (B*rootWeight b d))=evalBox b.μ b.β d 1 [] (Aᴴ*B) := by
  let P := rootWeight (S := S) b d
  rw [inner_flat,Matrix.conjTranspose_mul]
  change (Pᴴ*Aᴴ*(B*P)).trace=_
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ P]
  simp only [← Matrix.mul_assoc]
  rw [show P*Pᴴ=_ from weight_square (S := S) b d,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  simp only [evalBox,PhysicalBank.product,List.map_nil,List.prod_nil,Matrix.mul_one,div_eq_inv_mul,
    Matrix.mul_assoc]

def finiteVector (b : Bath J) (d : Cut) (p : List (Op S J)) := flatten (dressed b.μ b.β d 0 p * rootWeight b d)
def kernel (b : Bath J) (p q : List (Op S J)) := value b.μ b.β (RealProgram.length p) (dagger p++q) 1 []

theorem gram_limit (b : Bath J) (p q : List (Op S J)) :
    Tendsto (fun d => inner (𝕜 := ℂ) (finiteVector b d p) (finiteVector b d q)) atTop (𝓝 (kernel b p q)) := by
  simp only [finiteVector,weighted_inner,pair_history]
  exact (tracks b.μ b.β b.beta_pos b.nonneg b.mass b.support b.anchor (RealProgram.length p) (length_re p) (dagger p++q)).converges 1 [] (by simp [strip])

def gram (S : Type*) [Fintype S] [DecidableEq S] (b : Bath J) : CyclicHilbert.Gram (List (Op S J)) :=
  CyclicHilbert.fromLimit atTop (finiteVector b) (kernel b) (gram_limit b)
abbrev Space (S : Type*) [Fintype S] [DecidableEq S] (b : Bath J) := CyclicHilbert.Space (gram S b)
def ket (b : Bath J) (p : List (Op S J)) : Space S b := CyclicHilbert.ket (gram S b) p

theorem overlap (b : Bath J) (p q : List (Op S J)) :
    inner (𝕜 := ℂ) (ket b p) (ket b q)=kernel b p q := CyclicHilbert.gram_ket (gram S b) p q

end
end MemoryProofs.ThermalRepresentation

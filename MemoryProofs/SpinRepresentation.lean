import MemoryProofs.ContinuumDynamics
import MemoryProofs.SpinInstruments
namespace MemoryProofs.SpinRepresentation
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.RealProgram
open MemoryProofs.ThermalHistories MemoryProofs.ThermalRepresentation MemoryProofs.TensorDynamics
open MemoryProofs.ThermalUnitary MemoryProofs.CyclicHilbert
open scoped Matrix.L2OpNorm Topology InnerProductSpace Kronecker BigOperators
noncomputable section
variable {S B J : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
variable (b : Bath J)
def slice (v : HS (S×B)) (r : B) (q : S×B) : EuclideanSpace ℂ S :=
  (EuclideanSpace.equiv S ℂ).symm (fun i => v ((i,r),q))
def leftOp (X : Mat S) : HS (S×B) →ₗ[ℂ] HS (S×B) where
  toFun v := (EuclideanSpace.equiv _ ℂ).symm (fun y => ∑ j, X y.1.1 j*v ((j,y.1.2),y.2))
  map_add' u v := by ext y; change (∑ j : S, X y.1.1 j*(u ((j,y.1.2),y.2)+v ((j,y.1.2),y.2)))=_; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by ext y; change (∑ j, X y.1.1 j*(c*v _))=c*∑ j, X y.1.1 j*v _; rw [Finset.mul_sum]; apply sum_congr rfl; intro j _; ring

theorem square {A : Type*} [Fintype A] (v : EuclideanSpace ℂ A) : ‖v‖^2=∑ i, ‖v i‖^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt]; positivity
omit [DecidableEq S] [DecidableEq B] in
theorem split (v : HS (S×B)) : ‖v‖^2=∑ r : B, ∑ q : S×B, ‖slice v r q‖^2 := by
  simp only [square,Fintype.sum_prod_type]
  change (∑ i : S, ∑ r : B, ∑ a : S, ∑ c : B, ‖v ((i,r),(a,c))‖^2)=
    ∑ r : B, ∑ a : S, ∑ c : B, ∑ i : S, ‖v ((i,r),(a,c))‖^2
  rw [sum_comm]; apply sum_congr rfl; intro r _; rw [sum_comm]; apply sum_congr rfl; intro a _; exact sum_comm

omit [DecidableEq B] in
theorem left_bound (X : Mat S) (v : HS (S×B)) : ‖leftOp X v‖≤‖X‖*‖v‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  rw [mul_pow,split,split,Finset.mul_sum]
  apply sum_le_sum; intro r _; rw [Finset.mul_sum]; apply sum_le_sum; intro q _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec X (slice v r q)) 2

theorem finite_left (d : Cut) (X : Mat S) (p : List (Op S J)) :
    leftOp X (finiteVector b d p)=finiteVector b d (.spin X::p) := by
  have f : amplitude b d (.spin X::p)=system (Box J d) X*amplitude b d p := by simp [amplitude,dressed,step,shift,Matrix.mul_assoc]
  change leftOp X (flatten (amplitude b d p))=flatten (amplitude b d (.spin X::p)); rw [f]
  ext y; rcases y with ⟨⟨i,r⟩,q⟩
  change (∑ k, X i k*amplitude b d p (k,r) q)=((X ⊗ₖ (1:Mat (Box J d)))*amplitude b d p) (i,r) q
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,ite_mul,mul_ite]

theorem root_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (z : F) : √(inner (𝕜 := ℂ) z z).re=‖z‖ := by
  rw [show (inner (𝕜 := ℂ) z z).re=‖z‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm,Real.sqrt_sq (norm_nonneg _)]

theorem norm_limit {A : Type*} (p : A → List (Op S J)) (x : A →₀ ℂ) :
    Tendsto (fun d => ‖Finsupp.linearCombination ℂ (fun i => finiteVector b d (p i)) x‖) atTop
      (𝓝 ‖Finsupp.linearCombination ℂ (fun i => ThermalRepresentation.ket b (p i)) x‖) := by
  have h := form_limit (l := atTop) (fun d i j => inner (𝕜 := ℂ) (finiteVector b d (p i)) (finiteVector b d (p j)))
    (fun i j => inner (𝕜 := ℂ) (ThermalRepresentation.ket b (p i)) (ThermalRepresentation.ket b (p j)))
    (fun i j => by dsimp only; rw [overlap]; exact gram_limit b _ _) x x
  simp only [form_gram] at h
  have r := (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp h
  simp only [Function.comp_def] at r
  rw [root_norm (Finsupp.linearCombination ℂ (fun i => ThermalRepresentation.ket b (p i)) x)] at r
  exact r.congr (fun d => root_norm (Finsupp.linearCombination ℂ (fun i => finiteVector b d (p i)) x))

theorem cap (X : Mat S) (x : Vector (gram S b)) :
    ‖Finsupp.linearCombination ℂ (fun p => ThermalRepresentation.ket b (.spin X::p)) x‖≤‖X‖*‖x‖ := by
  have a := norm_limit b (fun p => Op.spin X::p) x
  have c := norm_limit b id x
  have e (d : Cut) : Finsupp.linearCombination ℂ (fun p => finiteVector b d (.spin X::p)) x=
      leftOp X (Finsupp.linearCombination ℂ (finiteVector b d) x) := by
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,finite_left]
  have hh := le_of_tendsto_of_tendsto' a (c.const_mul ‖X‖) (fun d => (e d) ▸ left_bound X _)
  change _≤‖X‖*‖Finsupp.linearCombination ℂ (CyclicHilbert.ket (gram S b)) x‖ at hh
  simpa only [CyclicHilbert.total,CyclicHilbert.embed,UniformSpace.Completion.coe_toComplL,UniformSpace.Completion.norm_coe] using hh

def spin (X : Mat S) : ThermalRepresentation.Space S b →L[ℂ] ThermalRepresentation.Space S b :=
  CyclicActions.extend (gram S b) (fun p => ThermalRepresentation.ket b (.spin X::p)) ‖X‖ (cap b X)
theorem on_ket (X : Mat S) (p : List (Op S J)) :
    spin b X (ThermalRepresentation.ket b p)=ThermalRepresentation.ket b (.spin X::p) := CyclicActions.extend_ket _ _ _ _ _

end
end MemoryProofs.SpinRepresentation

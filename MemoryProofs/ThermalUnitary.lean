import MemoryProofs.ThermalRepresentation
import MemoryProofs.CyclicActions

namespace MemoryProofs.ThermalUnitary
open Matrix Filter Finset MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.RealProgram
open MemoryProofs.ThermalHistories MemoryProofs.ThermalRepresentation MemoryProofs.BathFrames MemoryProofs.BranchExpansion
open scoped Matrix.L2OpNorm InnerProductSpace Topology Kronecker
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable (b : Bath J) (H : Device S J)

def amplitude (d : Cut) (p : List (Op S J)) := dressed b.μ b.β d 0 p*rootWeight b d
theorem root_comm (d : Cut) (z : ℂ) : boost S J d z*rootWeight b d=rootWeight b d*boost S J d z := by
  rw [rootWeight,Matrix.mul_smul,Matrix.smul_mul,boost_add,boost_add,add_comm z]

theorem amplitude_step (d : Cut) (t : ℝ) (p : List (Op S J)) : amplitude b d (.evolve H t::p)=
    matrix b.μ b.β d (.evolve H t)*amplitude b d p*boost S J d (phase t) := by
  simp only [amplitude,telescope,zero_add,boost_zero,Matrix.one_mul,physical,List.map_cons,List.prod_cons,
    RealProgram.length,List.sum_cons,shift,neg_add_rev,neg_neg]
  simp only [Matrix.mul_assoc]
  rw [← root_comm,← Matrix.mul_assoc (boost S J d (-_)),boost_add]

theorem finite_group (d : Cut) (s t : ℝ) (p : List (Op S J)) :
    finiteVector b d (.evolve H s::.evolve H t::p)=finiteVector b d (.evolve H (s+t)::p) := by
  change flatten (amplitude b d _)=flatten (amplitude b d _)
  rw [amplitude_step,amplitude_step,amplitude_step]
  let U (r : ℝ) := matrix b.μ b.β d (.evolve H r)
  let R (r : ℝ) := boost S J d (phase r)
  have u : U s*U t=U (s+t) := by
    dsimp only [U,matrix]; rw [heat_add,phase_add,neg_add]
  have r : R t*R s=R (s+t) := by
    dsimp only [R]; rw [boost_add,phase_add,add_comm]
  change flatten (U s*(U t*amplitude b d p*R t)*R s)=flatten (U (s+t)*amplitude b d p*R (s+t))
  rw [← u,← r]; simp only [Matrix.mul_assoc]

theorem finite_zero (d : Cut) (p : List (Op S J)) : finiteVector b d (.evolve H 0::p)=finiteVector b d p := by
  change flatten (amplitude b d _)=flatten (amplitude b d _)
  simp [amplitude_step,matrix,phase,heat_zero,boost_zero]

theorem finite_inner (d : Cut) (t : ℝ) (p q : List (Op S J)) :
    inner (𝕜 := ℂ) (finiteVector b d (.evolve H t::p)) (finiteVector b d (.evolve H t::q))=
      inner (𝕜 := ℂ) (finiteVector b d p) (finiteVector b d q) := by
  let U := matrix b.μ b.β d (.evolve H t)
  let R := boost S J d (phase t)
  have u : Uᴴ*U=1 := by simp only [U,matrix,heat_adj _ (joint_herm b d H),star_neg,star_phase,neg_neg,heat_add,add_neg_cancel,heat_zero]
  have r : R*Rᴴ=1 := by simp only [R,boost_adj,star_phase,boost_add,add_neg_cancel,boost_zero]
  change inner (𝕜 := ℂ) (flatten (amplitude b d _)) (flatten (amplitude b d _))=inner (𝕜 := ℂ) (flatten (amplitude b d p)) (flatten (amplitude b d q))
  rw [amplitude_step,amplitude_step,inner_flat,inner_flat]
  change ((U*amplitude b d p*R)ᴴ*(U*amplitude b d q*R)).trace=_
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.trace_mul_comm _ R]
  simp only [← Matrix.mul_assoc]
  rw [r,Matrix.one_mul,Matrix.mul_assoc (amplitude b d p)ᴴ,u,Matrix.mul_one]

theorem equal_ket {p q : List (Op S J)} (e : ∀ d, finiteVector b d p=finiteVector b d q) : ket b p=ket b q := by
  have eq (r : List (Op S J)) : inner (𝕜 := ℂ) (ket b p) (ket b r)=inner (𝕜 := ℂ) (ket b q) (ket b r) := by
    rw [overlap,overlap]
    exact tendsto_nhds_unique ((gram_limit b p r).congr (fun d => congrArg (fun x => inner (𝕜 := ℂ) x (finiteVector b d r)) (e d))) (gram_limit b q r)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_right,inner_sub_left,eq,sub_self]

theorem preserves (t : ℝ) (p q : List (Op S J)) :
    inner (𝕜 := ℂ) (ket b (.evolve H t::p)) (ket b (.evolve H t::q))=(gram S b).kernel p q := by
  rw [overlap]
  exact tendsto_nhds_unique ((gram_limit b _ _).congr (fun d => finite_inner b H d t p q)) (gram_limit b p q)

def evolution (t : ℝ) : Space S b →L[ℂ] Space S b :=
  CyclicActions.lift (gram S b) (fun p => ket b (.evolve H t::p)) (preserves b H t)

theorem on_ket (t : ℝ) (p : List (Op S J)) : evolution b H t (ket b p)=ket b (.evolve H t::p) :=
  CyclicActions.lift_ket (gram S b) _ (preserves b H t) p
theorem isometric (t : ℝ) (x : Space S b) : ‖evolution b H t x‖=‖x‖ :=
  CyclicActions.lift_isometry (gram S b) _ (preserves b H t) x

theorem group (s t : ℝ) : (evolution b H s).comp (evolution b H t)=evolution b H (s+t) := by
  apply CyclicActions.ext_ket (gram S b); intro p
  change evolution b H s (evolution b H t (ket b p))=evolution b H (s+t) (ket b p)
  simp only [on_ket]; exact equal_ket b (fun d => finite_group b H d s t p)

theorem zero : evolution b H 0=ContinuousLinearMap.id ℂ _ := by
  apply CyclicActions.ext_ket (gram S b); intro p
  change evolution b H 0 (ket b p)=ket b p
  rw [on_ket]; exact equal_ket b (fun d => finite_zero b H d p)

end
end MemoryProofs.ThermalUnitary

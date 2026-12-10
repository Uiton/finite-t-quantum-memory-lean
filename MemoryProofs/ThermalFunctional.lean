import MemoryProofs.GibbsVectorBounds
import MemoryProofs.SpinRepresentation
import Mathlib.Analysis.InnerProductSpace.Dual

namespace MemoryProofs.ThermalFunctional
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.RealProgram
open MemoryProofs.ThermalHistories MemoryProofs.ThermalRepresentation MemoryProofs.GibbsVectorBounds
open scoped InnerProductSpace Matrix.L2OpNorm Topology BigOperators
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable (b : Bath J) (H : Device S J)
variable (moment : ∀ j, Integrable (fun w => Real.exp ((2*b.β)*w)) (b.μ j))

include moment in
theorem bounded : ∃ C : ℝ, ∀ v : CyclicHilbert.Vector (gram S b), ‖Finsupp.linearCombination ℂ (response b H) v‖≤C*‖v‖ := by
  obtain ⟨C,hC,cap⟩ := uniform b H moment
  refine ⟨C,?_⟩; intro v
  let q := fun d => Finsupp.linearCombination ℂ (finiteVector b d) v
  have cv : Tendsto (fun d => inner (𝕜 := ℂ) (witness b H d) (q d)) atTop
      (𝓝 (Finsupp.linearCombination ℂ (response b H) v)) := by
    simp only [q,Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,inner_smul_right,smul_eq_mul]
    exact tendsto_finset_sum _ fun p _ => (response_limit b H p).const_mul _
  have norms : Tendsto (fun d => ‖q d‖) atTop (𝓝 ‖v‖) := by
    have h := SpinRepresentation.norm_limit b id v
    change Tendsto (fun d => ‖q d‖) _ (𝓝 ‖Finsupp.linearCombination ℂ (CyclicHilbert.ket (gram S b)) v‖) at h
    simpa only [CyclicHilbert.total,CyclicHilbert.embed,UniformSpace.Completion.coe_toComplL,UniformSpace.Completion.norm_coe] using h
  exact le_of_tendsto_of_tendsto' cv.norm (norms.const_mul C) (fun d => (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (cap d) (norm_nonneg _)))

def functional : Space S b →L[ℂ] ℂ :=
  CyclicActions.extend (gram S b) (response b H) (bounded b H moment).choose (bounded b H moment).choose_spec
def riesz : Space S b := (InnerProductSpace.toDual ℂ (Space S b)).symm (functional b H moment)

theorem pairing (p : List (Op S J)) : inner (𝕜 := ℂ) (riesz b H moment) (ket b p)=response b H p := by
  rw [riesz,InnerProductSpace.toDual_symm_apply]
  exact CyclicActions.extend_ket _ _ _ _ _

/-- The interacting Gibbs preparation is evaluated on the same thermal representation
as the clean channel. The Riesz vector represents a functional of the history ket. -/
theorem exact_equilibrium [Nonempty S] (p : List (Op S J)) (loop : RealProgram.length p=0) :
    let F := fun d => ReservoirChannels.heatState b H d
    let Z := GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum b.μ b.β) b.β
    Tendsto (fun d => (F d*physical b.μ b.β d p).trace/(F d).trace) atTop
      (𝓝 (inner (𝕜 := ℂ) (riesz b H moment) (ket b p)/Z)) := by
  dsimp only; rw [pairing]
  simpa only [response,map_one,Matrix.one_mul] using ThermalProtocols.equilibrium b.μ b.beta_pos b.nonneg b.mass b.support b.anchor H 1 p loop

theorem normalized [Nonempty S] :
    let Z := GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum b.μ b.β) b.β
    inner (𝕜 := ℂ) (riesz b H moment) (ket b []) / Z=1 := by
  have h := exact_equilibrium b H moment [] (by simp [RealProgram.length])
  have e (d : Cut) : (ReservoirChannels.heatState b H d).trace≠0 := by
    have q : 0<(ReservoirChannels.heatState b H d).trace.re := by
      rw [ReservoirChannels.heatState,ReservoirChannels.joint,DisorderedPartition.spin_trace _ (joint_herm b d H)]; exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
    exact fun eq => by rw [eq,Complex.zero_re] at q; exact (lt_irrefl _ q)
  simp only [physical,List.map_nil,List.prod_nil,Matrix.mul_one,div_self (e _)] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end
end MemoryProofs.ThermalFunctional

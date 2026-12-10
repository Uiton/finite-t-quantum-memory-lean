import MemoryProofs.RealProgram

namespace MemoryProofs.ThermalProtocols
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.BathFrames
open MemoryProofs.BranchExpansion MemoryProofs.ContourBranch MemoryProofs.RealProgram MemoryProofs.TensorDynamics
open scoped Matrix.L2OpNorm BigOperators Kronecker Topology
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] {β v : ℝ}
variable (hp : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v) (pos : ∀ j, ∀ᵐ ω ∂μ j, 0<ω) (j₀ : J)
include hp hv mass pos j₀

theorem clean (X : Mat S) (l : List (Op S J)) (loop : RealProgram.length l=0) :
    Tendsto (fun d : Cut => ((X ⊗ₖ ReverseWords.bathHeat J β d.1 (d.2+1))*physical μ β d l).trace/
      (ReverseWords.bathHeat J β d.1 (d.2+1)).trace) atTop (𝓝 (value μ β 0 l X [])) := by
  have h := (tracks μ β hp hv mass pos j₀ 0 rfl l).converges X [] (by simp [strip])
  simpa only [telescope,loop,zero_add,neg_zero,boost_zero,Matrix.one_mul,Matrix.mul_one,evalBox,
    PhysicalBank.product,List.map_nil,List.prod_nil] using h

theorem dressed_numerator (H : Device S J) (X : Mat S) (l : List (Op S J)) :
    let b := rotated H.spin H.coupling 0 (-1) β hp.le
    let target := integrate b (value μ β 0 l) (X*heat H.spin (-(β:ℂ))) []
    Tendsto (fun d : Cut => ((system (Box J d) X)*heat (GibbsExhaustion.joint H.spin H.coupling μ β d.1 (d.2+1)) (-(β:ℂ))*
      dressed μ β d 0 l).trace/(ReverseWords.bathHeat J β d.1 (d.2+1)).trace) atTop (𝓝 target) := by
  let b := rotated H.spin H.coupling 0 (-1) β hp.le
  let D := fun w : Word J => w=[]
  have fits (w : Word J) (hw : D w) (n : ℕ) (f : Fin n → J) (s : Fin n → ℝ) (ord : OrderedIntegrals.Ordered β s) :
      strip β (w++fields b f s) := by
    change w=[] at hw; subst w; rw [List.nil_append]
    constructor
    · apply List.pairwise_ofFn.mpr; intro i j h
      simpa [b,rotated] using ord.1 h.le
    · intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      simpa [b,rotated] using ord.2 i
  have r := tracks μ β hp hv mass pos j₀ 0 rfl l
  have g := BranchLimit.branch μ β b r fits
  have cv := g.converges (X*heat H.spin (-(β:ℂ))) [] rfl
  apply cv.congr; intro d
  let F := ReverseWords.bathHeat J β d.1 (d.2+1)
  let Q := GibbsExhaustion.joint H.spin H.coupling μ β d.1 (d.2+1)
  have frameEq := framed_dyson H.spin H.coupling μ β d (β:ℂ) (-1) β hp.le
  simp only [mul_neg_one,add_neg_cancel,neg_zero,frame,boost_zero,Matrix.mul_one] at frameEq
  have step : ((X*heat H.spin (-(β:ℂ))) ⊗ₖ F) =
      (X ⊗ₖ F)*(heat H.spin (-(β:ℂ)) ⊗ₖ (1:Mat (Box J d))) := by rw [← Matrix.mul_kronecker_mul,Matrix.mul_one]
  have cancel : (X ⊗ₖ F)*boost S J d (β:ℂ)=system (Box J d) X := by
    change (X ⊗ₖ heat _ (-(β:ℂ)))*((1:Mat S) ⊗ₖ heat (PhysicalBank.free J d.1 (d.2+1)) (β:ℂ))=_
    rw [← Matrix.mul_kronecker_mul,heat_add,neg_add_cancel,heat_zero,Matrix.mul_one]; rfl
  simp only [evalBox,PhysicalBank.product,List.map_nil,List.prod_nil,Matrix.mul_one]
  change (((X*heat H.spin (-(β:ℂ))) ⊗ₖ F)*(dyson b μ β d*dressed μ β d 0 l)).trace/F.trace=_
  rw [step,Matrix.mul_assoc,← Matrix.mul_assoc (heat H.spin (-(β:ℂ)) ⊗ₖ (1:Mat (Box J d))),
    ← frameEq,← Matrix.mul_assoc,← Matrix.mul_assoc,cancel]

theorem equilibrium_numerator (H : Device S J) (X : Mat S) (l : List (Op S J)) (loop : RealProgram.length l=0) :
    let b := rotated H.spin H.coupling 0 (-1) β hp.le
    let target := integrate b (value μ β 0 l) (X*heat H.spin (-(β:ℂ))) []
    Tendsto (fun d : Cut => ((system (Box J d) X)*heat (GibbsExhaustion.joint H.spin H.coupling μ β d.1 (d.2+1)) (-(β:ℂ))*
      physical μ β d l).trace/(ReverseWords.bathHeat J β d.1 (d.2+1)).trace) atTop (𝓝 target) := by
  simpa only [telescope,loop,zero_add,neg_zero,boost_zero,Matrix.one_mul,Matrix.mul_one] using
    dressed_numerator μ hp hv mass pos j₀ H X l

theorem denominator [Nonempty S] (H : Device S J) :
    let z := GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum μ β) β
    0<z.re ∧ Tendsto (fun d : Cut => GibbsExhaustion.relative H.spin H.coupling μ β d.1 (d.2+1)) atTop (𝓝 z) := by
  let δ := ∑ i, |H.spinHerm.eigenvalues i|
  let g := ∑ j, ‖H.coupling j‖
  have size j : ‖H.coupling j‖≤g := single_le_sum (fun i _ => norm_nonneg _) (mem_univ j)
  have floor i : -δ≤H.spinHerm.eigenvalues i := by
    have le : |H.spinHerm.eigenvalues i|≤δ := single_le_sum (f := fun j => |H.spinHerm.eigenvalues j|) (fun j _ => abs_nonneg _) (mem_univ i)
    exact (neg_le_neg le).trans (neg_abs_le _)
  have h := (JointGibbs.partition H.spin H.spinHerm H.coupling μ hp hv mass pos floor
    (show 0≤g from sum_nonneg (fun _ _ => norm_nonneg _)) size j₀).2
  have z := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h)
    (Eventually.of_forall fun d => GibbsExhaustion.finite_lower H.spin H.coupling μ H.spinHerm H.couplingHerm β d.1 d.2)
  exact ⟨(sum_pos (fun i _ => Real.exp_pos (-β*H.spinHerm.eigenvalues i)) univ_nonempty).trans_le z,h⟩

/-- The complex numerator comes from the exact interacting Gibbs state
followed by the actual real-time matrix histories, with no assumption on
their entries or on the existence of a global continuum partition trace. -/
theorem equilibrium [Nonempty S] (H : Device S J) (X : Mat S) (l : List (Op S J)) (loop : RealProgram.length l=0) :
    let b := rotated H.spin H.coupling 0 (-1) β hp.le
    let z := GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum μ β) β
    Tendsto (fun d : Cut =>
      let F := heat (GibbsExhaustion.joint H.spin H.coupling μ β d.1 (d.2+1)) (-(β:ℂ))
      ((system (Box J d) X)*F*physical μ β d l).trace/F.trace) atTop
      (𝓝 (integrate b (value μ β 0 l) (X*heat H.spin (-(β:ℂ))) []/z)) := by
  have den := denominator μ hp hv mass pos j₀ H
  have num := equilibrium_numerator μ hp hv mass pos j₀ H X l loop
  have ne : GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum μ β) β≠0 := fun e => by
    have z := den.1; rw [e,Complex.zero_re] at z; exact (lt_irrefl _ z)
  apply (num.div den.2 ne).congr; intro d
  have nz : (ReverseWords.bathHeat J β d.1 (d.2+1)).trace≠0 := by
    rw [CleanPetz.free_trace]; exact_mod_cast (SpinPartition.bathZ_pos (PhysicalBank.energy (J := J) d.1 (d.2+1)) β).ne'
  change (_/(ReverseWords.bathHeat J β d.1 (d.2+1)).trace)/(_/(ReverseWords.bathHeat J β d.1 (d.2+1)).trace)=_
  exact div_div_div_cancel_right₀ nz _ _

end
end MemoryProofs.ThermalProtocols

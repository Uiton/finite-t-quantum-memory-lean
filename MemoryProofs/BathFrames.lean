import MemoryProofs.ContourBranch

namespace MemoryProofs.BathFrames
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.BranchExpansion
open MemoryProofs.TensorDynamics MemoryProofs.ContourBranch MemoryProofs.LabelledDyson
open scoped Matrix.L2OpNorm BigOperators Kronecker Topology
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

theorem heat_add {I : Type*} [Fintype I] [DecidableEq I] (H : Mat I) (z y : ℂ) : heat H z*heat H y=heat H (z+y) := by
  unfold heat; rw [← Matrix.exp_add_of_commute ℂ _ _ (((Commute.refl H).smul_left z).smul_right y),add_smul]

theorem heat_zero {I : Type*} [Fintype I] [DecidableEq I] (H : Mat I) : heat H 0=1 := by simp [heat]

def boost (S J : Type*) [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] (d : Cut) (z : ℂ) : Mat (S × Box J d) :=
  reservoir S (heat (PhysicalBank.free J d.1 (d.2+1)) z)

theorem boost_add (d : Cut) (z y : ℂ) : boost S J d z*boost S J d y=boost S J d (z+y) := by
  unfold boost; rw [← map_mul,heat_add]

theorem boost_zero (d : Cut) : boost S J d 0=1 := by rw [boost,heat_zero,map_one]

theorem translate_field (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (j : J) (a c : ℂ) :
    let H := PhysicalBank.free J d.1 (d.2+1)
    heat H a*PhysicalBank.insertion μ β d.1 (d.2+1) j c*heat H (-a)=PhysicalBank.insertion μ β d.1 (d.2+1) j (a+c) := by
  dsimp only
  rw [← PhysicalBank.rotate μ β d.1 (d.2+1) j c,← PhysicalBank.rotate μ β d.1 (d.2+1) j (a+c)]
  simp only [← Matrix.mul_assoc,heat_add]
  rw [Matrix.mul_assoc _ (heat _ (-c)),heat_add,show -c+-a= -(a+c) by ring]

def rotated (K : Mat S) (A : J → Mat S) (o z : ℂ) (T : ℝ) (hT : 0≤T) : Branch S J where
  spin j t := heat K (-((t:ℂ)*z))*(z • A j)*heat K ((t:ℂ)*z)
  time t := o-(t:ℂ)*z
  duration := T
  duration_nonneg := hT
  spin_cont _ := (((heat_cont K).comp (Complex.continuous_ofReal.mul (continuous_const (y := z))).neg).mul continuous_const).mul
    ((heat_cont K).comp (Complex.continuous_ofReal.mul (continuous_const (y := z))))
  time_cont := continuous_const.sub (Complex.continuous_ofReal.mul (continuous_const (y := z)))

def shifted (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (o : ℂ) (j : J) :=
  A j ⊗ₖ PhysicalBank.insertion μ β d.1 (d.2+1) j o

theorem kernel_eq (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (d : Cut)
    (o z : ℂ) (T : ℝ) (hT : 0≤T) (j : J) (t : ℝ) :
    translated (z • ForwardGibbs.base (J := J) K d.1 (d.2+1)) (fun j => z • shifted A μ β d o j) j t =
      letter (rotated K A o z T hT) μ β d j t := by
  simp only [translated,shifted]
  rw [show -(z • ForwardGibbs.base (J := J) K d.1 (d.2+1))=(-z) • ForwardGibbs.base (J := J) K d.1 (d.2+1) by rw [neg_smul],
    scaled_prop,scaled_prop,ForwardGibbs.base,free_heat,free_heat,← Matrix.smul_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp only [mul_neg,letter,rotated]
  have e := translate_field μ β d j (-((t:ℂ)*z)) o
  simp only [neg_neg] at e
  rw [e,show -((t:ℂ)*z)+o=o-(t:ℂ)*z by ring]

theorem gauge_base (K : Mat S) (d : Cut) (o : ℂ) :
    boost S J d o*ForwardGibbs.base (J := J) K d.1 (d.2+1)*boost S J d (-o)=ForwardGibbs.base (J := J) K d.1 (d.2+1) := by
  let F := PhysicalBank.free J d.1 (d.2+1)
  have co : Commute (heat F o) F := (Commute.refl F |>.smul_left o).exp_left ℂ
  change boost S J d o*(system _ K+reservoir S F)*boost S J d (-o)=_
  rw [Matrix.mul_add,Matrix.add_mul]
  have spin : boost S J d o*system (Box J d) K=system _ K*boost S J d o := (TensorDynamics.independent K (heat F o)).symm.eq
  rw [spin,Matrix.mul_assoc,boost_add,add_neg_cancel,boost_zero,Matrix.mul_one]
  change _ + reservoir S (heat F o)*reservoir S F*reservoir S (heat F (-o))=_
  rw [← map_mul,← map_mul,co.eq,Matrix.mul_assoc,heat_add,add_neg_cancel,heat_zero,Matrix.mul_one]; rfl

theorem gauge_joint (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (o : ℂ) :
    boost S J d o*GibbsExhaustion.joint K A μ β d.1 (d.2+1)*boost S J d (-o)=
      ForwardGibbs.base K d.1 (d.2+1)+∑ j, shifted A μ β d o j := by
  rw [GibbsExhaustion.joint,Matrix.mul_add,Matrix.add_mul,gauge_base,Finset.mul_sum,Finset.sum_mul]
  apply congrArg (fun B => ForwardGibbs.base (J := J) K d.1 (d.2+1)+B); apply sum_congr rfl; intro j _
  change ((1:Mat S) ⊗ₖ heat (PhysicalBank.free J d.1 (d.2+1)) o) * (A j ⊗ₖ PhysicalBank.insertion μ β d.1 (d.2+1) j 0) * ((1:Mat S) ⊗ₖ heat (PhysicalBank.free J d.1 (d.2+1)) (-o)) = _
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,PhysicalBank.rotate]; rfl

theorem gauge_heat (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (o z : ℂ) :
    heat (ForwardGibbs.base K d.1 (d.2+1)+∑ j, shifted A μ β d o j) z =
      boost S J d o*heat (GibbsExhaustion.joint K A μ β d.1 (d.2+1)) z*boost S J d (-o) := by
  let G := boost S J d o
  have left : boost S J d (-o)*G=1 := by rw [show G=boost S J d o from rfl,boost_add,neg_add_cancel,boost_zero]
  have inv := Matrix.inv_eq_left_inv left
  have unit := (Matrix.isUnit_iff_isUnit_det G).2 (Matrix.isUnit_det_of_left_inverse left)
  rw [← gauge_joint K A μ β d o]
  unfold heat
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← inv,Matrix.exp_conj ℂ G _ unit,inv]

/-- Endpoint convention. Consecutive branches telescope exactly, including
at a spin pulse and along a negative real-time branch. -/
def frame (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (a z : ℂ) (T : ℝ) :=
  boost S J d a * heat (GibbsExhaustion.joint K A μ β d.1 (d.2+1)) ((T:ℂ)*z) * boost S J d (-(a+(T:ℂ)*z))

theorem framed_dyson (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (d : Cut) (a z : ℂ) (T : ℝ) (hT : 0≤T) :
    frame K A μ β d a z T=(heat K ((T:ℂ)*z) ⊗ₖ (1:Mat (Box J d))) * dyson (rotated K A (a+(T:ℂ)*z) z T hT) μ β d := by
  let o := a+(T:ℂ)*z
  let t := (T:ℂ)*z
  let U := ForwardGibbs.base (J := J) K d.1 (d.2+1)
  have sum := (interaction_sum (z • U) (fun j => z • shifted A μ β d o j) hT).tsum_eq
  have kernels : translated (z • U) (fun j => z • shifted A μ β d o j) = letter (rotated K A o z T hT) μ β d :=
    funext (fun j => funext (kernel_eq K A μ β d o z T hT j))
  rw [kernels] at sum
  change dyson (rotated K A o z T hT) μ β d = _ at sum
  rw [sum,show -(z • U)=(-z) • U by rw [neg_smul],← Finset.smul_sum,← smul_add,scaled_prop,scaled_prop,mul_neg]
  change _ = (heat K t ⊗ₖ 1)*(heat U (-t)*heat (U+∑ j, shifted A μ β d o j) t)
  rw [show U=system _ K+reservoir S (PhysicalBank.free J d.1 (d.2+1)) from rfl,free_heat,← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul,heat_add,add_neg_cancel,heat_zero,Matrix.one_mul]
  change _=boost S J d (-t)*heat (ForwardGibbs.base K d.1 (d.2+1)+∑ j, shifted A μ β d o j) t
  rw [gauge_heat,← Matrix.mul_assoc,← Matrix.mul_assoc,boost_add,show -t+o=a by dsimp [o,t]; ring]; rfl

end
end MemoryProofs.BathFrames

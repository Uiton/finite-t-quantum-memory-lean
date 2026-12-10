import MemoryProofs.ReservoirChannels
namespace MemoryProofs.GibbsVectorBounds
open Matrix MeasureTheory Finset Filter MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.EntireWeights
open MemoryProofs.RealProgram MemoryProofs.ThermalHistories MemoryProofs.ThermalRepresentation MemoryProofs.TensorReservoir
open MemoryProofs.PinnedWick MemoryProofs.ContourLimit MemoryProofs.TensorDynamics MemoryProofs.BranchExpansion
open MemoryProofs.BathFrames MemoryProofs.ContourBranch
open scoped Matrix.L2OpNorm Topology Kronecker InnerProductSpace BigOperators
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable (b : Bath J)

def Zone (D : ℝ) (w : Word J) := ∀ x∈w, x.2.re∈Set.Icc 0 D

theorem wide {D : ℝ} (hD : 0≤D) (moment : ∀ j, Integrable (fun w => Real.exp (D*w)) (b.μ j)) :
    Tracks b.μ b.β (Zone D) (fun _ => 1) (vacuum (S := S) b.μ b.β) := by
  let v := ∑ j, ∫ w, Real.exp (D*w) ∂b.μ j
  have hv : 0≤v := sum_nonneg (fun j _ => integral_nonneg (fun _ => (Real.exp_pos _).le))
  have mass j : (∫ w, Real.exp (D*w) ∂b.μ j)≤v := single_le_sum (f := fun j => ∫ w, Real.exp (D*w) ∂b.μ j) (fun j _ => integral_nonneg (fun _ => (Real.exp_pos _).le)) (mem_univ j)
  have pair (w : Word J) (hw : Zone D w) (j : J) (i l : Fin (Modes.letters w j).length) :
      -D≤((TensorReservoir.times id w j i)-(TensorReservoir.times id w j l)).re ∧ ((TensorReservoir.times id w j i)-(TensorReservoir.times id w j l)).re≤D := by
    have r (k : Fin (Modes.letters w j).length) := hw _ (List.mem_of_mem_filter (List.get_mem _ k))
    change -D≤((Modes.letters w j).get i).2.re-((Modes.letters w j).get l).2.re ∧ _
    change _ ∧ ((Modes.letters w j).get i).2.re-((Modes.letters w j).get l).2.re≤D
    constructor <;> linarith [(r i).1,(r i).2,(r l).1,(r l).2]
  have eq (d : Cut) (X : Mat S) (w : Word J) : evalBox b.μ b.β d X w 1=X.trace*normalizedTensor b.μ b.β id d.1 (d.2+1) w := by
    rw [evalBox,Matrix.mul_one,Matrix.trace_kronecker,mul_div_assoc,← PhysicalBank.normalized]; rfl
  constructor
  · intro a ha; refine ⟨(Fintype.card S)*Real.exp (v*(a⁻¹)^2/2),by positivity,?_⟩; intro d X w hw
    have wordEq : listWord (b.anchor,(0:ℂ)) 0 w.length w.get=w := by simp [listWord]
    have bd := JointBank.normalized_bound b.μ b.beta_pos hv d.1 (Nat.succ_pos d.2) (b.anchor,0) 0 w.length w.get
    rw [wordEq] at bd
    have cap := bd (fun j i l _ => (Complex.re_le_norm _).trans ((SpectralQuadrature.mesh_reverse_bound (b.μ j) b.β D _ hD
      (by simpa using (pair w hw j i l).1) (by simpa using (pair w hw j i l).2) (b.support j) (moment j) d.1).trans (mass j)))
    have h : ‖normalizedTensor b.μ b.β id d.1 (d.2+1) w‖≤Wick.moment v w.length := by
      apply cap.trans; apply ReservoirSeries.word_bound _ _ hv
      · intro i l _; unfold Wick.equalLabel; split_ifs <;> first | exact le_rfl | exact hv
      · intro i l; unfold Wick.equalLabel; split_ifs <;> first | exact le_rfl | exact hv
    rw [eq,norm_mul]
    exact (mul_le_mul (OrderedVolume.trace_bound X) (h.trans (gaussian hv ha _)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · intro X w hw; simp_rw [eq]
    apply JointGibbs.net (fun m k => X.trace*normalizedTensor b.μ b.β id m (k+1) w)
    intro m k hm hk; apply tendsto_const_nhds.mul
    exact JointBank.physical b.μ b.beta_pos b.support w (fun j i l _ => Or.inr ⟨D,hD,(pair w hw j i l).1,
      (pair w hw j i l).2,moment j⟩) m _ hm ((tendsto_add_atTop_nat 1).comp hk)

def density (H : Device S J) (d : Cut) := heat (ReservoirChannels.joint b H d) (-(b.β:ℂ))*boost S J d (b.β:ℂ)
def witness (H : Device S J) (d : Cut) := flatten (density b H d * rootWeight b d)

theorem on_matrix (H : Device S J) (d : Cut) (A : Mat (S×Box J d)) :
    inner (𝕜 := ℂ) (witness b H d) (flatten (A*rootWeight b d))=
    (heat (ReservoirChannels.joint b H d) (-(b.β:ℂ))*A).trace/(ReverseWords.bathHeat J b.β d.1 (d.2+1)).trace := by
  rw [witness,weighted_inner,density,Matrix.conjTranspose_mul,boost_adj,heat_adj (ReservoirChannels.joint b H d) (joint_herm b d H)]
  simp only [star_neg,Complex.star_def,Complex.conj_ofReal,evalBox,PhysicalBank.product,List.map_nil,List.prod_nil,Matrix.mul_one]
  change (boost S J d (-(b.β:ℂ))*(boost S J d (b.β:ℂ)*_*A)).trace/_=_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,boost_add,neg_add_cancel,boost_zero,Matrix.one_mul]

def response (H : Device S J) (p : List (Op S J)) :=
  integrate (rotated H.spin H.coupling 0 (-1) b.β b.beta_pos.le) (value b.μ b.β 0 p) (heat H.spin (-(b.β:ℂ))) []

theorem response_limit (H : Device S J) (p : List (Op S J)) :
    Tendsto (fun d => inner (𝕜 := ℂ) (witness b H d) (finiteVector b d p)) atTop (𝓝 (response b H p)) := by
  simp only [finiteVector,on_matrix]
  simpa only [map_one,Matrix.one_mul] using ThermalProtocols.dressed_numerator b.μ b.beta_pos b.nonneg b.mass b.support b.anchor H 1 p

/-- The second moment in the direction needed to represent the perturbed equilibrium
functional on the free thermal Hilbert space. No cutoff-dependent global partition appears. -/
theorem uniform (H : Device S J) (moment : ∀ j, Integrable (fun w => Real.exp ((2*b.β)*w)) (b.μ j)) :
    ∃ C : ℝ, 0≤C ∧ ∀ d, ‖witness b H d‖≤C := by
  let T := 2*b.β
  have pos : 0≤T := mul_nonneg (by norm_num) b.beta_pos.le
  let B := rotated H.spin H.coupling 0 (-1) T pos
  have fit (w : Word J) (hw : w=[]) (n : ℕ) (l : Fin n → J) (s : Fin n → ℝ) (h : OrderedIntegrals.Ordered T s) :
      Zone T (w++fields B l s) := by
    subst w; intro x hx; rw [List.nil_append] at hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; simpa [B,rotated] using h.2 i
  have g := BranchLimit.branch b.μ b.β B (wide (S := S) b pos moment) fit
  obtain ⟨C,hC,cap⟩ := g.bound 1 (by norm_num)
  let M := ‖heat H.spin (-(T:ℂ))‖*C
  refine ⟨Real.sqrt M,Real.sqrt_nonneg _,?_⟩; intro d
  let Q := ReservoirChannels.joint b H d
  let F := ReverseWords.bathHeat J b.β d.1 (d.2+1)
  have e := on_matrix b H d (density b H d)
  change inner (𝕜 := ℂ) (witness b H d) (witness b H d)=(heat Q (-(b.β:ℂ))*(heat Q (-(b.β:ℂ))*boost S J d (b.β:ℂ))).trace/F.trace at e
  rw [← Matrix.mul_assoc,heat_add,show -(b.β:ℂ)+ -(b.β:ℂ)= -(T:ℂ) by dsimp [T]; push_cast; ring,Matrix.trace_mul_comm] at e
  have frameEq := framed_dyson H.spin H.coupling b.μ b.β d (T:ℂ) (-1) T pos
  simp only [mul_neg_one,add_neg_cancel,neg_zero,frame,boost_zero,Matrix.mul_one] at frameEq
  have sc := cap d (heat H.spin (-(T:ℂ))) [] rfl
  simp only [List.length_nil,weight,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] at sc
  have tens : (heat H.spin (-(T:ℂ)) ⊗ₖ F)=boost S J d (-(b.β:ℂ))*(heat H.spin (-(T:ℂ)) ⊗ₖ (1:Mat (Box J d))) := by
    change _=((1:Mat S) ⊗ₖ F)*(heat H.spin (-(T:ℂ)) ⊗ₖ (1:Mat (Box J d))); rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  simp only [evalBox,PhysicalBank.product,List.map_nil,List.prod_nil,Matrix.mul_one] at sc
  change ‖((heat H.spin (-(T:ℂ)) ⊗ₖ F)*dyson B b.μ b.β d).trace/F.trace‖≤M at sc
  rw [tens,Matrix.mul_assoc,← frameEq,← Matrix.mul_assoc,boost_add,show -(b.β:ℂ)+(T:ℂ)=(b.β:ℂ) by dsimp [T]; push_cast; ring] at sc
  change ‖(boost S J d (b.β:ℂ)*heat Q (-(T:ℂ))).trace/F.trace‖≤M at sc
  rw [← e,inner_self_eq_norm_sq_to_K] at sc
  simp only [norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at sc
  change ‖((‖witness b H d‖:ℝ):ℂ)‖^2≤M at sc
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at sc
  exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg (norm_nonneg _) hC)).mpr sc

end
end MemoryProofs.GibbsVectorBounds

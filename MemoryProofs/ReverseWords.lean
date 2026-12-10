import MemoryProofs.ReverseSpin
import MemoryProofs.CodeWeights
import MemoryProofs.ForwardGibbs

namespace MemoryProofs.ReverseWords
open Matrix MeasureTheory Finset MemoryProofs.Thermal MemoryProofs.BranchExpansion MemoryProofs.Dyson
open MemoryProofs.LabelledDyson MemoryProofs.TensorDynamics
open scoped Kronecker Matrix.L2OpNorm BigOperators ComplexOrder
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

structure Bath (μ : J → Measure ℝ) (β v : ℝ) : Prop where
  beta : 0<β
  nonneg : 0≤v
  support : ∀ j, ∀ᵐ u ∂μ j, 0<u
  integrable : ∀ j, Integrable (fun u => Real.exp (β*u)) (μ j)
  mass : ∀ j, (∫ u, Real.exp (β*u) ∂μ j)≤v

structure Control (H V Q : Mat S) (A : J → Mat S) (β d a : ℝ) : Prop where
  positive : Q.PosSemidef
  ground : Q*H=0
  activity : 0≤a
  drift : ∀ t∈Set.Icc 0 β, ‖ReverseSpin.letter H V t‖≤d
  fields : ∀ j t, t∈Set.Icc 0 β → ‖ReverseSpin.letter H (A j) t‖≤a

def prefactor (Q : Mat S) (d β : ℝ) := Q.trace.re*Real.exp (d*β)

theorem prefactor_nonneg (Q : Mat S) (h : Q.PosSemidef) (d β : ℝ) : 0≤prefactor Q d β := by
  unfold prefactor
  rw [CodeWeights.spectrum_sum Q h.isHermitian]
  exact mul_nonneg (sum_nonneg (fun i _ => h.eigenvalues_nonneg i)) (Real.exp_pos _).le

def slots {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ) := List.ofFn (fun i => (w i,-(s i:ℂ)))

def spin (K Q : Mat S) (A : J → Mat S) (β : ℝ) {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ) :=
  (Q*(Dyson.prop K β*ReverseSpin.word K A w s)).trace

def sample (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ)
    {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ) :=
  spin K Q A β w s*TensorReservoir.rawTensor μ β id m k (slots w s)

def bathHeat (J : Type*) [Fintype J] [DecidableEq J] (β : ℝ) (m k : ℕ) :=
  heat (PhysicalBank.free J m k) (-(β:ℂ))

def weight (Q : Mat S) (β : ℝ) (m k : ℕ) := Q ⊗ₖ ((bathHeat J β m k)^2)

def expansion (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (hp : 0≤β) (m k : ℕ) :=
  heatBranch (ForwardGibbs.base K m k) (ForwardGibbs.coupling A μ β m k) 1 β hp

private theorem translates (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ)
    (m k : ℕ) (j : J) (t : ℝ) :
    translated ((1:ℂ) • ForwardGibbs.base K m k) (fun j => (1:ℂ) • ForwardGibbs.coupling A μ β m k j) j t =
      ReverseSpin.letter K (A j) t ⊗ₖ PhysicalBank.insertion μ β m k j (-(t:ℂ)) := by
  simp only [translated,one_smul,ReverseSpin.letter,ReverseSpin.neg_heat]
  simp only [ReverseSpin.prop_heat,ForwardGibbs.base,free_heat,ForwardGibbs.coupling,← Matrix.mul_kronecker_mul]
  rw [← PhysicalBank.rotate μ β m k j (-(t:ℂ)),neg_neg]

private theorem cancel_free {I : Type*} [Fintype I] [DecidableEq I] (H : Mat I) (t : ℝ) :
    heat H (-(t:ℂ))^2*heat H (t:ℂ)=heat H (-(t:ℂ)) := by
  rw [← ReverseSpin.neg_heat,← ReverseSpin.prop_heat,pow_two,Matrix.mul_assoc]
  rw [show Dyson.prop (-H) t*Dyson.prop H t=1 by simpa only [neg_neg] using cancel_prop (-H) t,Matrix.mul_one]

theorem sample_eq (K Q : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ)
    (m k n : ℕ) (w : Fin n → J) (s : Fin n → ℝ) :
    let U := ForwardGibbs.base (J := J) K m k
    let V := translated ((1:ℂ) • U) (fun j => (1:ℂ) • ForwardGibbs.coupling A μ β m k j)
    PhysicalBank.rawFactor J β m*(weight Q β m k*(Dyson.prop ((1:ℂ) • U) β*
      (List.ofFn (fun i => V (w i) (s i))).prod)).trace = sample K Q A μ β m k w s := by
  let U := ForwardGibbs.base (J := J) K m k
  let V := translated ((1:ℂ) • U) (fun j => (1:ℂ) • ForwardGibbs.coupling A μ β m k j)
  let Sx := ReverseSpin.word K A w s
  let Bx := PhysicalBank.product μ β m k (slots w s)
  have tensor : (List.ofFn (fun i => V (w i) (s i))).prod=Sx ⊗ₖ Bx := by
    let ops := List.ofFn (fun i => (ReverseSpin.letter K (A (w i)) (s i),PhysicalBank.insertion μ β m k (w i) (-(s i:ℂ))))
    simpa only [ops,List.map_ofFn,Function.comp_def,Function.comp_apply,V,U,translates,Sx,
      ReverseSpin.word,Bx,slots,PhysicalBank.product] using TensorDynamics.word ops
  change PhysicalBank.rawFactor J β m*(weight Q β m k*(Dyson.prop ((1:ℂ) • U) β*
    (List.ofFn (fun i => V (w i) (s i))).prod)).trace=_
  rw [tensor,one_smul,ReverseSpin.prop_heat,show U=system _ K+reservoir _ (PhysicalBank.free J m k) by rfl,
    free_heat,weight,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
  unfold bathHeat; rw [← Matrix.mul_assoc _ (heat (PhysicalBank.free J m k) _) _,cancel_free]
  unfold sample spin; rw [← PhysicalBank.raw,ReverseSpin.prop_heat]; exact mul_left_comm _ _ _

omit [Fintype J] [DecidableEq J] in
theorem spin_bound {H V Q : Mat S} {A : J → Mat S} {β d a : ℝ} (ctrl : Control H V Q A β d a)
    (hp : 0≤β) {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ) (mon : Antitone s)
    (inside : ∀ i, s i∈Set.Icc 0 β) : ‖spin (H+V) Q A β w s‖≤prefactor Q d β*a^n := by
  have ground : Q*(-H)=0 := by rw [Matrix.mul_neg,ctrl.ground,neg_zero]
  have eq : Q*ReverseSpin.dressed H V A β w s=Q*(Dyson.prop (H+V) β*ReverseSpin.word (H+V) A w s) := by
    unfold ReverseSpin.dressed
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ReverseSpin.ground_heat (-H) Q ground,Matrix.mul_assoc]
  have pos : 0≤Q.trace.re := by rw [CodeWeights.spectrum_sum Q ctrl.positive.isHermitian]; exact sum_nonneg (fun i _ => ctrl.positive.eigenvalues_nonneg i)
  unfold spin; rw [← eq]
  exact (CodeWeights.weighted_trace Q _ ctrl.positive).trans ((mul_le_mul_of_nonneg_left
    (ReverseSpin.dressed_bound H V A ctrl.activity ctrl.drift ctrl.fields n w s β hp le_rfl mon inside) pos).trans_eq (mul_assoc ..).symm)

theorem sample_bound {H V Q : Mat S} {A : J → Mat S} (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β d a v : ℝ} (bath : Bath μ β v) (ctrl : Control H V Q A β d a) (j₀ : J)
    (m k n : ℕ) (w : Fin n → J) (s : Fin n → ℝ) (mon : Antitone s) (inside : ∀ i, s i∈Set.Icc 0 β) :
    ‖sample (H+V) Q A μ β m k w s‖≤(prefactor Q d β*a^n)*Wick.word (Wick.equalLabel v) n w := by
  let u := fun i => (w i,-(s i:ℂ))
  let l := List.ofFn u
  have bounds (p : J × ℂ) (mem : p∈l) : p.2.re∈Set.Icc (-β) 0 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨neg_le_neg (inside i).2,neg_nonpos.mpr (inside i).1⟩
  have strip (j : J) (i h : Fin (Modes.letters l j).length) (_ : i<h) :
      let z := fun q : Fin (Modes.letters l j).length => ((Modes.letters l j).get q).2
      (-β)≤(z i-z h).re ∧ (z i-z h).re≤β := by
    have b (q : Fin (Modes.letters l j).length) := bounds _ (List.mem_of_mem_filter (List.get_mem _ q))
    dsimp only; simp only [Complex.sub_re]; constructor <;> linarith [(b i).1,(b i).2,(b h).1,(b h).2]
  have b := PhysicalBank.reverse_bound μ bath.beta bath.nonneg bath.beta.le bath.support bath.integrable bath.mass m k (j₀,0) 0 n u (by
    simpa only [TensorReservoir.listWord,List.replicate_zero,List.nil_append,TensorReservoir.times,id_eq,l] using strip)
  unfold sample; rw [← PhysicalBank.raw,norm_mul]
  exact mul_le_mul (spin_bound ctrl bath.beta.le w s mon inside) b (norm_nonneg _)
    (mul_nonneg (prefactor_nonneg Q ctrl.positive d β) (pow_nonneg ctrl.activity _))

end
end MemoryProofs.ReverseWords

import MemoryProofs.ForwardSamples
import MemoryProofs.PhysicalBank
set_option maxHeartbeats 600000

namespace MemoryProofs.ForwardGibbs
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.Dyson MemoryProofs.LabelledDyson
open MemoryProofs.BranchExpansion MemoryProofs.ContourIntegrals MemoryProofs.ForwardSamples
open MemoryProofs.TensorDynamics MemoryProofs.MomentEstimates
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

def base (K : Mat S) (m k : ℕ) :=
  system (PhysicalBank.Config J m k) K + reservoir S (PhysicalBank.free J m k)

def coupling (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (j : J) :=
  A j ⊗ₖ PhysicalBank.insertion μ β m k j 0

def expansion (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (hp : 0≤β) (m k : ℕ) :=
  heatBranch (base K m k) (coupling A μ β m k) (-1) β hp

private theorem neg_prop {I : Type*} [Fintype I] [DecidableEq I] (H : Mat I) (t : ℝ) :
    prop ((-1:ℂ) • H) t=heat H (-(t:ℂ)) := by rw [scaled_prop,mul_neg_one]

private theorem pos_prop {I : Type*} [Fintype I] [DecidableEq I] (H : Mat I) (t : ℝ) :
    prop (-((-1:ℂ) • H)) t=heat H (t:ℂ) := by
  rw [show -((-1:ℂ) • H)=(1:ℂ) • H by simp,scaled_prop,mul_one]

theorem letter (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (j : J) (t : ℝ) :
    translated ((-1:ℂ) • base K m k) (fun j => (-1:ℂ) • coupling A μ β m k j) j t =
      rotated K (-(A j)) t ⊗ₖ PhysicalBank.insertion μ β m k j (t:ℂ) := by
  unfold translated
  rw [neg_prop,pos_prop,base,free_heat,free_heat]
  unfold coupling
  dsimp only
  rw [← Matrix.smul_kronecker (-1:ℂ) (A j) (PhysicalBank.insertion μ β m k j 0),← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,PhysicalBank.rotate]
  simp [rotated,drift]

omit [Fintype J] in
private theorem equal_nonnegative (v : ℝ) (hv : 0≤v) : ∀ n (w : Fin n → J), 0≤Wick.word (Wick.equalLabel v) n w
  | 0,w => by simp [Wick.word]
  | 1,w => by simp [Wick.word]
  | n+2,w => by
    rw [Wick.word]
    apply sum_nonneg; intro j _
    exact mul_nonneg (by unfold Wick.equalLabel; split_ifs <;> first | exact hv | exact le_rfl) (equal_nonnegative v hv n _)

private theorem bath_order (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β v : ℝ} (hp : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v) (j₀ : J) (m k n : ℕ)
    (w : Fin n → J) (s : Fin n → ℝ) (h : Antitone s) (range : ∀ i, s i∈Set.Icc 0 β) :
    let u := List.ofFn (fun i => (w i,(s i:ℂ)))
    ‖PhysicalBank.rawFactor J β m*(heat (PhysicalBank.free J m k) (-(β:ℂ))*PhysicalBank.product μ β m k u).trace‖≤
      Wick.word (Wick.equalLabel v) n w := by
  let a := fun i => (w i,(s i:ℂ))
  let l := List.ofFn a
  have sorted : l.Pairwise (fun (x y : J × ℂ) => y.2.re≤x.2.re) :=
    List.pairwise_ofFn.mpr (fun i j hij => h hij.le)
  have ran (p : J × ℂ) (mem : p∈l) : p.2.re∈Set.Icc 0 β := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem; exact range i
  have strip (j : J) (i l' : Fin (Modes.letters l j).length) (lt : i<l') :
      let z := fun q : Fin (Modes.letters l j).length => ((Modes.letters l j).get q).2
      0≤(z i-z l').re ∧ (z i-z l').re≤β := by
    have order : (Modes.letters l j).Pairwise (fun (x y : J × ℂ) => y.2.re≤x.2.re) :=
      sorted.filter _
    have bounds (q : Fin (Modes.letters l j).length) := ran _ (List.mem_of_mem_filter (List.get_mem _ q))
    have mon := List.pairwise_iff_get.mp order i l' lt
    dsimp only; simp only [Complex.sub_re]; exact ⟨sub_nonneg.mpr mon,sub_le_iff_le_add.mpr (by linarith [(bounds i).2,(bounds l').1])⟩
  have b := PhysicalBank.forward_bound μ hp hv mass m k (j₀,0) 0 n a (by
    simpa only [TensorReservoir.listWord,List.replicate_zero,List.nil_append,TensorReservoir.times,id_eq,l] using strip)
  exact b

def slots {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ) := List.ofFn (fun i => (w i,(s i:ℂ)))

def spin (K : Mat S) (A : J → Mat S) (β : ℝ) {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ) :=
  (drift K β*(List.ofFn (fun i => rotated K (-(A (w i))) (s i))).prod).trace

def sample (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ)
    {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ) :=
  spin K A β w s*TensorReservoir.rawTensor μ β id m k (slots w s)

theorem sample_eq (K : Mat S) (A : J → Mat S) (μ : J → Measure ℝ) (β : ℝ)
    (m k n : ℕ) (w : Fin n → J) (s : Fin n → ℝ) :
    let U := base (J := J) K m k
    let V := translated ((-1:ℂ) • U) (fun j => (-1:ℂ) • coupling A μ β m k j)
    PhysicalBank.rawFactor J β m*(prop ((-1:ℂ) • U) β*(List.ofFn (fun i => V (w i) (s i))).prod).trace =
      sample K A μ β m k w s := by
  dsimp only
  let U := base (J := J) K m k
  let V := translated ((-1:ℂ) • U) (fun j => (-1:ℂ) • coupling A μ β m k j)
  let a := fun i : Fin n => (w i,(s i:ℂ))
  let Sx := (List.ofFn (fun i => rotated K (-(A (w i))) (s i))).prod
  let Bx := PhysicalBank.product μ β m k (List.ofFn a)
  have tensor : (List.ofFn (fun i => V (w i) (s i))).prod=Sx ⊗ₖ Bx := by
    let ops := List.ofFn (fun i => (rotated K (-(A (w i))) (s i),PhysicalBank.insertion μ β m k (w i) (s i:ℂ)))
    have tw := TensorDynamics.word ops
    simpa only [ops,List.map_ofFn,Function.comp_def,Function.comp_apply,V,U,letter,Sx,Bx,a,PhysicalBank.product] using tw
  change PhysicalBank.rawFactor J β m*(prop ((-1:ℂ) • U) β*(List.ofFn (fun i => V (w i) (s i))).prod).trace=_
  rw [tensor,neg_prop,show U=system _ K+reservoir _ (PhysicalBank.free J m k) by rfl,free_heat,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
  unfold sample; rw [← PhysicalBank.raw]; apply mul_left_comm

theorem sample_bound (K : Mat S) (hk : K.IsHermitian) (A : J → Mat S) (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β v δ g : ℝ} (hp : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v)
    (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (size : ∀ j, ‖A j‖≤g) (j₀ : J) (m k n : ℕ) (w : Fin n → J)
    (s : Fin n → ℝ) (mon : Antitone s) (inside : ∀ i, s i∈Set.Icc 0 β) :
    ‖sample K A μ β m k w s‖≤(Fintype.card S*Real.exp (β*δ)*g^n)*Wick.word (Wick.equalLabel v) n w := by
  have sf := spin_word K hk floor (fun j => -(A j)) hg (fun j => by simpa only [norm_neg] using size j) n w s β hp.le mon inside
  have st := (OrderedVolume.trace_bound _).trans (mul_le_mul_of_nonneg_left sf (Nat.cast_nonneg _))
  have bt := bath_order μ hp hv mass j₀ m k n w s mon inside
  unfold sample; rw [← PhysicalBank.raw,norm_mul]
  apply (mul_le_mul st bt (norm_nonneg _) (by positivity)).trans_eq; ring

/-- A genuine coefficient of the full spin--oscillator Gibbs matrix. Scalar
disorder can be included in K exactly. Only the covariance mass, spin spectral
floor and bare coupling norms enter the estimate. -/
theorem history (K : Mat S) (hk : K.IsHermitian) (A : J → Mat S) (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β v δ g : ℝ} (hp : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v)
    (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (size : ∀ j, ‖A j‖≤g) (j₀ : J) (m k n : ℕ) (w : Fin n → J) :
    ‖PhysicalBank.rawFactor J β m*((expansion K A μ β hp.le m k).term ⟨n,w⟩).trace‖ ≤
      coeff β n*((Fintype.card S*Real.exp (β*δ)*g^n)*Wick.word (Wick.equalLabel v) n w) := by
  let U := base (J := J) K m k
  let B := coupling A μ β m k
  let V := translated ((-1:ℂ) • U) (fun j => (-1:ℂ) • B j)
  let c := PhysicalBank.rawFactor J β m
  let test : Mat (S × PhysicalBank.Config J m k) →L[ℝ] ℂ := c • traceMap
  have ctrl := branch (prop ((-1:ℂ) • U) β) V (translated_cont _ _) (⟨n,w⟩ : History J) β hp.le
  apply ctrl test _ (mul_nonneg (by positivity) (equal_nonnegative v hv n w))
  rintro _ ⟨X,hX,rfl⟩
  obtain ⟨s,mon,inside,rfl⟩ := sample_times V n w β hp.le X hX
  change ‖c*(prop ((-1:ℂ) • U) β*(List.ofFn (fun i => V (w i) (s i))).prod).trace‖≤_
  rw [sample_eq K A μ β m k n w s]
  exact sample_bound K hk A μ hp hv mass floor hg size j₀ m k n w s mon inside

theorem order (K : Mat S) (hk : K.IsHermitian) (A : J → Mat S) (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β v δ g : ℝ} (hp : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v)
    (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (size : ∀ j, ‖A j‖≤g) (j₀ : J) (m k n : ℕ) :
    ‖∑ w : Fin n → J, PhysicalBank.rawFactor J β m*((expansion K A μ β hp.le m k).term ⟨n,w⟩).trace‖ ≤
      (Fintype.card S*Real.exp (β*δ))*(coeff (β*g) n*Wick.moment (Fintype.card J*v) n) := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun w _ => history K hk A μ hp hv mass floor hg size j₀ m k n w)).trans_eq
  simp only [← mul_assoc,← Finset.mul_sum,Wick.label_sum,coeff,mul_pow]; ring

/-- Forward Gaussian partition bound with full free normalization. This is
uniform in both mesh and occupation cutoff. The spin Hilbert dimension occurs
once, and the Gaussian exponent grows linearly in the number of field labels. -/
theorem partition_upper (K : Mat S) (hk : K.IsHermitian) (A : J → Mat S) (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β v δ g : ℝ} (hp : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v)
    (floor : ∀ i, -δ≤hk.eigenvalues i) (hg : 0≤g) (size : ∀ j, ‖A j‖≤g) (j₀ : J) (m k : ℕ) :
    ‖PhysicalBank.rawFactor J β m*(heat (base K m k+∑ j, coupling A μ β m k j) (-(β:ℂ))).trace‖ ≤
      (Fintype.card S*Real.exp (β*δ))*Real.exp ((Fintype.card J*v)*(β*g)^2/2) := by
  let E := expansion K A μ β hp.le m k
  let c := PhysicalBank.rawFactor J β m
  let a (q : History J) := c*(E.term q).trace
  let b (n : ℕ) := ∑ w : Fin n → J, a ⟨n,w⟩
  let d : ℝ := Fintype.card S*Real.exp (β*δ)
  let v₀ : ℝ := Fintype.card J*v
  let test : Mat (S × PhysicalBank.Config J m k) →L[ℝ] ℂ := c • traceMap
  have total : HasSum a (c*(heat (base K m k+∑ j, coupling A μ β m k j) (-(β:ℂ))).trace) := by
    have e := E.identity.mapL test
    simpa only [mul_neg_one] using e
  have regroup : (∑' q, a q)=∑' n, b n := by
    rw [total.summable.tsum_sigma]; simp only [tsum_fintype,b]
  have gsum := (Wick.gaussian_sum v₀ (β*g)).mul_left d
  have estimates (n : ℕ) : ‖b n‖≤d*(coeff (β*g) n*Wick.moment v₀ n) :=
    order K hk A μ hp hv mass floor hg size j₀ m k n
  have absum := Summable.of_nonneg_of_le (fun n => norm_nonneg (b n)) estimates gsum.summable
  change ‖c*_‖≤_
  rw [← total.tsum_eq,regroup]
  exact (norm_tsum_le_tsum_norm absum).trans ((absum.tsum_le_tsum estimates gsum.summable).trans_eq gsum.tsum_eq)

end
end MemoryProofs.ForwardGibbs

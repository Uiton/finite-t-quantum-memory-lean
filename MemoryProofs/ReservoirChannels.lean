import MemoryProofs.SpinInstruments
namespace MemoryProofs.ReservoirChannels
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.RealProgram
open MemoryProofs.TensorDynamics MemoryProofs.ThermalHistories MemoryProofs.ThermalRepresentation
open MemoryProofs.ReducedChannel MemoryProofs.OperationalLimit MemoryProofs.BranchExpansion MemoryProofs.SpinInstruments
open scoped Matrix.L2OpNorm Kronecker Topology BigOperators
noncomputable section
variable {S I J D : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype D]

/-- Spin-only encoding of the message into the chip, with a possibly correlated carrier. -/
structure Input (D I S : Type*) [Fintype D] [Fintype S] [DecidableEq S] [DecidableEq I] where
  op : D → I → Mat S
  gram : ∀ i j, (∑ m, (op m j)ᴴ*op m i)=if i=j then 1 else 0

def replace : Input S S S where
  op m i := unit i m
  gram i j := by
    simp only [unit_adj,unit_mul]
    by_cases e : i=j
    · subst j; simp [unit_sum]
    · simp [e,Ne.symm e]

variable (b : Bath J) (K : Input D I S) (l : List (Stage S J))
def amplitudes (d : Cut) (P : Mat (S×Box J d)) (m : D) (i : I) :=
  physical b.μ b.β d (fleet l)*system (Box J d) (K.op m i)*P
def finite (d : Cut) (P : Mat (S×Box J d)) : Channel I S := reduced (columns (amplitudes b K l d P))

omit [Fintype I] in
theorem finite_entry (d : Cut) (P : Mat (S×Box J d)) (i j : I) (a c : S) :
    finite b K l d P i j a c=∑ m, (P*Pᴴ*physical b.μ b.β d (loop (fleet l) (K.op m j) (K.op m i) (unit c a))).trace := by
  rw [finite,entry]; apply sum_congr rfl; intro m _
  simp only [amplitudes,rotate,loop_matrix]

theorem finite_cptp (d : Cut) (P : Mat (S×Box J d)) (normed : (P*Pᴴ).trace=1) :
    CP (finite b K l d P) ∧ TP (finite b K l d P) := by
  refine ⟨ReducedLimits.cp _,?_⟩
  intro i j; change (∑ a, reduced _ i j a a)=_
  rw [SpinInstruments.trace_sum]
  let U := physical b.μ b.β d (fleet l)
  let B := Box J d
  have adj (a : Mat S) : (system B a)ᴴ=system B aᴴ := by
    change (a ⊗ₖ (1:Mat B))ᴴ=_; rw [CarrierSwap.adj_tensor,Matrix.conjTranspose_one]; rfl
  have term (m : D) : ((amplitudes b K l d P m j)ᴴ*amplitudes b K l d P m i).trace=
      (P*Pᴴ*system B ((K.op m j)ᴴ*K.op m i)).trace := by
    change ((U*system B (K.op m j)*P)ᴴ*(U*system B (K.op m i)*P)).trace=_
    have e := rotate U (system B (K.op m j)) (system B (K.op m i)) P 1
    simp only [Matrix.mul_one] at e
    rw [Matrix.mul_assoc _ Uᴴ U,show Uᴴ*U=1 from unitary b d l,Matrix.mul_one,adj,← map_mul] at e
    exact e
  simp_rw [term]; rw [← Matrix.trace_sum,← Matrix.mul_sum,← map_sum,K.gram]
  by_cases e : i=j
  · rw [if_pos e,map_one,Matrix.mul_one,normed,if_pos e]
  · rw [if_neg e,map_zero,Matrix.mul_zero,Matrix.trace_zero,if_neg e]

theorem limit_of_entries (F : Cut → Channel I S) (T : Channel I S)
    (h : ∀ i j a c, Tendsto (fun d => F d i j a c) atTop (𝓝 (T i j a c)))
    (cp : ∀ d, CP (F d) ∧ TP (F d)) :
    CP T ∧ TP T ∧ Tendsto (fun d => diamond (F d-T)) atTop (𝓝 0) := by
  have diag : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id
  have g := cptp_closed (fun n => F (n,n)) T (fun i j a c => (h i j a c).comp diag) (fun n => cp (n,n))
  exact ⟨g.1,g.2,tendsto_iff_seq_tendsto.mpr (fun u hu =>
    diamond_converges (F ∘ u) T (fun i j a c => (h i j a c).comp hu))⟩

def cleanRoot (L : Mat S) (d : Cut) := system (Box J d) L*rootWeight b d
theorem clean_square (L : Mat S) (d : Cut) :
    cleanRoot b L d*(cleanRoot b L d)ᴴ=(ReverseWords.bathHeat J b.β d.1 (d.2+1)).trace⁻¹ •
      ((L*Lᴴ) ⊗ₖ ReverseWords.bathHeat J b.β d.1 (d.2+1)) := by
  rw [cleanRoot,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (rootWeight b d),weight_square,
    Matrix.mul_smul,Matrix.smul_mul]
  change _ • ((L ⊗ₖ (1:Mat (Box J d)))*(_ ⊗ₖ _)*(L ⊗ₖ (1:Mat (Box J d)))ᴴ)=_
  rw [CarrierSwap.adj_tensor,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]

def clean (L : Mat S) : Channel I S := fun i j a c =>
  ∑ m, value b.μ b.β 0 (loop (fleet l) (K.op m j) (K.op m i) (unit c a)) (L*Lᴴ) []

omit [Fintype I] in
theorem clean_entries (L : Mat S) (i j : I) (a c : S) :
    Tendsto (fun d => finite b K l d (cleanRoot b L d) i j a c) atTop (𝓝 (clean b K l L i j a c)) := by
  simp only [finite_entry,clean_square,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,clean]
  apply tendsto_finset_sum; intro m _
  simpa only [div_eq_inv_mul] using ThermalProtocols.clean b.μ b.beta_pos b.nonneg b.mass b.support b.anchor
      (L*Lᴴ) _ (loop_length (fleet l) (K.op m j) (K.op m i) (unit c a))

/-- Whole chip-to-chip channel for a product preparation; both cutoffs leave together.
The number, sign and duration of the coupled pieces are unrestricted. -/
theorem clean_diamond (L : Mat S) (tr : (L*Lᴴ).trace=1) :
    CP (clean b K l L) ∧ TP (clean b K l L) ∧
    Tendsto (fun d => diamond (finite b K l d (cleanRoot b L d)-clean b K l L)) atTop (𝓝 0) := by
  apply limit_of_entries
  · exact clean_entries b K l L
  · intro d; apply finite_cptp
    rw [clean_square,Matrix.trace_smul,smul_eq_mul,Matrix.trace_kronecker,tr,one_mul,CleanPetz.free_trace]
    apply inv_mul_cancel₀; exact_mod_cast (SpinPartition.bathZ_pos (PhysicalBank.energy (J := J) d.1 (d.2+1)) b.β).ne'

def joint (H : Device S J) (d : Cut) := GibbsExhaustion.joint H.spin H.coupling b.μ b.β d.1 (d.2+1)
def heatState (H : Device S J) (d : Cut) := heat (joint b H d) (-(b.β:ℂ))

theorem thermal_factor [Nonempty S] (H : Device S J) (d : Cut) :
    ∃ P : Mat (S×Box J d), P*Pᴴ=(heatState b H d).trace⁻¹ • heatState b H d ∧ (P*Pᴴ).trace=1 := by
  let Q := joint b H d
  have herm : Q.IsHermitian := joint_herm b d H
  let Z := (heat Q (-(b.β:ℂ))).trace.re
  have pos : 0<Z := by
    change 0<(heat Q (-(b.β:ℂ))).trace.re; rw [DisorderedPartition.spin_trace Q herm b.β]
    exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have re : (Z:ℂ)=(heatState b H d).trace := by
    apply Complex.conj_eq_iff_re.mp
    change star (heat Q (-(b.β:ℂ))).trace=_
    rw [← Matrix.trace_conjTranspose,heat_adj Q herm]; simp [Complex.star_def]
  obtain ⟨P,h⟩ := Gibbs.gibbs_factor Q herm.eq b.β Z pos
  have e : (P:Mat (S×Box J d))*(P:Mat (S×Box J d))ᴴ=(heatState b H d).trace⁻¹ • heatState b H d := by
    change _=(heatState b H d).trace⁻¹ • heat Q (-(b.β:ℂ))
    rwa [← re]
  refine ⟨P,e,?_⟩
  rw [e,Matrix.trace_smul,smul_eq_mul,← re]; exact inv_mul_cancel₀ (by exact_mod_cast pos.ne')

def interactingRoot [Nonempty S] (H : Device S J) (d : Cut) := (thermal_factor b H d).choose

def interacting (H : Device S J) : Channel I S := fun i j a c =>
  let r := BathFrames.rotated H.spin H.coupling 0 (-1) b.β b.beta_pos.le
  let z := GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum b.μ b.β) b.β
  ∑ m, ContourBranch.integrate r (value b.μ b.β 0 (loop (fleet l) (K.op m j) (K.op m i) (unit c a)))
    (heat H.spin (-(b.β:ℂ))) []/z

omit [Fintype I] in
theorem interacting_entries [Nonempty S] (H : Device S J) (i j : I) (a c : S) :
    Tendsto (fun d => finite b K l d (interactingRoot b H d) i j a c) atTop (𝓝 (interacting b K l H i j a c)) := by
  simp only [finite_entry,interactingRoot,(thermal_factor b H _).choose_spec.1,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,interacting]
  apply tendsto_finset_sum; intro m _
  simpa only [map_one,Matrix.one_mul,div_eq_inv_mul] using ThermalProtocols.equilibrium b.μ b.beta_pos b.nonneg b.mass b.support b.anchor
    H 1 _ (loop_length (fleet l) (K.op m j) (K.op m i) (unit c a))

/-- The carrier and its bath start in the actual interacting Gibbs state.
Encoding is local to the chip and there is a single bath through all stages. -/
theorem interacting_diamond [Nonempty S] (H : Device S J) :
    CP (interacting b K l H) ∧ TP (interacting b K l H) ∧
    Tendsto (fun d => diamond (finite b K l d (interactingRoot b H d)-interacting b K l H)) atTop (𝓝 0) := by
  apply limit_of_entries
  · exact interacting_entries b K l H
  · intro d; exact finite_cptp b K l d _ (thermal_factor b H d).choose_spec.2

end
end MemoryProofs.ReservoirChannels

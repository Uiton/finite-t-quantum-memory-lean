import MemoryProofs.GaussianFields
import MemoryProofs.StrongThermalGroup

namespace MemoryProofs.ThermalCCR
open Matrix MeasureTheory Finset Filter MemoryProofs.Thermal MemoryProofs.ThermalHistories MemoryProofs.ThermalRepresentation
open MemoryProofs.GaussianVectors MemoryProofs.GaussianFields MemoryProofs.RealProgram
open scoped Topology InnerProductSpace BigOperators
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable (b : Bath J)

abbrev OneParticle := PiLp 2 (fun i : J×Bool => Lp ℂ 2 (b.μ i.1))
def wave (a : J×ℝ) : OneParticle b :=
  (WithLp.equiv 2 _).symm (fun i : J×Bool => if i.1=a.1 then DoubledSpectrum.mode (b.μ i.1) b.β i.2 a.2 else 0)

theorem one_particle (a c : J×ℝ) : inner (𝕜 := ℂ) (wave b a) (wave b c)=contraction b a c := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  change (∑ j : J, ∑ k : Bool, inner (𝕜 := ℂ) (if j=a.1 then DoubledSpectrum.mode (b.μ j) b.β k a.2 else 0)
    (if j=c.1 then DoubledSpectrum.mode (b.μ j) b.β k c.2 else 0))=_
  rw [sum_eq_single a.1]
  · by_cases e : a.1=c.1
    · simp only [if_pos rfl,if_pos e,Fintype.sum_bool,contraction,ContourLimit.independent,TensorReservoir.kernel,id_eq]
      rw [add_comm]; exact DoubledSpectrum.covariance _ _ _ _
    · simp [e,contraction,ContourLimit.independent]
  · intro j _ h; simp [h]
  · simp

def wickKernel (p q : Label S J) :=
  (p.1*q.1ᴴ).trace*WickLists.eval (fun a c : J×ℝ => inner (𝕜 := ℂ) (wave b a) (wave b c)) (p.2++q.2.reverse)

theorem wick_gram (p q : Label S J) :
    inner (𝕜 := ℂ) (bra b p.1 p.2) (bra b q.1 q.2)=wickKernel b p q := by
  rw [gram_pure,wickKernel]
  congr 1
  let w := p.2++q.2.reverse
  let f : J×ℝ → J × ℂ := fun a => (a.1,phase a.2)
  have eq : complexWord w=List.ofFn (f ∘ w.get) := by change w.map f=_; rw [← List.map_ofFn,List.ofFn_get]
  change WickLists.eval _ (complexWord w)=WickLists.eval _ w
  rw [eq,WickLists.eval_ofFn,← Wick.naturality]
  simp only [WickLists.eval,one_particle,contraction,f]

/-- Gram definition of the cyclic Gaussian representation on the doubled
one-particle space, using its covariance alone in every inner product. -/
def gaussian (S : Type*) [Fintype S] [DecidableEq S] : CyclicHilbert.Gram (Label S J) :=
  CyclicHilbert.fromLimit (atTop : Filter ℕ) (fun _ p => bra b p.1 p.2) (wickKernel b)
    (fun p q => (wick_gram b p q) ▸ tendsto_const_nhds)

abbrev Gaussian (S : Type*) [Fintype S] [DecidableEq S] (b : Bath J) := CyclicHilbert.Space (gaussian b S)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
def realization (v : Label S J → E) (h : ∀ p q, inner (𝕜 := ℂ) (v p) (v q)=wickKernel b p q)
    (tot : DenseRange (Finsupp.linearCombination ℂ v)) : Gaussian S b ≃ₗᵢ[ℂ] E := by
  let L := CyclicActions.lift (gaussian b S) v h
  let u : Gaussian S b →ₗᵢ[ℂ] E := ⟨L.toLinearMap,CyclicActions.lift_isometry _ _ h⟩
  have closed := u.isometry.isClosedEmbedding.isClosed_range
  apply LinearIsometryEquiv.ofSurjective u
  intro y; change y∈Set.range u
  apply (closure_minimal (s := Set.range (Finsupp.linearCombination ℂ v)) ?_ closed) (tot y)
  rintro _ ⟨x,rfl⟩
  refine ⟨Finsupp.linearCombination ℂ (CyclicHilbert.ket (gaussian b S)) x,?_⟩
  change L (Finsupp.linearCombination ℂ _ x)=_
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,L,CyclicActions.lift_ket]

theorem realization_ket (v : Label S J → E) (h : ∀ p q, inner (𝕜 := ℂ) (v p) (v q)=wickKernel b p q)
    (tot : DenseRange (Finsupp.linearCombination ℂ v)) (p : Label S J) :
    realization b v h tot (CyclicHilbert.ket (gaussian b S) p)=v p := CyclicActions.lift_ket (gaussian b S) v h p

def identification : Gaussian S b ≃ₗᵢ[ℂ] Space S b :=
  realization b (fun p => bra b p.1 p.2) (wick_gram b) (dense b)
theorem word_image (p : Label S J) : identification b (CyclicHilbert.ket (gaussian b S) p)=bra b p.1 p.2 :=
  realization_ket b _ _ _ _

/-- Explicit unitary conjugation of the microscopic interacting group into the
cyclic representation defined by the doubled waves and their Wick products. -/
def coupled (H : Device S J) (t : ℝ) : Gaussian S b →L[ℂ] Gaussian S b :=
  (identification b).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ThermalUnitary.evolution b H t).comp (identification b).toContinuousLinearEquiv.toContinuousLinearMap)
theorem intertwines (H : Device S J) (t : ℝ) (x : Gaussian S b) :
    identification b (coupled b H t x)=ThermalUnitary.evolution b H t (identification b x) := by
  exact (identification b).apply_symm_apply _

end
end MemoryProofs.ThermalCCR

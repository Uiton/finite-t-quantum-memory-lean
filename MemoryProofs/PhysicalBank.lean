import MemoryProofs.BathMatrices
import MemoryProofs.SpinPartition

namespace MemoryProofs.PhysicalBank
open Finset Matrix MeasureTheory Filter MemoryProofs.Thermal MemoryProofs.BranchExpansion MemoryProofs.Modes
open MemoryProofs.TensorReservoir MemoryProofs.GridBath MemoryProofs.SpectralQuadrature MemoryProofs.ThermalSpectrum
open scoped Matrix.L2OpNorm BigOperators Topology
noncomputable section

variable {J A K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

private theorem split_heat (e : J → K → ℝ) (z : ℂ) :
    heat (MemoryProofs.Diagonal.realDiag (fun x : J → K => ∑ j, e j (x j))) z =
      ModeTensor.tensor (fun j => heat (MemoryProofs.Diagonal.realDiag (e j)) z) := by
  simp only [BoxOscillator.diagonal_heat]
  ext x y; by_cases h : x=y
  · subst y; simp [ModeTensor.tensor,Finset.mul_sum,Complex.exp_sum]
  · obtain ⟨j,ne⟩ := Function.ne_iff.mp h
    rw [Matrix.diagonal_apply_ne _ h]; symm
    apply prod_eq_zero (mem_univ j); exact Matrix.diagonal_apply_ne _ ne

abbrev Config (J : Type*) (m k : ℕ) := J → ModesAt m → Fin k
def energy (m k : ℕ) (x : Config J m k) := ∑ j, BathMatrices.energies (freq m) k (x j)
def free (J : Type*) [Fintype J] [DecidableEq J] (m k : ℕ) :=
  MemoryProofs.Diagonal.realDiag (energy (J := J) m k)
def insertion (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (j : J) (z : ℂ) :=
  ModeTensor.localOp j (BathMatrices.sumField (source (μ j) β m) k z)

theorem centered (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (j : J) (z : ℂ) (x : Config J m k) :
    insertion μ β m k j z x x=0 := by
  rw [insertion,ModeTensor.diag_local,BathMatrices.centered]

theorem bare_hermitian (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (j : J) :
    (insertion μ β m k j 0)ᴴ=insertion μ β m k j 0 := by
  unfold insertion; rw [ModeTensor.local_adjoint]; apply congrArg (ModeTensor.localOp j)
  unfold BathMatrices.sumField; rw [Matrix.conjTranspose_sum]; apply sum_congr rfl; intro b _
  rw [ModeTensor.local_adjoint,BoxOscillator.field_adjoint]
  apply congrArg (fun a => ModeTensor.localOp b (BoxOscillator.field k a))
  apply Prod.ext <;> simp [source,cellField,timed,Complex.star_def,Prod.smul_fst,Prod.smul_snd]

theorem gibbs (β : ℝ) (m k : ℕ) :
    heat (free J m k) (-(β:ℂ))=ModeTensor.tensor (fun _ : J => BathMatrices.weight (boltz β m) k) := by
  change heat (MemoryProofs.Diagonal.realDiag (fun x : Config J m k => ∑ j, BathMatrices.energies (freq m) k (x j))) _=_
  rw [split_heat]; apply congrArg ModeTensor.tensor; funext j
  exact BathMatrices.gibbs_weight (freq m) k β

theorem rotate (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (j : J) (z : ℂ) :
    heat (free J m k) z*insertion μ β m k j 0*heat (free J m k) (-z)=insertion μ β m k j z := by
  unfold free energy insertion ModeTensor.localOp
  rw [split_heat,split_heat,ModeTensor.mul,ModeTensor.mul]
  apply congrArg ModeTensor.tensor; funext i
  by_cases h : j=i
  · subst i; simp only [if_true]; exact BathMatrices.mesh_rotation _ _ _ _ _
  · simp only [if_neg h,Matrix.mul_one,heat]
    rw [← Matrix.exp_add_of_commute ℂ _ _ (((Commute.refl _).smul_left z).smul_right (-z)),← add_smul,
      add_neg_cancel,zero_smul,NormedSpace.exp_zero]

def product (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (w : List (J × ℂ)) :=
  (w.map (fun p => insertion μ β m k p.1 p.2)).prod

def rawFactor (J : Type*) [Fintype J] (β : ℝ) (m : ℕ) : ℂ :=
  (∏ b, ((1-boltz β m b:ℝ):ℂ))^Fintype.card J

omit [Fintype J] in
private theorem site_word (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (w : List (J × ℂ)) (j : J) :
    ((letters w j).map (fun p => BathMatrices.sumField (source (μ j) β m) k p.2)).prod =
      BathMatrices.word (source (μ j) β m) k (letters w j).length (fun i => ((letters w j).get i).2) := by
  unfold BathMatrices.word
  change _=(List.ofFn ((fun p : J × ℂ => BathMatrices.sumField (source (μ j) β m) k p.2) ∘ (letters w j).get)).prod
  rw [← List.map_ofFn,List.ofFn_get]

theorem factorized (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (w : List (J × ℂ)) :
    (heat (free J m k) (-(β:ℂ))*product μ β m k w).trace =
      ∏ j, (BathMatrices.weight (boltz β m) k *
        BathMatrices.word (source (μ j) β m) k (letters w j).length (fun i => ((letters w j).get i).2)).trace := by
  rw [gibbs]
  change (ModeTensor.tensor _ * ModeTensor.word (fun j z => BathMatrices.sumField (source (μ j) β m) k z) w).trace=_
  rw [ModeTensor.weighted]; simp_rw [site_word]

/-- The full-free normalization yields the very same raw words used in the
Gaussian majorant. The prefactor appears once for the entire trace. -/
theorem raw (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (w : List (J × ℂ)) :
    rawFactor J β m*(heat (free J m k) (-(β:ℂ))*product μ β m k w).trace=rawTensor μ β id m k w := by
  rw [factorized]
  unfold rawFactor rawTensor
  rw [show (∏ b, ((1-boltz β m b:ℝ):ℂ))^Fintype.card J=∏ _ : J, (∏ b, ((1-boltz β m b:ℝ):ℂ)) by simp,← prod_mul_distrib]
  exact prod_congr rfl (fun j _ => BathMatrices.raw_words _ _ _ _ _)

/-- Ordinary finite Gibbs normalization, including at the top occupation
boundary, gives the normalized contour word at precisely these two cutoffs. -/
theorem normalized (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (w : List (J × ℂ)) :
    (heat (free J m k) (-(β:ℂ))*product μ β m k w).trace/(heat (free J m k) (-(β:ℂ))).trace =
      normalizedTensor μ β id m k w := by
  rw [factorized,gibbs,ModeTensor.trace,← prod_div_distrib]
  exact prod_congr rfl (fun j _ => BathMatrices.grid_words _ _ _ _ _ _)

variable (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
theorem wick_bound {β v : ℝ} (hβ : 0<β) (hv : 0≤v) (m k : ℕ) (pin : J × ℂ) (p n : ℕ) (w : Fin n → J × ℂ)
    (cap : ∀ j (i l : Fin (letters (listWord pin p n w) j).length), i<l →
      let t := times id (listWord pin p n w) j
      (quadrature (μ j) β (((t i).re:ℂ)-((t l).re:ℂ)) m).re≤v) :
    ‖rawFactor J β m*(heat (free J m k) (-(β:ℂ))*product μ β m k (listWord pin p n w)).trace‖≤
      PinnedWick.pinned (Wick.equalLabel v) pin.1 p n (Prod.fst ∘ w) := by
  rw [raw]; exact ordered_tensor_bound μ β id hβ hv m k pin p n w cap

/-- Ordered forward separations suffice at coincident or distinct physical times. -/
theorem forward_bound {β v : ℝ} (hβ : 0<β) (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v)
    (m k : ℕ) (pin : J × ℂ) (p n : ℕ) (w : Fin n → J × ℂ)
    (strip : ∀ j (i l : Fin (letters (listWord pin p n w) j).length), i<l →
      let t := times id (listWord pin p n w) j
      0≤(t i-t l).re ∧ (t i-t l).re≤β) :
    ‖rawFactor J β m*(heat (free J m k) (-(β:ℂ))*product μ β m k (listWord pin p n w)).trace‖≤
      PinnedWick.pinned (Wick.equalLabel v) pin.1 p n (Prod.fst ∘ w) := by
  apply wick_bound μ hβ hv
  intro j i l h
  obtain ⟨lo,hi⟩ := strip j i l h
  exact (Complex.re_le_norm _).trans ((mesh_forward_bound (μ j) β _ (by simpa using lo) (by simpa using hi) m).trans (mass j))

theorem reverse_bound {β v D : ℝ} (hβ : 0<β) (hv : 0≤v) (hd : 0≤D)
    (support : ∀ j, ∀ᵐ u ∂(μ j), 0<u) (int : ∀ j, Integrable (fun u => Real.exp (D*u)) (μ j))
    (mass : ∀ j, (∫ u, Real.exp (D*u) ∂(μ j))≤v)
    (m k : ℕ) (pin : J × ℂ) (p n : ℕ) (w : Fin n → J × ℂ)
    (strip : ∀ j (i l : Fin (letters (listWord pin p n w) j).length), i<l →
      let t := times id (listWord pin p n w) j
      (-D) ≤ (t i-t l).re ∧ (t i-t l).re≤D) :
    ‖rawFactor J β m*(heat (free J m k) (-(β:ℂ))*product μ β m k (listWord pin p n w)).trace‖≤
      PinnedWick.pinned (Wick.equalLabel v) pin.1 p n (Prod.fst ∘ w) := by
  apply wick_bound μ hβ hv
  intro j i l h
  obtain ⟨lo,hi⟩ := strip j i l h
  exact (Complex.re_le_norm _).trans ((mesh_reverse_bound (μ j) β D _ hd (by simpa using lo)
    (by simpa using hi) (support j) (int j) m).trans (mass j))

end
end MemoryProofs.PhysicalBank

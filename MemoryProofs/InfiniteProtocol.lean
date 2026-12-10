import MemoryProofs.SpectralDyson
import MemoryProofs.DecodedThermalLimit

namespace MemoryProofs.InfiniteProtocol
open Matrix MeasureTheory Finset Filter MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.RealProgram
open MemoryProofs.ThermalHistories MemoryProofs.ThermalRepresentation MemoryProofs.GaussianVectors
open MemoryProofs.ThermalCCR MemoryProofs.SpectralDyson MemoryProofs.SpinInstruments MemoryProofs.ReservoirChannels
open MemoryProofs.OperationalLimit MemoryProofs.ObservableProtocols MemoryProofs.DecodedThermalLimit
open scoped Topology Matrix.L2OpNorm InnerProductSpace BigOperators
noncomputable section
variable {I S O J R : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J] [Fintype R]
variable (b : Bath J) (l : List (Stage S J)) (K : Input R I S)

/-- Direct spectral series on the doubled one-particle Gaussian space.
Each term retains the contracted fields of the whole forward and adjoint histories. -/
def spectral (ξ : Gaussian S b) : Channel I S := fun i j a c =>
  ∑ m, inner (𝕜 := ℂ) ξ (series b (loop (fleet l) (K.op m j) (K.op m i) (unit c a)))

omit [Fintype I] in
theorem match_observable (ξ : Gaussian S b) : spectral b l K ξ=measured b l K (identification b ξ) := by
  funext i j a c; simp only [spectral,measured,acts,experiment_history,List.append_nil]
  apply sum_congr rfl; intro m _
  rw [← series_image b (loop _ _ _ _),(identification b).inner_map_map]

theorem clean_channel (L : Mat S) (tr : (L*Lᴴ).trace=1) (D : Channel S O) (hd : CP D ∧ TP D) :
    let ξ := CyclicHilbert.ket (gaussian b S) (L*Lᴴ,[])
    let T := post D (spectral b l K ξ)
    CP T ∧ TP T ∧ Tendsto (fun d => diamond (post D (finite b K l d (cleanRoot b L d))-T)) atTop (𝓝 0) := by
  dsimp only; rw [match_observable,word_image]
  exact clean_protocol b K l L tr D hd

theorem gibbs_channel [Nonempty S] (H : Device S J)
    (mom : ∀ j, Integrable (fun w => Real.exp ((2*b.β)*w)) (b.μ j)) (D : Channel S O) (hd : CP D ∧ TP D) :
    let Z := GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum b.μ b.β) b.β
    let ξ := (identification b).symm (ThermalFunctional.riesz b H mom)
    let T := post D (fun i j a c => spectral b l K ξ i j a c/Z)
    CP T ∧ TP T ∧ Tendsto (fun d => diamond (post D (finite b K l d (interactingRoot b H d))-T)) atTop (𝓝 0) := by
  dsimp only; rw [match_observable,LinearIsometryEquiv.apply_symm_apply]
  exact gibbs_protocol b K l H mom D hd

/-- Store-drive-store on each concrete Gaussian hardware family, with arbitrary
finite spin encoding and decoding. The gate drive acts on the chip throughout
the pulse in the same reservoir and the carry-in state is interacting Gibbs. -/
theorem hardware [Nonempty S] (f : J → GaussianBath.Spectrum) (j₀ : J) (β : ℝ) (hb : 0<β)
    (H : Device S J) (C : Mat S) (hc : C.IsHermitian) (t₁ τ t₂ : ℝ)
    (U : Matrix (S×R) (I×S) ℂ) (iso : Uᴴ*U=1) (D : Channel S O) (hd : CP D ∧ TP D) :
    let B := GaussianBath.bath f j₀ β hb
    let L := storeGateStore H (driven H C hc) t₁ τ t₂
    let E := encoder U iso
    let Z := GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum B.μ β) β
    let ξ := (identification B).symm (ThermalFunctional.riesz B H (fun j => GaussianBath.moment (f j) hb (2*β)))
    let T := post D (fun i j a c => spectral B L E ξ i j a c/Z)
    CP T ∧ TP T ∧ Tendsto (fun d => diamond (post D (finite B E L d (interactingRoot B H d))-T)) atTop (𝓝 0) :=
  gibbs_channel (GaussianBath.bath f j₀ β hb) _ _ H (fun j => GaussianBath.moment (f j) hb (2*β)) D hd

end
end MemoryProofs.InfiniteProtocol

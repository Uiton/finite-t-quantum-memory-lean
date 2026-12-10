import MemoryProofs.ObservableProtocols
import MemoryProofs.GaussianUV
namespace MemoryProofs.GaussianBath
open MeasureTheory Finset Filter MemoryProofs.GaussianUV MemoryProofs.ThermalHistories MemoryProofs.RealProgram
open MemoryProofs.SpinInstruments MemoryProofs.ReservoirChannels MemoryProofs.ThermalTests
open scoped Topology BigOperators ENNReal NNReal
noncomputable section

/-- Raw hardware spectral density on the positive frequency half-line. -/
inductive Spectrum where
  | ohmic (a j : ℝ) (width : 0<a) (strength : 0≤j)
  | displaced (a β₀ c : ℝ) (width : 0<a) (calibration : 0≤β₀)

def spectral : Spectrum → ℝ → ℝ
  | .ohmic a j _ _ => hardware j a
  | .displaced a β₀ c _ _ => calibrated β₀ a c

def massDensity (s : Spectrum) (β : ℝ) (w : ℝ) := (2*SpectralQuadrature.occupation β w+1)*spectral s w
def measure (s : Spectrum) (β : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity fun w => (Real.toNNReal (massDensity s β w):ℝ≥0∞)

theorem density_measurable (s : Spectrum) (β : ℝ) : Measurable (massDensity s β) := by
  cases s <;> unfold massDensity spectral hardware calibrated SpectralQuadrature.occupation <;> fun_prop

theorem density_nonneg (s : Spectrum) {β w : ℝ} (hb : 0<β) (hw : 0<w) : 0≤massDensity s β w := by
  have hn := (bose_upper hb hw).1
  cases s with
  | ohmic a j ha hj => dsimp [massDensity,spectral,hardware]; positivity
  | displaced a β₀ c ha h₀ =>
    have pos : 0≤1-Real.exp (-β₀*w) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    dsimp only [massDensity,spectral,calibrated]; positivity

theorem moment (s : Spectrum) {β : ℝ} (hb : 0<β) (D : ℝ) :
    Integrable (fun w => Real.exp (D*w)) (measure s β) := by
  apply (integrable_withDensity_iff_integrable_coe_smul (density_measurable s β).real_toNNReal).mpr
  have hw : IntegrableOn (weighted β D (spectral s)) (Set.Ioi 0) := by
    cases s with
    | ohmic a j ha hj => exact (fixed_hardware ha hb hj D).1
    | displaced a β₀ c ha h₀ => exact (calibrated_hardware ha hb h₀ c D).1
  apply hw.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with w hs
  change Real.exp (D*w)*(2*SpectralQuadrature.occupation β w+1)*spectral s w=Real.toNNReal (massDensity s β w) • Real.exp (D*w)
  rw [NNReal.smul_def,Real.coe_toNNReal _ (density_nonneg s hb hs)]; unfold massDensity; simp only [smul_eq_mul]; ring

theorem finite (s : Spectrum) {β : ℝ} (hb : 0<β) : IsFiniteMeasure (measure s β) := by
  have h := moment s hb 0
  simp only [zero_mul,Real.exp_zero] at h
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h

theorem support (s : Spectrum) (β : ℝ) : ∀ᵐ w ∂measure s β, 0<w :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))))

variable {J S I D : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype D]
def bath (f : J → Spectrum) (j₀ : J) (β : ℝ) (hb : 0<β) : Bath J where
  μ j := measure (f j) β
  finite j := finite (f j) hb
  β := β
  beta_pos := hb
  v := ∑ j, (measure (f j) β).real Set.univ
  nonneg := sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  mass j := single_le_sum (f := fun j => (measure (f j) β).real Set.univ) (fun _ _ => ENNReal.toReal_nonneg) (mem_univ j)
  support j := support (f j) β
  anchor := j₀

/-- Both concrete spectra, independently selectable for every reservoir,
have the moment required by the common Hilbert-space Gibbs readout. -/
theorem hardware_protocol [Nonempty S] (f : J → Spectrum) (j₀ : J) (β : ℝ) (hb : 0<β)
    (K : Input D I S) (H : Device S J) (l : List (Stage S J)) :
    let b := bath f j₀ β hb
    let ξ := ThermalFunctional.riesz b H (fun j => moment (f j) hb (2*β))
    let Z := GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum b.μ b.β) b.β
    let C := fun i j a c => ObservableProtocols.measured b l K ξ i j a c/Z
    OperationalLimit.CP C ∧ OperationalLimit.TP C ∧ Tendsto
      (fun d => OperationalLimit.diamond (ReservoirChannels.finite b K l d (interactingRoot b H d)-C)) atTop (𝓝 0) :=
  ObservableProtocols.gibbs_limit (bath f j₀ β hb) l K H (fun j => moment (f j) hb (2*β))

end
end MemoryProofs.GaussianBath

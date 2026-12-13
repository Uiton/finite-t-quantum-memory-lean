import MemoryProofs.CSSBinaryDistance
import MemoryProofs.CSSStaticHardware
import MemoryProofs.CSSIdealGateSector
import MemoryProofs.NativeStoreLimit

namespace MemoryProofs.CSSStaticStore
open MemoryProofs.CSSBinaryDistance
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalCNOT MemoryProofs.PhysicalMoments MemoryProofs.NativeCNOTWork
open MemoryProofs.CarrierSwap MemoryProofs.NativeStoreLimit MemoryProofs.SafeSwap
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy MemoryProofs.CSSStaticHardware
open MemoryProofs.ThermalTests MemoryProofs.RealProgram MemoryProofs.SpinInstruments
open MemoryProofs.OperationalLimit MemoryProofs.CSSDecoderOrbit MemoryProofs.CSSConePauli
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSPulseChart MemoryProofs.CSSPairedEnergy
open scoped Topology Matrix.L2OpNorm ComplexConjugate ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 768

theorem match_energy {P N : Type*} [Fintype P] [DecidableEq P] [Fintype N] [DecidableEq N]
    (H V : Mat P) (U : Matrix P N ℂ) (e : P → ℝ) (f : N → ℝ)
    (hv : Vᴴ*V=1) (hu : U*Uᴴ=1)
    (v : Vᴴ*H*V=Diagonal.realDiag e) (u : Uᴴ*H*U=Diagonal.realDiag f)
    (i : P) (l : N) (nz : (Vᴴ*U) i l ≠ 0) : e i=f l := by
  have comm : Diagonal.realDiag e*(Vᴴ*U)=(Vᴴ*U)*Diagonal.realDiag f := by
    rw [← v,← u]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc V Vᴴ,← Matrix.mul_assoc U Uᴴ,
      mul_eq_one_comm.mp hv,hu,Matrix.one_mul]
  have a := congrFun (congrFun comm i) l
  rw [Diagonal.realDiag,Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm _ (f l:ℂ)] at a
  exact Complex.ofReal_injective (mul_right_cancel₀ nz a)

theorem clean_column {P K : Type*} [Fintype P] [DecidableEq P] [Fintype K]
    (e : K → P → ℝ) (a : P) (ha : ∑ j, e j a=0) :
    ∃ root : Mat P, (root*rootᴴ).trace=1 ∧ (root*rootᴴ)*(∑ j, Diagonal.realDiag (e j))=0 := by
  let r := Matrix.diagonal (fun i : P => if i=a then (1:ℂ) else 0)
  have eq : r*rᴴ=r := by
    rw [show rᴴ=r by ext i j; by_cases h : i=j <;>
      simp [r,Matrix.diagonal_apply,Matrix.conjTranspose_apply,h,eq_comm]]
    unfold r
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    split <;> simp
  refine ⟨r,?_⟩
  rw [eq]
  constructor
  · simp [r,Matrix.trace]
  · ext i j
    unfold r
    rw [Matrix.diagonal_mul,Matrix.sum_apply]
    by_cases h : i=a
    · subst i
      by_cases q : a=j
      · subst j; simp [Diagonal.realDiag,← Complex.ofReal_sum,ha]
      · simp [Diagonal.realDiag,Matrix.diagonal_apply,q]
    · simp [h]

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z]
variable (rx : X → CNOT.Bits I) (rz : Z → CNOT.Bits I)
local notation "Sites" => Bool × I
local notation "Fields" => Sites × Axis
local notation "Checks" => (X × Bool) ⊕ (Z × Bool)
local notation "R₁" => fun a : X × Bool => bankRow (Prod.snd a) (rx (Prod.fst a))
local notation "R₂" => fun a : Z × Bool => bankRow (Prod.snd a) (rz (Prod.fst a))
variable (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
local notation "Cb" => CSSSyndromeBasis.labeledBasis R₁ R₂ (paired_orth rx rz orth)
local notation "Log" => Logical R₁ R₂ Cb
local notation "Dec" => decoder R₁ R₂ Cb (minimumWords R₁ R₂)

/-- Continuum Gaussian Store–CNOT–Store with the check basis, clean trial
column, weighted endpoint, minimum decoder and code action constructed
from the same two CSS row lists. Soundness and distance are for one binary bank. -/
theorem inherited_from_rows [Fintype (rowMap R₁).range] [Fintype (rowMap R₂).range]
    {width q : ℕ} (geometry : Geometry rx rz width q)
    (A : Sites ⊕ Fields → Mat Bool) (herm : ∀ l, (A l)ᴴ=A l)
    (b : ThermalHistories.Bath Fields) (u : Params) (temperature : b.β=u.β)
    (spec : PulseBath.Spectrum b.μ u.β u.v₂) (bath : ReverseWords.Bath b.μ u.β u.vβ)
    (hv : 0 ≤ u.v) (mass : ∀ j, (b.μ j).real Set.univ ≤ u.v)
    (size : u.M=2*Fintype.card I) (degree : u.q=q) (spread : u.d₀=2*(width:ℝ))
    (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g)
    (disorder : ∀ a, ‖A (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖A (.inr j)‖ ≤ u.g)
    (gamma : u.γ*u.q ≤ u.b/2) (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (hz : 1 ≤ u.z) (lb : 0 ≤ u.Lb) (hτ : 0 < u.τ)
    {κ R : ℝ} (κ₀ : 0 < κ) (hx : Sound (rowMap rz) κ) (hzSound : Sound (rowMap rx) κ)
    (speed : u.b*u.M/κ+2*(width:ℝ)<R) (endpoint : 2*(u.b*u.M/κ)<R)
    (d : ℕ) (margin : 2*R ≤ d)
    (dx : Distance rz rx d) (dz : Distance rx rz d)
    (t₁ t₂ : ℝ) (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (anchor : Fields) :
    let D := hardware rx rz orth geometry A herm
    let U := decoderLift Dec
    ∃ (left : Uᴴ*U=1) (right : U*Uᴴ=1) (G : Mat Log) (root : Mat (Space I)),
      gramUnit G ∧ DecodedCNOT.spinGate U*CSSFrame.selectCol 0=CSSFrame.selectCol 0*G ∧
      (root*rootᴴ).trace=1 ∧
      let target : Channel Log Log := fun i j a c => G a i*conj (G c j)
      let out := DecodedThermalLimit.post (spinReadout D U)
        (ObservableProtocols.measured b (stages D t₁ u.τ t₂) (spinInput D U left right)
          (GaussianVectors.bra b (root*rootᴴ) []))
      CP out ∧ TP out ∧
        Tendsto (fun k => diamond (finiteDecoded D b t₁ u.τ t₂ U left right root k-out)) atTop (𝓝 0) ∧
        diamond (out-target) ≤ storeBudget D u t₁ t₂ := by
  intro D U
  obtain ⟨a,ha⟩ := zero_column rx rz orth
  obtain ⟨root,ht,clean⟩ := clean_column D.e a ha
  obtain ⟨left,right,G,g,encoded⟩ := CSSIdealGateSector.encode_on_constructed_decoder
    R₁ R₂ (paired_orth rx rz orth) (seedRows rx rz) (seeds_orth rx rz orth) (paired_energy rx rz)
  have dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli)
      (rangeColumn (rowMap R₂)) (rangeColumn (rowMap R₁)) R := by
    rw [show CSSFrame.decoded U DecodedCNOT.pauli=CSSFrame.decoded Dec CSSDecodedPauli.raw
      from funext (decoded_pauli Dec)]
    exact minimum_decoder_corrects R₁ R₂ Cb d R margin
      (discrepancy R₁ R₂ d (paired_distance rz rx d dx) (paired_distance rx rz d dz))
  have hU : Uᴴ*energyMatrix (seedRows rx rz)*U =
      Diagonal.realDiag (fun l => penaltyEnergy (rowMap R₂) (rowMap R₁) l.2) := by
    rw [← paired_energy]
    unfold U
    rw [decoder_lift_coordinates,decoder_energy R₁ R₂ (paired_orth rx rz orth)
      (minimumWords R₁ R₂) (minimum_words_shift R₁ R₂)]
    apply congrArg Diagonal.realDiag
    funext i
    exact add_comm _ _
  have energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy (rowMap R₂) (rowMap R₁) l.2 := by
    intro i l nz
    rw [← Finset.sum_apply]
    exact match_energy _ D.V U _ _ D.unit right D.total hU i l nz
  have gi : gramUnit Gᴴ := by
    rw [gramUnit,Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp g
  obtain ⟨l,hl⟩ := CSSSyndromeCount.label_onto R₁ R₂ Cb 0
  have sc : Fintype.card Sites=u.M := by rw [size,Fintype.card_prod,Fintype.card_bool]
  have fc : Fintype.card Fields=3*u.M := by
    rw [Fintype.card_prod,sc,show Fintype.card Axis=3 by decide,mul_comm]
  refine ⟨left,right,G,root,g,encoded,ht,?_⟩
  exact native_gaussian_store_inherited D b u temperature spec bath hv mass a ha size sc fc degree
    spread (fun _ => le_rfl) ep gp
    (fun a => (insertion_norm _ _).trans (disorder a))
    (fun j => (insertion_norm _ _).trans (field j))
    gamma hT hTβ hz lb hτ root ht clean (rowMap R₂) (rowMap R₁) κ₀
    (paired_sound rz κ κ₀ hx) (paired_sound rx κ κ₀ hzSound) speed endpoint
    U left right dec G g gi encoded energy t₁ t₂ h₁ h₂ anchor ⟨l,hl⟩

end
end MemoryProofs.CSSStaticStore

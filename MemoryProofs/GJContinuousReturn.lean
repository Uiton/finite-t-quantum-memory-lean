import MemoryProofs.GJComponentOperators
import MemoryProofs.CompressionReturn

namespace MemoryProofs.GJContinuousReturn
open Matrix Finset NumberField GJFaces GJCoefficients GJPhysicalCylinder GJCharacterChecks
open GJComponentOperators CSSComponentCompression CSSLocalSyndrome CSSSyndromePath
open CompressionReturn
open scoped Classical Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

universe u
variable {F : Type u} [Field F] [NumberField F] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d F) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "Z" => ZChecks A ev hn mode tw
local notation "X" => XChecks A ev hn mode tw
local notation "H" => syndrome Z
local notation "K" => syndrome X
local notation "S" => State H K
local notation "P" => P2 A ev (n:=n) mode tw × Bit (d:=d)
local notation "Q" => P → Bool
local notation "M" => Matrix Q Q ℂ
local notation "lab" => physicalLabel A ev hn mode tw
local notation "op" => physicalOperator A ev hn mode tw

theorem physical_adjoint (D : M) : (op D)ᴴ=op Dᴴ := by
  unfold physicalOperator CSSConePauli.readFrame
  exact CSSResonantCoordinates.conjugate_adjoint _ _ _

set_option maxHeartbeats 2000000 in
/-- Actual repeated GJ rows, a Hermitian patch Hamiltonian and an
arbitrary input column projected onto the zero-syndrome component. -/
theorem physical_return {R : Type*} [Fintype R]
    (s : Finset P) (D : M) (hD : Dᴴ=D) (localD : D ∈ PacketSupport.algebra Bool s)
    (E : ℝ) (Y : Matrix Q R ℂ) {t : ℝ} (ht : 0≤t) :
    BandReturn H K lab s.card s.card E (op D) Y t := by
  have h : (op D)ᴴ=op D := (physical_adjoint A ev hn mode tw D).trans (congrArg (op) hD)
  exact band_return H K lab s.card s.card E (op D) h
    (physical_patch_steps A ev hn mode tw s D localD) Y ht

/-- An arbitrary finite auxiliary register can interact through the
given tensor terms. The spectral test still reads the chip rows. -/
def tensorGenerator {L T : Type*} [DecidableEq (Q × L)] (terms : Finset T)
    (D : T → M) (B : T → Matrix L L ℂ) (free : Q × L → ℂ) : Matrix (Q×L) (Q×L) ℂ :=
  Matrix.diagonal free+∑ a ∈ terms, op (D a) ⊗ₖ B a

set_option maxHeartbeats 2000000 in
theorem tensor_return {L T R : Type*} [Fintype L] [DecidableEq (Q × L)] [Fintype R]
    (terms : Finset T) (s : T → Finset P) (D : T → M) (B : T → Matrix L L ℂ) (free : Q × L → ℂ)
    (cap : ℕ) (E : ℝ) (Y : Matrix (Q × L) R ℂ) {t : ℝ} (ht : 0≤t)
    (localD : ∀ a ∈ terms,D a ∈ PacketSupport.algebra Bool (s a))
    (small : ∀ a ∈ terms,(s a).card≤cap)
    (hG : (tensorGenerator A ev hn mode tw terms D B free)ᴴ=tensorGenerator A ev hn mode tw terms D B free) :
    BandReturn H K (lab ∘ Prod.fst : Q × L → S) cap cap E
      (tensorGenerator A ev hn mode tw terms D B free) Y t := by
  let ll : Q × L → S := lab ∘ Prod.fst
  let G := tensorGenerator A ev hn mode tw terms D B free
  have step : LocalEntries H K ll cap cap G :=
    LocalEntries.add H K (LocalEntries.diagonal H K cap cap free)
      (finite_tensor_steps A ev hn mode tw terms s D B cap localD small)
  exact band_return H K ll cap cap E G hG step Y ht

end
end MemoryProofs.GJContinuousReturn

import MemoryProofs.BoundarySchedule
import MemoryProofs.GJContinuousReturn

namespace MemoryProofs.BoundarySchedule
open Matrix Barrier Thermal CSSSyndromePath CSSComponentCompression PacketBoundary
open scoped Classical Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {I X Z J R : Type*} [Fintype I] [Fintype X] [Fintype Z] [Fintype J] [Fintype R]
variable (hx : Bits I →+ Bits X) (hz : Bits I →+ Bits Z)
variable (label : J → State hx hz) (wz wx : ℕ) (E : ℝ)

local notation "T" => target hx hz label wz wx E
local notation "C" => component hx hz label wz wx E
local notation "Lo" => low hx hz label E

/-- The same target projection is used for all segments. The evolving
input starts in the zero component; it can leave during any hold. -/
structure ComponentExposure (A : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) (n : ℕ) : Prop where
  estimates : ExposureBound T A d (selector C*Y) n
  starts_zero : selector T*(selector C*Y)=0
  no_direct_entry : ∀ j<n,selector T*A j*selector C=0
  boundary_high : ∀ j<n,∀ i,incoming T (A j) i → ¬ Lo i

theorem component_schedule (A : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) (n : ℕ)
    (hA : ∀ j<n,(A j)ᴴ=A j) (hd : ∀ j<n,0≤d j)
    (localA : ∀ j<n,LocalEntries hx hz label wz wx (A j)) :
    ComponentExposure hx hz label wz wx E A d Y n := by
  refine ⟨schedule_bound T A d (selector C*Y) n hA hd,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,CSSComponentLeakage.selector_mul_disjoint T C (fun _ h => h.2),Matrix.zero_mul]
  · exact fun j hj => target_from_component hx hz label wz wx E (localA j hj)
  · exact fun j hj _ hi => incoming_high hx hz label wz wx E (localA j hj) hi

end
end MemoryProofs.BoundarySchedule

namespace MemoryProofs.GJBoundarySchedule
open Matrix Finset NumberField GJFaces GJCoefficients GJPhysicalCylinder GJCharacterChecks
open GJComponentOperators GJContinuousReturn CSSComponentCompression CSSLocalSyndrome CSSSyndromePath
open BoundarySchedule
open scoped Classical Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

theorem physical_schedule {R : Type*} [Fintype R] (s : ℕ → Finset P) (D : ℕ → M)
    (dur : ℕ → ℝ) (cap count : ℕ) (E : ℝ) (Y : Matrix Q R ℂ)
    (Hermitian : ∀ j<count,(D j)ᴴ=D j) (hd : ∀ j<count,0≤dur j)
    (localD : ∀ j<count,D j ∈ PacketSupport.algebra Bool (s j))
    (small : ∀ j<count,(s j).card≤cap) :
    ComponentExposure H K lab cap cap E (fun j => op (D j)) dur Y count := by
  refine component_schedule H K lab cap cap E (fun j => op (D j)) dur Y count ?_ hd ?_
  · exact fun j hj => (physical_adjoint A ev hn mode tw (D j)).trans (congrArg (op) (Hermitian j hj))
  · intro j hj i k nz
    exact step_mono H K (physical_patch_steps A ev hn mode tw (s j) (D j) (localD j hj) i k nz)
      (small j hj) (small j hj)

/-- Consecutive holds act on the same joint finite space. The segment
Hamiltonians may have different patches and tensor coefficients. The
fixed spectral readout uses the actual chip rows throughout. -/
theorem tensor_schedule {L T R : Type*} [Fintype L] [DecidableEq (Q×L)] [Fintype R]
    (terms : ℕ → Finset T) (s : ℕ → T → Finset P) (D : ℕ → T → M)
    (B : ℕ → T → Matrix L L ℂ) (free : ℕ → Q × L → ℂ)
    (dur : ℕ → ℝ) (cap count : ℕ) (E : ℝ) (Y : Matrix (Q×L) R ℂ)
    (hd : ∀ j<count,0≤dur j)
    (localD : ∀ j<count,∀ a ∈ terms j,D j a ∈ PacketSupport.algebra Bool (s j a))
    (small : ∀ j<count,∀ a ∈ terms j,(s j a).card≤cap)
    (hermitian : ∀ j<count,
      (tensorGenerator A ev hn mode tw (terms j) (D j) (B j) (free j))ᴴ=
        tensorGenerator A ev hn mode tw (terms j) (D j) (B j) (free j)) :
    ComponentExposure H K (lab ∘ Prod.fst : Q×L → S) cap cap E
      (fun j => tensorGenerator A ev hn mode tw (terms j) (D j) (B j) (free j)) dur Y count := by
  let ll : Q×L → S := lab ∘ Prod.fst
  let G j := tensorGenerator A ev hn mode tw (terms j) (D j) (B j) (free j)
  have step (j : ℕ) (hj : j<count) : LocalEntries H K ll cap cap (G j) :=
    LocalEntries.add H K (LocalEntries.diagonal H K cap cap (free j))
      (finite_tensor_steps A ev hn mode tw (terms j) (s j) (D j) (B j) cap (localD j hj) (small j hj))
  exact component_schedule H K ll cap cap E G dur Y count hermitian hd step

end
end MemoryProofs.GJBoundarySchedule

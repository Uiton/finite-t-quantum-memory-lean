import MemoryProofs.EnergyExposure
import MemoryProofs.GJSmoothBoundary

namespace MemoryProofs.EnergyExposure
open Matrix Set MeasureTheory Thermal Barrier SyndromeEnergy SmoothBoundary SmoothCSS PacketBoundary
open CSSComponentCompression CSSSyndromePath CompressionReturn
open scoped Classical Matrix.L2OpNorm Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000

variable {J R : Type*} [Fintype J] [Fintype R]

def UniformBound (P : Mat J) (Y : ℝ → Matrix J R ℂ) (a b risk : ℝ) : Prop :=
  ∀ t∈Icc a b,‖P*Y t‖≤‖P*Y a‖+Real.sqrt risk ∧ (P*Y a=0 → ‖P*Y t‖^2≤risk)

variable {I X Z : Type*} [Fintype I] [Fintype X] [Fintype Z]
variable (hx : Bits I →+ Bits X) (hz : Bits I →+ Bits Z)
variable (label : J → State hx hz) (wz wx : ℕ) (E : ℝ)

local notation "T" => target hx hz label wz wx E
local notation "P" => selector T

/-- The energy is the total penalty of the actual two listed-row
syndromes, including repeated rows. The coupling uses the union
selected before the read time. -/
structure ComponentBudget (A : ℝ → Mat J) (Y : ℝ → Matrix J R ℂ) (w : ℝ → ℝ)
    (a b θ C M : ℝ) : Prop where
  coupling : (∫ t in a..b,(‖P*A t*selector (allowed T A a b)‖*w t)^2)≤C
  moment : (∫ t in a..b,(‖tilt (fun i => penaltyEnergy hx hz (label i)) θ*Y t‖/w t)^2)≤M

theorem component_moment_window {a b : ℝ} (hab : a≤b)
    (A : ℝ → Mat J) (Y : ℝ → Matrix J R ℂ) (w : ℝ → ℝ) (C M : ℝ)
    {θ : ℝ} (hθ : 0≤θ)
    (cA : ContinuousOn A (Icc a b)) (cY : ContinuousOn Y (Icc a b))
    (cw : ContinuousOn w (Icc a b)) (pos : ∀ t∈Icc a b,0<w t)
    (herm : ∀ t∈Ico a b,(A t)ᴴ=A t)
    (localA : ∀ t∈Ico a b,LocalEntries hx hz label wz wx (A t)) (flow : RightTrajectory A Y a b)
    (budget : ComponentBudget hx hz label wz wx E A Y w a b θ C M) :
    UniformBound P Y a b (C*((Real.exp (-(θ*E)))^2*M)) := by
  let q := allowed T A a b
  let energy i := penaltyEnergy hx hz (label i)
  have shell (i : J) (hi : q i) : E≤energy i :=
    (lt_of_not_ge (allowed_high hx hz label wz wx E A localA hi)).le
  exact moment_window hab A P q energy Y w C M hθ shell
    (selector_hermitian T) (selector_square T) cA cY cw pos herm
    (fun _ ht => allowed_block T A ht) flow budget.coupling budget.moment

/-- A genuine zero-component entrance discharges the initial
target condition of the squared estimate. -/
theorem component_start_squared (Y : ℝ → Matrix J R ℂ) (Y₀ : Matrix J R ℂ)
    (a b risk : ℝ) (bound : UniformBound P Y a b risk)
    (entry : Y a=selector (component hx hz label wz wx E)*Y₀) :
    ∀ t∈Icc a b,‖P*Y t‖^2≤risk := by
  intro t ht
  apply (bound t ht).2
  rw [entry]
  exact initial_target_zero hx hz label wz wx E Y₀

end
end MemoryProofs.EnergyExposure

namespace MemoryProofs.GJExposure
open Matrix Finset NumberField Set GJFaces GJCoefficients GJPhysicalCylinder GJCharacterChecks
open GJComponentOperators GJContinuousReturn CSSComponentCompression CSSLocalSyndrome CSSSyndromePath
open SmoothBoundary EnergyExposure PacketBoundary
open scoped Classical Matrix.L2OpNorm Kronecker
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

/-- The supplied moment concerns the real GJ check eigenbasis
and the same full continuous trajectory at every read time. -/
theorem tensor_moment_window {L T R : Type*} [Fintype L] [DecidableEq (Q×L)] [Fintype R]
    {a b : ℝ} (hab : a≤b) (terms : Finset T) (s : ℝ → T → Finset P)
    (D : ℝ → T → M) (B : ℝ → T → Matrix L L ℂ) (free : ℝ → Q × L → ℂ)
    (Y : ℝ → Matrix (Q×L) R ℂ) (cap : ℕ) (E C Mass : ℝ) (w : ℝ → ℝ)
    {θ : ℝ} (hθ : 0≤θ)
    (cY : ContinuousOn Y (Icc a b)) (cw : ContinuousOn w (Icc a b)) (pos : ∀ t∈Icc a b,0<w t)
    (cG : ContinuousOn (fun t => tensorGenerator A ev hn mode tw terms (D t) (B t) (free t)) (Icc a b))
    (localD : ∀ t∈Ico a b,∀ k∈terms,D t k ∈ PacketSupport.algebra Bool (s t k))
    (small : ∀ t∈Ico a b,∀ k∈terms,(s t k).card≤cap)
    (herm : ∀ t∈Ico a b,(tensorGenerator A ev hn mode tw terms (D t) (B t) (free t))ᴴ=
      tensorGenerator A ev hn mode tw terms (D t) (B t) (free t))
    (flow : RightTrajectory (fun t => tensorGenerator A ev hn mode tw terms (D t) (B t) (free t)) Y a b)
    (budget : ComponentBudget H K (lab ∘ Prod.fst : Q×L → S) cap cap E
      (fun t => tensorGenerator A ev hn mode tw terms (D t) (B t) (free t)) Y w a b θ C Mass) :
    UniformBound (selector (target H K (lab ∘ Prod.fst : Q×L → S) cap cap E))
      Y a b (C*((Real.exp (-(θ*E)))^2*Mass)) := by
  let ll : Q×L → S := lab ∘ Prod.fst
  let G t := tensorGenerator A ev hn mode tw terms (D t) (B t) (free t)
  have step (t : ℝ) (ht : t∈Ico a b) : LocalEntries H K ll cap cap (G t) :=
    LocalEntries.add H K (LocalEntries.diagonal H K cap cap (free t))
      (finite_tensor_steps A ev hn mode tw terms (s t) (D t) (B t) cap (localD t ht) (small t ht))
  exact component_moment_window H K ll cap cap E hab G Y w C Mass hθ cG cY cw pos herm step flow budget

end
end MemoryProofs.GJExposure

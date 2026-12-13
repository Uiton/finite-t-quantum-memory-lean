import MemoryProofs.SmoothCSS
import MemoryProofs.GJContinuousReturn

namespace MemoryProofs.GJSmoothBoundary
open Matrix Finset NumberField Set GJFaces GJCoefficients GJPhysicalCylinder GJCharacterChecks
open GJComponentOperators GJContinuousReturn CSSComponentCompression CSSLocalSyndrome CSSSyndromePath
open SmoothBoundary SmoothCSS
open scoped Classical Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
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

theorem physical_smooth {R : Type*} [Fintype R] {a b : ℝ} (hab : a≤b)
    (s : ℝ → Finset P) (D : ℝ → M) (Y : ℝ → Matrix Q R ℂ) (cap : ℕ) (E : ℝ)
    (cD : ContinuousOn D (Icc a b)) (cY : ContinuousOn Y (Icc a b))
    (hermitian : ∀ t∈Ico a b,(D t)ᴴ=D t)
    (localD : ∀ t∈Ico a b,D t ∈ PacketSupport.algebra Bool (s t))
    (small : ∀ t∈Ico a b,(s t).card≤cap)
    (flow : RightTrajectory (fun t => op (D t)) Y a b) :
    ComponentSmooth H K lab cap cap E (fun t => op (D t)) Y a b := by
  let U := (physicalBasis A ev hn mode tw).Uᴴ
  have cOp : Continuous (op : M → M) := by
    change Continuous (fun W : M => U*W*Uᴴ)
    exact (continuous_const.mul continuous_id).mul continuous_const
  refine component_smooth H K lab cap cap E hab (fun t => op (D t)) Y
    (cOp.comp_continuousOn cD) cY ?_ ?_ flow
  · exact fun t ht => (physical_adjoint A ev hn mode tw (D t)).trans (congrArg (op) (hermitian t ht))
  · intro t ht i j nz
    exact step_mono H K (physical_patch_steps A ev hn mode tw (s t) (D t) (localD t ht) i j nz)
      (small t ht) (small t ht)

/-- The smooth hold may couple to an arbitrary finite register.
Matrix-element locality is certified by the same physical chip rows
at every active time. -/
theorem tensor_smooth {L T R : Type*} [Fintype L] [DecidableEq (Q×L)] [Fintype R]
    {a b : ℝ} (hab : a≤b) (terms : Finset T) (s : ℝ → T → Finset P)
    (D : ℝ → T → M) (B : ℝ → T → Matrix L L ℂ) (free : ℝ → Q × L → ℂ)
    (Y : ℝ → Matrix (Q×L) R ℂ) (cap : ℕ) (E : ℝ)
    (cY : ContinuousOn Y (Icc a b))
    (cG : ContinuousOn (fun t => tensorGenerator A ev hn mode tw terms (D t) (B t) (free t)) (Icc a b))
    (localD : ∀ t∈Ico a b,∀ k∈terms,D t k ∈ PacketSupport.algebra Bool (s t k))
    (small : ∀ t∈Ico a b,∀ k∈terms,(s t k).card≤cap)
    (herm : ∀ t∈Ico a b,(tensorGenerator A ev hn mode tw terms (D t) (B t) (free t))ᴴ=
      tensorGenerator A ev hn mode tw terms (D t) (B t) (free t))
    (flow : RightTrajectory (fun t => tensorGenerator A ev hn mode tw terms (D t) (B t) (free t)) Y a b) :
    ComponentSmooth H K (lab ∘ Prod.fst : Q×L → S) cap cap E
      (fun t => tensorGenerator A ev hn mode tw terms (D t) (B t) (free t)) Y a b := by
  let ll : Q×L → S := lab ∘ Prod.fst
  let G t := tensorGenerator A ev hn mode tw terms (D t) (B t) (free t)
  have step (t : ℝ) (ht : t∈Ico a b) : LocalEntries H K ll cap cap (G t) :=
    LocalEntries.add H K (LocalEntries.diagonal H K cap cap (free t))
      (finite_tensor_steps A ev hn mode tw terms (s t) (D t) (B t) cap (localD t ht) (small t ht))
  exact component_smooth H K ll cap cap E hab G Y cG cY herm step flow

end
end MemoryProofs.GJSmoothBoundary

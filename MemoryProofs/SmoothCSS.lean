import MemoryProofs.SmoothBoundary
import MemoryProofs.PacketBoundary

namespace MemoryProofs.SmoothCSS
open Matrix Barrier Thermal Set CSSSyndromePath CSSComponentCompression PacketBoundary SmoothBoundary
open scoped Classical Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2150000

variable {J : Type*} [Fintype J]

/-- A fixed diagonal selector may include all the incoming coordinates
of the current generator and other exterior coordinates. -/
theorem cover_block (p q : J → Prop) (A : Mat J)
    (exterior : ∀ j,q j → ¬p j) (cover : ∀ j,incoming p A j → q j) :
    selector p*A*(1-selector p)=selector p*A*selector q := by
  have compl : (1-selector p : Mat J)=selector (fun i => ¬ p i) :=
    sub_eq_of_eq_add' (selector_compl p).symm
  rw [compl]
  ext i j
  rw [select_entry,select_entry]
  by_cases hit : p i
  · by_cases included : q j
    · simp [hit,included,exterior j included]
    · by_cases old : p j
      · simp [hit,included,old]
      · have zero : A i j=0 := by
          by_contra nz
          exact included (cover j ⟨old,i,hit,nz⟩)
        simp [hit,included,old,zero]
  · simp [hit]

/-- The fixed union over the active interval. Only the matrix-valued
generator is required to be continuous. -/
def allowed (p : J → Prop) (A : ℝ → Mat J) (a b : ℝ) (j : J) : Prop :=
  ∃ t∈Ico a b,incoming p (A t) j

theorem allowed_block (p : J → Prop) (A : ℝ → Mat J) {a b t : ℝ} (ht : t∈Ico a b) :
    selector p*A t*(1-selector p)=selector p*A t*selector (allowed p A a b) :=
  cover_block p (allowed p A a b) (A t) (fun _ ⟨_,_,h⟩ => h.1) (fun _ h => ⟨t,ht,h⟩)

section CSS
variable {I X Z R : Type*} [Fintype I] [Fintype X] [Fintype Z] [Fintype R]
variable (hx : Bits I →+ Bits X) (hz : Bits I →+ Bits Z)
variable (label : J → State hx hz) (wz wx : ℕ) (E : ℝ)

local notation "T" => target hx hz label wz wx E
local notation "C" => component hx hz label wz wx E
local notation "Lo" => low hx hz label E

omit [Fintype J] [Fintype R] in
theorem allowed_high (A : ℝ → Mat J) {a b : ℝ}
    (localA : ∀ t∈Ico a b,LocalEntries hx hz label wz wx (A t))
    {i : J} (hi : allowed T A a b i) : ¬Lo i := by
  obtain ⟨t,ht,hit⟩ := hi
  exact incoming_high hx hz label wz wx E (localA t ht) hit

theorem high_cover {A : Mat J} (localA : LocalEntries hx hz label wz wx A) :
    selector T*A*(1-selector T)=selector T*A*selector (fun i => ¬ Lo i) :=
  cover_block T (fun i => ¬ Lo i) A (fun _ h x => h x.1)
    (fun _ h => incoming_high hx hz label wz wx E localA h)

omit [Fintype R] in
theorem initial_target_zero (Y : Matrix J R ℂ) : selector T*(selector C*Y)=0 := by
  rw [← Matrix.mul_assoc,CSSComponentLeakage.selector_mul_disjoint T C (fun _ h => h.2),Matrix.zero_mul]

structure ComponentSmooth (A : ℝ → Mat J) (Y : ℝ → Matrix J R ℂ) (a b : ℝ) : Prop where
  estimates : SmoothBound A (selector T) (selector (allowed T A a b)) Y a b
  no_direct_entry : ∀ t∈Ico a b,selector T*A t*selector C=0
  boundary_high : ∀ i,allowed T A a b i → ¬Lo i

theorem component_smooth {a b : ℝ} (hab : a≤b) (A : ℝ → Mat J) (Y : ℝ → Matrix J R ℂ)
    (cA : ContinuousOn A (Icc a b)) (cY : ContinuousOn Y (Icc a b))
    (herm : ∀ t∈Ico a b,(A t)ᴴ=A t)
    (localA : ∀ t∈Ico a b,LocalEntries hx hz label wz wx (A t))
    (flow : RightTrajectory A Y a b) :
    ComponentSmooth hx hz label wz wx E A Y a b := by
  refine ⟨smooth_bound hab A (selector T) (selector (allowed T A a b)) Y
    (CompressionReturn.selector_hermitian T) (selector_square T) (selector_square _) cA cY herm
    (fun _ ht => allowed_block T A ht) flow,?_,?_⟩
  · exact fun t ht => target_from_component hx hz label wz wx E (localA t ht)
  · exact fun _ h => allowed_high hx hz label wz wx E A localA h

end CSS
end
end MemoryProofs.SmoothCSS

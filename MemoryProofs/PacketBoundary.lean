import MemoryProofs.CompressionReturn

namespace MemoryProofs.PacketBoundary
open Matrix Barrier Thermal CSSSyndromePath CSSComponentCompression CSSComponentLeakage
open scoped Classical Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {J : Type*}

/-- The exterior basis labels with a nonzero entry into the target.
The definition is relative to the matrix in the current segment. -/
def incoming (p : J → Prop) (A : Mat J) (j : J) : Prop :=
  ¬ p j ∧ ∃ i, p i ∧ A i j ≠ 0

variable [Fintype J]

theorem incoming_block (p : J → Prop) (A : Mat J) :
    selector p*A*(1-selector p)=selector p*A*selector (incoming p A) := by
  have compl : (1-selector p : Mat J)=selector (fun i => ¬ p i) :=
    sub_eq_of_eq_add' (selector_compl p).symm
  rw [compl]
  ext i j
  rw [select_entry,select_entry]
  by_cases dst : p i
  · by_cases src : p j
    · simp [incoming,dst,src]
    · by_cases edge : ∃ k,p k ∧ A k j≠0
      · simp [incoming,dst,src,edge]
      · have z : A i j=0 := by
          by_contra nz
          exact edge ⟨i,dst,nz⟩
        simp [incoming,dst,src,edge,z]
  · simp [dst]

/-- An exterior coordinate with a nonzero entry must be retained by
any diagonal selector realizing the full incoming block. -/
theorem incoming_required (p q : J → Prop) (A : Mat J)
    (factor : selector p*A*(1-selector p)=selector p*A*selector q) {j : J}
    (hj : incoming p A j) : q j := by
  rcases hj with ⟨out,i,hit,ne⟩
  by_contra missing
  have entry := congrFun (congrFun ((incoming_block p A).symm.trans factor) i) j
  rw [select_entry,select_entry] at entry
  exact ne (by simpa [incoming,out,hit,missing,show ∃ k,p k ∧ A k j≠0 from ⟨i,hit,ne⟩] using entry)

section CSS
variable {I X Z : Type*} [Fintype I] [Fintype X] [Fintype Z]
variable (hx : Bits I →+ Bits X) (hz : Bits I →+ Bits Z)
variable (label : J → State hx hz) (wz wx : ℕ) (E : ℝ)

/-- The fixed target consists of low labels outside the connected
component generated from zero syndrome. -/
def target (j : J) : Prop :=
  low hx hz label E j ∧ ¬ component hx hz label wz wx E j

local notation "T" => target hx hz label wz wx E
local notation "C" => component hx hz label wz wx E
local notation "Lo" => low hx hz label E

omit [Fintype J] in
theorem incoming_high {A : Mat J} (localA : LocalEntries hx hz label wz wx A)
    {j : J} (hj : incoming T A j) : ¬ Lo j := by
  intro hjlow
  rcases hj with ⟨out,i,hit,nz⟩
  have hit' : Lo i ∧ ¬ C i := hit
  have src : C j := by
    by_contra hc
    exact out ⟨hjlow,hc⟩
  exact nz (disconnected_entry hx hz label wz wx E localA src hit'.1 hit'.2)

theorem target_from_component {A : Mat J} (localA : LocalEntries hx hz label wz wx A) :
    selector T*A*selector C=0 := by
  ext i j
  rw [select_entry,Matrix.zero_apply]
  split
  · rename_i h
    have hc : Lo i ∧ ¬ C i := h.1
    exact disconnected_entry hx hz label wz wx E localA h.2 hc.1 hc.2
  · rfl

end CSS
end
end MemoryProofs.PacketBoundary

import MemoryProofs.GJSyndromePath
import MemoryProofs.CSSPathPauli
import MemoryProofs.CSSComponentLeakage

namespace MemoryProofs.GJComponentOperators
open Matrix Finset NumberField GJFaces GJCoefficients GJPhysicalCylinder GJCharacterChecks
open CSSPauliChecks CSSSyndromeBasis CSSConePauli CSSComponentCompression CSSLocalSyndrome
open CSSSyndromePath GJReadoutAssembly GJPhysicalDistance GJLocalSoundness SyndromeEnergy
open scoped Classical Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 230000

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

theorem rows_orthogonal (x : CSSCharacterRows.Family (xTags A ev (n:=n) mode tw).coord (width d))
    (z : CSSCharacterRows.Family (zTags A ev (n:=n) mode tw).coord (width d)) :
    ∑ i, X x i * Z z i=0 := by
  have h := congrFun (congrFun (GJCharacterChecks.orthogonal A ev hn mode tw) z) x
  change (∑ i, Z z i*X x i)=0 at h
  simpa only [mul_comm] using h

/-- A complete check eigenbasis for the actual repeated row list. -/
def physicalBasis : LabeledBasis X Z := labeledBasis X Z (rows_orthogonal A ev hn mode tw)

/-- X and Z are interchanged here to use the same ordering as
GJSyndromePath. No row labels or copy indices are discarded. -/
def physicalLabel (i : Q) : S := ((physicalBasis A ev hn mode tw).label i).swap

def physicalOperator : M →ₐ[ℂ] M := readFrame X Z (physicalBasis A ev hn mode tw)

local notation "lab" => physicalLabel A ev hn mode tw
local notation "op" => physicalOperator A ev hn mode tw

theorem physical_word_steps (w : SafeSwap.Word P) :
    LocalEntries H K lab (SafeSwap.wx w) (SafeSwap.wz w) (op (nativeWord w)) := by
  intro i j nz
  have move := CSSPathPauli.word_steps X Z (physicalBasis A ev hn mode tw) w i j nz
  exact step_swap (rowMap X) (rowMap Z) move

theorem physical_patch_steps (s : Finset P) (D : M) (localD : D ∈ PacketSupport.algebra Bool s) :
    LocalEntries H K lab s.card s.card (op D) := by
  intro i j nz
  have move := CSSPathPauli.patch_steps X Z (physicalBasis A ev hn mode tw) s D localD i j nz
  exact step_swap (rowMap X) (rowMap Z) move

theorem physical_pre_post_steps (s t : Finset P) (D B : M)
    (ds : D ∈ PacketSupport.algebra Bool s) (bs : B ∈ PacketSupport.algebra Bool t) :
    LocalEntries H K lab (s∪t).card (s∪t).card (op D*op B) := by
  intro i j nz
  have move := CSSPathPauli.patch_product_steps X Z (physicalBasis A ev hn mode tw) s t D B ds bs i j nz
  exact step_swap (rowMap X) (rowMap Z) move

/-- Finite tensor terms may act on an additional register with
arbitrary multiplicity. The edge budget is entirely on the chip. -/
theorem finite_tensor_steps {L T : Type*} (terms : Finset T) (s : T → Finset P)
    (D : T → M) (B : T → Matrix L L ℂ) (cap : ℕ)
    (localD : ∀ a ∈ terms, D a ∈ PacketSupport.algebra Bool (s a))
    (small : ∀ a ∈ terms, (s a).card≤cap) :
    LocalEntries H K (lab ∘ Prod.fst : Q × L → S) cap cap
      (∑ a ∈ terms, op (D a) ⊗ₖ B a) := by
  apply LocalEntries.sum H K
  intro a ha
  apply LocalEntries.tensor H K
  intro i j nz
  exact step_mono H K (physical_patch_steps A ev hn mode tw (s a) (D a) (localD a ha) i j nz)
    (small a ha) (small a ha)

set_option maxHeartbeats 5500000 in
/-- The zero component is invariant under the exact exponential of
the low-energy compression of a finite sum of local tensor terms. -/
theorem compressed_tensor_exp {L T : Type*} [Fintype L] [DecidableEq (Q × L)]
    (terms : Finset T) (s : T → Finset P) (D : T → M) (B : T → Matrix L L ℂ)
    (cap : ℕ) (E : ℝ) (z : ℂ) (free : Q × L → ℂ)
    (localD : ∀ a ∈ terms, D a ∈ PacketSupport.algebra Bool (s a))
    (small : ∀ a ∈ terms, (s a).card≤cap) :
    let ll : Q × L → S := lab ∘ Prod.fst
    let Dlow := compress (low H K ll E) (Matrix.diagonal free + ∑ a ∈ terms, op (D a) ⊗ₖ B a)
    Commute (BranchExpansion.heat Dlow z) (selector (component H K ll cap cap E)) := by
  let ll : Q × L → S := lab ∘ Prod.fst
  have localA : LocalEntries H K ll cap cap
      (Matrix.diagonal free + ∑ a ∈ terms, op (D a) ⊗ₖ B a) :=
    LocalEntries.add H K (LocalEntries.diagonal H K cap cap free)
      (finite_tensor_steps A ev hn mode tw terms s D B cap localD small)
  exact compressed_exp H K ll cap cap E localA z

/-- A transition out of the zero component through one local
physical term reaches the high band. The uncompressed term appears
on both sides of the identity. -/
theorem physical_high_exit (s : Finset P) (D : M) (E : ℝ)
    (localD : D ∈ PacketSupport.algebra Bool s) :
    selector (fun i => ¬ component H K lab s.card s.card E i)*op D*
        selector (component H K lab s.card s.card E)=
      selector (fun i => ¬ low H K lab E i)*op D*selector (component H K lab s.card s.card E) :=
  exit_through_high H K lab s.card s.card E (physical_patch_steps A ev hn mode tw s D localD)

set_option maxHeartbeats 5200000 in
/-- An uncompressed finite trajectory can reach a disconnected low
component through the high band. This bounds its amplitude from the
actual high-band occupations of the intermediate trajectory. -/
theorem physical_disconnected_bound {R : Type*} [Fintype R]
    (s : ℕ → Finset P) (D : ℕ → M) (v : Matrix Q R ℂ) (m cap : ℕ) (E : ℝ)
    (localD : ∀ j<m, D j ∈ PacketSupport.algebra Bool (s j))
    (small : ∀ j<m, (s j).card≤cap) (contract : ∀ j<m, ‖op (D j)‖≤1) :
    let C := selector (component H K lab cap cap E)
    let L := selector (low H K lab E)
    let Qhigh := selector (fun i => ¬ low H K lab E i)
    let V := CSSComponentLeakage.trajectory (op ∘ D) (C*v)
    ‖selector (fun i => low H K lab E i ∧ ¬ component H K lab cap cap E i)*V m‖≤
      ∑ j ∈ range m, ‖L*op (D j)*Qhigh‖*‖Qhigh*V j‖ := by
  have localA (j : ℕ) (hj : j<m) : LocalEntries H K lab cap cap (op (D j)) := by
    intro i k nz
    exact step_mono H K (physical_patch_steps A ev hn mode tw (s j) (D j) (localD j hj) i k nz)
      (small j hj) (small j hj)
  exact CSSComponentLeakage.disconnected_bound H K lab cap cap E (op ∘ D) v m contract localA

/-- SafeSwap's word bound applies to the labels in this exact
eigenbasis component under the transferred local soundness budgets. -/
theorem physical_component_safe {ρ₀ σ₀ wz wx : ℕ} {κ η E : ℝ}
    (hk : 0<κ) (he : 0<η)
    (coreZ : LocalSound (downCheck A ev hn mode tw) ρ₀ κ)
    (coreX : LocalSound (upCheck A ev (n:=n) mode tw) σ₀ η)
    (rz : ⌊E/downRate d κ⌋₊+wz≤ρ₀/minusLoss d)
    (rx : ⌊E/upRate d η⌋₊+wx≤σ₀/plusLoss d)
    (hE : 0≤E) (i : Q) (hi : component H K lab wz wx E i) :
    SafeSwap.Safe (rangeColumn H) (rangeColumn K)
      (max (⌊E/downRate d κ⌋₊ : ℕ) (⌊E/upRate d η⌋₊ : ℕ) : ℝ) (lab i) :=
  GJSyndromePath.safe_zero_component A ev hn mode tw hk he coreZ coreX rz rx hE hi.2

end
end MemoryProofs.GJComponentOperators

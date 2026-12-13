import MemoryProofs.PacketStageDefect
import MemoryProofs.GJCharacterFamily

namespace MemoryProofs.GJScheduledTilt
open Matrix Finset NumberField Set Thermal GJFaces GJCoefficients GJPhysicalCylinder GJCharacterChecks
open GJComponentOperators GJContinuousReturn GJCharacterFamily CSSComponentCompression CSSLocalSyndrome
open CSSPauliChecks SyndromeEnergy CSSSyndromePath SpinWords PacketExactExposure
open scoped Classical Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 245000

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
local notation "Sy" => State H K
local notation "P" => P2 A ev (n:=n) mode tw × Bit (d:=d)
local notation "Q" => P → Bool
local notation "M" => Matrix Q Q ℂ
local notation "lab" => physicalLabel A ev hn mode tw
local notation "op" => physicalOperator A ev hn mode tw

def rowDegree (d : Fin 4 → ℕ) : ℕ :=
  upCap d*2^width d+downCap d*2^width d

theorem incident_degree (i : P) :
    (NativeSpinRates.siteChecks (CSSBoundaryTilt.rowPatch X Z) i).card≤rowDegree d := by
  let x := CSSMatrixSupport.rowSet Xᵀ i
  let z := CSSMatrixSupport.rowSet Zᵀ i
  have lists : NativeSpinRates.siteChecks (CSSBoundaryTilt.rowPatch X Z) i=x.disjSum z := by
    ext c
    cases c <;> simp [NativeSpinRates.siteChecks,CSSBoundaryTilt.row_patch_mem,
      CSSPauliChecks.row,x,z,CSSMatrixSupport.rowSet]
  rw [lists,Finset.card_disjSum]
  exact add_le_add ((X_support A ev hn mode tw).2 i) ((Z_support A ev hn mode tw).2 i)

def chipEnergy (i : Q) : ℝ := penaltyEnergy H K (lab i)

theorem patch_energy_local (s : Finset P) (D : M) (supported : D∈PacketSupport.algebra Bool s) :
    ContourSpinCost.Local (chipEnergy A ev hn mode tw) ((rowDegree d:ℝ)*(s.card:ℝ)) (op D) := by
  have en : (fun i => penaltyEnergy (rowMap X) (rowMap Z) ((physicalBasis A ev hn mode tw).label i))=
      chipEnergy A ev hn mode tw := by
    funext i
    unfold chipEnergy physicalLabel
    change (Barrier.weight ((physicalBasis A ev hn mode tw).label i).1.val:ℝ)+_ =
      _+(Barrier.weight ((physicalBasis A ev hn mode tw).label i).1.val:ℝ)
    exact add_comm _ _
  rw [← en]
  exact CSSBoundaryTilt.patch_local X Z (physicalBasis A ev hn mode tw) (rowDegree d)
    (incident_degree A ev hn mode tw) s D supported

variable {L : Type*} [Fintype L]
local instance : DecidableEq (Q×L) := Classical.decEq _

def jointEnergy (i : Q×L) : ℝ := chipEnergy A ev hn mode tw i.1

theorem tensor_patch_local (s : Finset P) (D : M) (B : Mat L)
    (supported : D∈PacketSupport.algebra Bool s) :
    ContourSpinCost.Local (jointEnergy A ev hn mode tw) ((rowDegree d:ℝ)*(s.card:ℝ)) (op D ⊗ₖ B) :=
  ContourSpinCost.Local.tensor (J:=Q) (L:=L) (e:=chipEnergy A ev hn mode tw)
    (b:=(rowDegree d:ℝ)*(s.card:ℝ)) (D:=op D) (patch_energy_local A ev hn mode tw s D supported) B

theorem tensor_stage_defect {T : Type*} (terms : Finset T) (s : T → Finset P)
    (D : T → M) (B : T → Mat L) (free : Q×L → ℂ) {θ m : ℝ} (hθ : 0≤θ)
    (localD : ∀ k∈terms,D k∈PacketSupport.algebra Bool (s k))
    (small : ∀ k∈terms,(2*θ)*((rowDegree d:ℝ)*(s k).card)≤1)
    (mass : ∑ k ∈ terms,((rowDegree d:ℝ)*(s k).card)*‖op (D k) ⊗ₖ B k‖≤m) :
    let G := tensorGenerator A ev hn mode tw terms D B free
    ‖rotate (jointEnergy A ev hn mode tw) θ G-G‖≤3*θ*m := by
  exact stage_defect terms (fun k => op (D k) ⊗ₖ B k) free (jointEnergy A ev hn mode tw)
    (fun k => (rowDegree d:ℝ)*(s k).card) hθ (fun _ _ => by positivity) small
    (fun k hk => tensor_patch_local A ev hn mode tw (s k) (D k) (B k) (localD k hk)) mass

def targetAt (cap : ℕ) (E : ℝ) : Mat (Q×L) :=
  selector (PacketBoundary.target H K (lab ∘ Prod.fst : Q×L → Sy) cap cap E)

set_option maxHeartbeats 3300000 in
/-- The list is an actual stage schedule on one joint register.
Each stage uses the same row energy, including all copies. Its
local tilted cost is charged to the physical patch masses. -/
theorem tensor_schedule_window {U V R : Type*} [Fintype R]
    (S : List (ℝ × U)) (terms : U → Finset V) (s : U → V → Finset P)
    (D : U → V → M) (B : U → V → Mat L) (free : U → Q×L → ℂ)
    (cap : ℕ) (E θ m c T : ℝ) (Y₀ : Matrix (Q×L) R ℂ)
    (hθ : 0≤θ) (hm : 0≤m) (hc : 0≤c)
    (times : ∀ l∈S,0≤l.1)
    (localD : ∀ l∈S,∀ k∈terms l.2,D l.2 k∈PacketSupport.algebra Bool (s l.2 k))
    (size : ∀ l∈S,∀ k∈terms l.2,(s l.2 k).card≤cap)
    (small : ∀ l∈S,∀ k∈terms l.2,(2*θ)*((rowDegree d:ℝ)*(s l.2 k).card)≤1)
    (mass : ∀ l∈S,∑ k ∈ terms l.2,((rowDegree d:ℝ)*(s l.2 k).card)*‖op (D l.2 k) ⊗ₖ B l.2 k‖≤m)
    (herm : ∀ l∈S,(tensorGenerator A ev hn mode tw (terms l.2) (D l.2) (B l.2) (free l.2))ᴴ=
      tensorGenerator A ev hn mode tw (terms l.2) (D l.2) (B l.2) (free l.2))
    (strength : ∀ l∈S,∑ k ∈ terms l.2,‖op (D l.2 k) ⊗ₖ B l.2 k‖≤c) :
    let Sch := S.map (fun l => (l.1,tensorGenerator A ev hn mode tw (terms l.2) (D l.2) (B l.2) (free l.2)))
    let Y t := PacketHamiltonianVolterra.propagate Sch t*Y₀
    let Target := targetAt (L:=L) A ev hn mode tw cap E
    let k := c*Real.exp ((3*θ*m)*T-θ*E)*‖EnergyExposure.tilt (jointEnergy A ev hn mode tw) θ*Y₀‖
    ∀ t∈Icc 0 T, ‖Target*Y t‖≤‖Target*Y₀‖+t*k ∧
      (Target*Y₀=0 → ‖Target*Y t‖^2≤(t*k)^2) := by
  intro Sch Y Target k
  let ee : Q×L → ℝ := jointEnergy A ev hn mode tw
  let ll : Q×L → Sy := lab ∘ Prod.fst
  let G (j : U) := tensorGenerator A ev hn mode tw (terms j) (D j) (B j) (free j)
  let p := PacketBoundary.target H K ll cap cap E
  have step (l : ℝ×U) (hl : l∈S) : LocalEntries H K ll cap cap (G l.2) :=
    LocalEntries.add H K (LocalEntries.diagonal H K cap cap (free l.2))
      (finite_tensor_steps A ev hn mode tw (terms l.2) (s l.2) (D l.2) (B l.2) cap (localD l hl) (size l hl))
  have factor (l : ℝ×U) (hl : l∈S) : Target*G l.2*(1-Target)=Target*G l.2*selector (fun i => E<ee i) := by
    have h := SmoothCSS.high_cover H K ll cap cap E (step l hl)
    change selector p*G l.2*(1-selector p)=selector p*G l.2*
      selector (fun i => ¬ penaltyEnergy H K (ll i)≤E) at h
    simp only [not_le] at h
    exact h
  refine exact_schedule_window Sch Target (fun i => E<ee i) ee θ E (3*θ*m) c T Y₀
    hθ (by positivity) hc (CompressionReturn.selector_hermitian p) (selector_square p)
    (fun _ hi => hi.le) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨l,lmem,rfl⟩ := List.mem_map.mp hv
    exact times l lmem
  · intro v hv
    obtain ⟨l,lmem,rfl⟩ := List.mem_map.mp hv
    exact herm l lmem
  · intro v hv
    obtain ⟨l,lmem,rfl⟩ := List.mem_map.mp hv
    exact factor l lmem
  · intro v hv
    obtain ⟨l,lmem,rfl⟩ := List.mem_map.mp hv
    exact tensor_stage_defect A ev hn mode tw (terms l.2) (s l.2) (D l.2) (B l.2) (free l.2)
      hθ (localD l lmem) (small l lmem) (mass l lmem)
  · intro v hv
    obtain ⟨l,lmem,rfl⟩ := List.mem_map.mp hv
    have no (i : Q×L) (lo : p i) : ¬ E<ee i := not_lt_of_ge lo.1
    exact (stage_coupling p (fun i => E<ee i) no (terms l.2)
      (fun j => op (D l.2 j) ⊗ₖ B l.2 j) (free l.2)).trans (strength l lmem)

end
end MemoryProofs.GJScheduledTilt

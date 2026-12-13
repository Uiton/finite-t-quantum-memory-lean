import MemoryProofs.CSSHoldClosure
import MemoryProofs.CSSPacketGeometry
import MemoryProofs.CSSPacketStrength

namespace MemoryProofs.CSSHoldFromRows
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSSyndromeBasis MemoryProofs.CSSPacketFrequencies
open MemoryProofs.CSSPacketSchedule MemoryProofs.CSSResonantCoordinates MemoryProofs.CSSConePauli
open MemoryProofs.CSSDecodedPauli (syndromeType chipCheck)
open MemoryProofs.CSSClockMean (energyError)
open MemoryProofs.CSSHoldTransfer (localBudget)
open MemoryProofs.PacketOrbitReturn (upperBand)
open MemoryProofs.PacketQubitStream MemoryProofs.PacketStreamSchedule MemoryProofs.FreshPacketStream
open MemoryProofs.PacketProtocolSubdivision MemoryProofs.PacketSupport MemoryProofs.PacketMeshClosure
open MemoryProofs.PacketProtocolPath MemoryProofs.PacketHamiltonianVolterra
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open MemoryProofs.ResonantPackets (withPacket)
open MemoryProofs.PacketContactConstruction (chipLift)
open scoped BigOperators Matrix.L2OpNorm Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Chip" => (I → Bool)
local notation "Syn" => syndromeType rx rz
local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)
local notation "Term'" => Term rx rz
local instance eqTerm : DecidableEq Term' := Classical.decEq _

/-- Choose the disjoint blocks of the actual simultaneous physical phase
directly from the complete binary CSS row list. This order is used only
by the clean comparison mesh. -/
def blocksFromRows (w d : ℕ)
    (width : ∀ c, (univ.filter (fun i => CSSPauliChecks.row rx rz c i≠0)).card≤w)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i≠0)).card≤d) :
    List (Finset Term') :=
  Classical.choose (CSSPacketGeometry.canonical_blocks rx rz w d width degree)

/-- With fixed positive microscopic inputs, all native hold geometry
and strength bounds follow from the row width and incidence of the code.
The return theorem now retains only the code and energy-margin hypotheses. -/
theorem native_return_from_rows
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0<α) (ha₁ : α≤1) (hdt : 0≤dt)
    (t : ℝ) (ht : 0≤t) (w d r R : ℕ) (wpos : 1≤w)
    (width : ∀ c, (univ.filter (fun i => CSSPauliChecks.row rx rz c i≠0)).card≤w)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i≠0)).card≤d)
    (rows : ∀ c : X ⊕ Z, ∃ i, CSSPauliChecks.row rx rz c i≠0)
    (distance : ∀ l : Word I, wx l<R → wz l<R → wordShift rx rz l=0 →
      ∃ (z : ℂ) (cs : List (X ⊕ Z)), nativeWord l=z • (cs.map (chipCheck rx rz)).prod)
    (V ρ : Mat Chip) (pos : ρ.PosSemidef) (norm : ρ.trace.re=1)
    (cutIn center θ cutOut δ ε : ℝ) (hθ : 0<θ) (he : 0≤ε)
    (mesh : dt/(r+1:ℝ)≤δ)
    (supported : (1-upperBand (E ∘ (labeledBasis rx rz orth).label) cutIn)*ρ=ρ)
    (ref : ∀ a : Syn, E a≤cutIn → LogisticSemigroup.clock E (CSSReferenceMean.sites rx rz) β t E a≤center) :
    let n := ⌈t/α^2⌉₊
    let C := labeledBasis rx rz orth
    let blocks := blocksFromRows rx rz w d width degree
    let q := max w (2+d*w)
    let u := d+(1+d*w)*(3*(d/2+1))+2
    let p := q*u+1
    let degreePhase := n*u
    let P := packets blocks dt n
    let S := packetMesh r P
    let W := duration P
    let N := p*(P.length*(r+1)+1)
    let sites := (1+n*(3*(d/2+1)))*Fintype.card I
    let h := max 1 (max (d:ℝ) (2*|g|))
    let T := 2*(p:ℝ)*W
    let seed := max 1 (q*(1+degreePhase*q)^p)
    let growth := 1+(2*degreePhase)*q
    let μ := Real.log (2*(growth:ℝ))
    let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) n
    let e := fun i : Chip × Registers (Freq → Bool) n => E (C.label i.1)
    let F := basisToNative rx rz C n
    let U s := propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n)
        (qubitReindex I Freq n (chipLift V))) P) s
    let budget := localBudget p q degreePhase seed T h μ sites
    let meshCost := 2*d*budget δ 0*W
    let loss := 3*d*budget δ ε*W
    let mean := center+(Fintype.card (X ⊕ Z):ℝ)*energyError w d t*α+meshCost
    let ball := (1+degreePhase*q)^(PacketMeshCones.layers S).length
    let spread := (((q*ball)*(ball*degreePhase)+1 : ℕ):ℝ)*(Fintype.card (X ⊕ Z):ℝ)/8
    (0<n) → θ*(d*(seed*growth^N:ℕ))≤1 → q*ball<R →
    ∀ onsite : Sites I Freq n → Op (Sites I Freq n) Bool,
    (∑ x, onsite x)=qubitReindex I Freq n (chipLift V) →
    (∀ i, (onsite i)ᴴ=onsite i) →
    (∀ i, ‖onsite i‖≤ε) →
    (∀ i, onsite i ∈ algebra Bool {i}) →
    mean+loss+θ*spread<cutOut →
    (0<θ*(cutOut-mean-loss-θ*spread) ∧
      Thermal.expect (push (U W) (F (withPacket ρ b β))) (F (upperBand e cutOut))≤
        Real.exp (-(θ*(cutOut-mean-loss-θ*spread)))) ∧
    (0≤β → ∀ s : ℝ, 0≤s → s≤W → ∀ level target : ℝ,
      let lossAt := 3*d*budget δ ε*s
      Thermal.expect (push (U s) (F (withPacket ρ b β))) (F (upperBand e target))≤
        Real.exp (θ*(lossAt+level-target)) +
          (2:ℝ)^Fintype.card I*Real.exp (θ*(lossAt+Fintype.card (X ⊕ Z)-target)-β*(level-cutIn))) := by
  intro n C blocks q u p degreePhase P S W N sites h T seed growth μ b e F U budget
    meshCost loss mean ball spread hn small safe onsite field herm disorder localX margin
  let patch := fun j : Fin n × Term' => (termPatch rx rz j.2).map (phaseSite j.1)
  have plan : blocks.length=p ∧ usedContacts blocks=univ ∧
      (∀ a ∈ blocks, (↑a : Set Term').Pairwise
        (fun i j => Disjoint (termPatch rx rz i) (termPatch rx rz j))) ∧
      ∀ dt' n' l, l ∈ packets blocks dt' n' → distinctBlocks l.2 :=
    Classical.choose_spec (CSSPacketGeometry.canonical_blocks rx rz w d width degree)
  obtain ⟨len,cover,dis,partition⟩ := plan
  obtain ⟨qw,du,_⟩ := CSSPacketGeometry.one_packet_geometry rx rz w d width degree
  have cap : blocks.length≤p := len.le
  have nonneg : 0≤W := by
    apply List.sum_nonneg
    intro a ha'
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact hdt
  have hT : 0≤T := by unfold T; positivity
  have hh : 0≤h := zero_le_one.trans (le_max_left _ _)
  have g₀ : 0<(growth:ℝ) := by unfold growth; positivity
  have hμ : 0≤μ := Real.log_nonneg (by
    have : (1:ℝ)≤growth := by exact_mod_cast (Nat.le_add_right 1 ((2*degreePhase)*q))
    linarith)
  have decay : (growth:ℝ)*Real.exp (-μ)<1 := by
    have g₂ : 0<2*(growth:ℝ) := by positivity
    rw [Real.exp_neg,show Real.exp μ=2*(growth:ℝ) from Real.exp_log g₂]
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ g₂).mpr (by linarith)
  have size (j : Fin n × Term') : (patch j).card≤q := by
    simpa only [patch,Finset.card_map] using qw j.2
  have inc (x : Sites I Freq n) : (NativeSpinRates.siteChecks patch x).card≤degreePhase := by
    let S₀ := @Finset.filter (Fin n × Term') (fun j => x ∈ (termPatch rx rz j.2).map (phaseSite j.1))
      (Classical.decPred _) univ
    have eq : NativeSpinRates.siteChecks patch x=S₀ := by
      ext j
      simp [S₀,NativeSpinRates.siteChecks,patch]
    rw [eq]
    exact CSSPacketGeometry.phase_incidence rx rz n u du x
  have zone (k : Fin n) (x : Sites I Freq n) :
      (NativeSpinRates.siteChecks (fun c : X ⊕ Z => patch (k,.inl c)) x).card≤d := by
    let S₀ := @Finset.filter (X ⊕ Z) (fun c => x ∈ (termPatch rx rz (.inl c)).map (phaseSite k))
      (Classical.decPred _) univ
    have eq : NativeSpinRates.siteChecks (fun c => patch (k,.inl c)) x=S₀ := by
      ext c
      simp [S₀,NativeSpinRates.siteChecks,patch]
    rw [eq]
    exact CSSPacketGeometry.fixed_phase_checks rx rz k d degree x
  have sz : (Fintype.card (Sites I Freq n):ℝ)≤sites := by
    exact_mod_cast CSSPacketGeometry.site_count rx rz n d degree
  exact CSSHoldClosure.native_return rx rz orth β g dt α angle ha ha₁ hdt ht
    w d wpos width degree blocks cover r dis p q degreePhase N seed d R T h μ sites δ ε
    mesh cap hT hh hμ he decay distance V ρ pos norm cutIn center θ cutOut hθ small
    supported ref hn (partition dt n) le_rfl le_rfl sz size inc
    (fun j => CSSPacketGeometry.phase_nonempty rx rz rows j.1 j.2)
    (CSSPacketStrength.native_term_norm rx rz orth g d n degree)
    (fun z => CSSPacketGeometry.phase_raw_seed rx rz q u p n qw du z)
    (zone _) safe onsite field herm disorder localX margin

end
end MemoryProofs.CSSHoldFromRows

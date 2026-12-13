import MemoryProofs.CSSHoldReturn
import MemoryProofs.CSSReferenceMean

namespace MemoryProofs.CSSHoldClock
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSDecodedPauli MemoryProofs.CSSSyndromeBasis
open MemoryProofs.CSSPacketFrequencies MemoryProofs.CSSPacketSchedule MemoryProofs.CSSMeshCharge
open MemoryProofs.CSSClockMean MemoryProofs.FreshPacketStream MemoryProofs.PacketStreamSchedule
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolSubdivision
open MemoryProofs.PacketOrbitReturn (upperBand pureDensity born)
open MemoryProofs.PacketProtocolPath MemoryProofs.PacketHamiltonianVolterra
open MemoryProofs.PacketQubitStream MemoryProofs.CSSResonantCoordinates
open MemoryProofs.PacketContactConstruction (chipLift)
open MemoryProofs.ResonantPackets (withPacket)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {I X Z : Type*} [Fintype I] [DecidableEq I]
  [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Syn" => syndromeType rx rz
local notation "Chip" => (I → Bool)
local notation "Bath" => (Freq → Bool)
local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)

variable {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]

abbrev ChecksOf (color : X ⊕ Z → G) (g : G) := {c : X ⊕ Z // color c=g}

omit [DecidableEq X] [DecidableEq Z] [Nonempty G] in
private theorem sum_color (color : X ⊕ Z → G) (f : X ⊕ Z → ℝ) :
    (∑ g, ∑ c : ChecksOf color g, f c.val)=∑ c,f c := by
  let read (i : Σ g, ChecksOf color g) := f i.2.val
  have h := Fintype.sum_equiv (Equiv.sigmaFiberEquiv color) read f (fun _ => rfl)
  rw [Fintype.sum_sigma] at h
  exact h

theorem pure_normalized {J : Type*} [Fintype J]
    (ψ : EuclideanSpace ℂ J) (hn : ‖ψ‖=1) : (pureDensity ψ).trace=1 := by
  have mass := PiLp.norm_sq_eq_of_L2 (fun _ : J => ℂ) ψ
  rw [hn,one_pow] at mass
  calc
    _ = ((∑ i, ‖ψ i‖^2 : ℝ):ℂ) := by
      simp only [pureDensity,Matrix.vecMulVec_apply,Matrix.trace,Matrix.diag,
        Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum,Complex.ofReal_pow]
    _ = 1 := by rw [← mass,Complex.ofReal_one]

private theorem pure_positive {J : Type*} [Fintype J]
    (ψ : EuclideanSpace ℂ J) : (pureDensity ψ).PosSemidef := by
  let A : Matrix J Unit ℂ := fun i _ => ψ i
  have h : A*Aᴴ=pureDensity ψ := by
    ext i j
    simp [A,pureDensity,Matrix.vecMulVec_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
  exact h ▸ Matrix.posSemidef_self_mul_conjTranspose A

omit [DecidableEq X] [DecidableEq Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
private theorem sharp_support (C : LabeledBasis rx rz) (a : Syn) (cut : ℝ)
    (live : E a ≤ cut) (ψ : EuclideanSpace ℂ Chip)
    (hs : syndromeProjector rx rz C a *ᵥ (fun i => ψ i)=(fun i => ψ i)) :
    (1-upperBand (E ∘ C.label) cut)*pureDensity ψ=pureDensity ψ := by
  ext i j
  have hc := congrFun hs i
  simp only [syndromeProjector,Diagonal.realDiag,Matrix.mulVec_diagonal] at hc
  by_cases hi : E (C.label i) ≤ cut
  · have hz : upperBand (E ∘ C.label) cut i i=0 := by
      simp [upperBand,Diagonal.realDiag,not_lt.mpr hi]
    simp [Matrix.sub_mul,Matrix.one_mul,upperBand,Diagonal.realDiag,
      Matrix.diagonal_mul,Function.comp_apply,not_lt.mpr hi]
  · have different : C.label i ≠ a := fun he => hi (he ▸ live)
    have zero : ψ i=0 := by simpa [different] using hc.symm
    simp [Matrix.sub_mul,upperBand,Diagonal.realDiag,Matrix.diagonal_mul,pureDensity,
      Matrix.vecMulVec_apply,zero]

/-- On each sharp input in the entrance band the actual CSS check
coloring gives a weighted moment from the physical clock bound.
The coefficient of every measured check is its unit penalty. -/
theorem sharp_mesh_from_clock
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (blocks : List (Finset (Term rx rz))) (r : ℕ) (color : X ⊕ Z → G)
    (cut center meshCost θ : ℝ) (hθ : 0 ≤ θ)
    (ref : ∀ a : Syn, E a ≤ cut → LogisticSemigroup.clock E (CSSReferenceMean.sites rx rz) β t E a ≤ center) :
    let n := ⌈t/α^2⌉₊
    let C := labeledBasis rx rz orth
    let W := meshProduct (terms (termInBasis rx rz C g) n) (packetMesh r (packets blocks dt n))
    let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) n
    let e := fun i : Chip × Registers Bath n => E (C.label i.1)
    let hit := fun g (c : ChecksOf color g) (i : Chip × Registers Bath n) =>
      CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label i.1) c.val
    let U := stream (cleanCollision rx rz orth g dt) n
    Wᴴ*W=1 →
    ‖pull W (Diagonal.realDiag e)-pull U (Diagonal.realDiag e)‖ ≤ meshCost →
    ∀ a : {a : Syn // E a ≤ cut}, ∀ ψ : EuclideanSpace ℂ Chip, ‖ψ‖=1 →
      syndromeProjector rx rz C a.val *ᵥ (fun i => ψ i)=(fun i => ψ i) →
      PacketConcentration.WithinColor (fun i => (push W (withPacket (pureDensity ψ) b β) i i).re) hit →
      Thermal.expect (push W (withPacket (pureDensity ψ) b β))
        (Diagonal.realDiag fun i => Real.exp (θ*e i)) ≤
          Real.exp (θ*(center+(Fintype.card (X ⊕ Z):ℝ)*energyError w₀ d₀ t*α+meshCost)+
            θ^2*((Fintype.card G:ℝ)*(Fintype.card (X ⊕ Z):ℝ)/8)) := by
  intro n C W b e hit U unit defect a ψ hn hs indep
  have henergy (i : Chip × Registers Bath n) :
      e i = ∑ g, ∑ c : ChecksOf color g, (1:ℝ)*PacketConcentration.bit (hit g c i) := by
    simp only [one_mul,hit]
    rw [sum_color color (fun c => PacketConcentration.bit
      (CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label i.1) c))]
    change E (C.label i.1) = _
    rw [LogisticLocal.penalty_sum]
    simp only [PacketConcentration.bit,CSSPhysicalReadout.bit,decide_eq_true_eq]
  have variance :
      (Fintype.card G:ℝ)*(∑ g, ∑ _c : ChecksOf color g, (1:ℝ)^2)/8 ≤
        (Fintype.card G:ℝ)*(Fintype.card (X ⊕ Z):ℝ)/8 := by
    simp only [one_pow]
    have h := sum_color color (fun _ => (1:ℝ))
    change (∑ g, ∑ _c : ChecksOf color g, (1:ℝ)) = ∑ _c : X ⊕ Z, (1:ℝ) at h
    rw [h]
    simp
  exact stream_mesh_moment_from_band rx rz orth β g dt α angle ha ha1 ht w₀ d₀ wpos width degree
    (pureDensity ψ) (pure_positive ψ) (pure_normalized ψ hn) cut center meshCost _ θ hθ
    (sharp_support rx rz C a.val cut a.property ψ hs) ref W unit defect hit (fun _ _ => 1)
    (fun _ _ => zero_le_one) henergy indep variance

local instance termDecidableEq : DecidableEq (Term rx rz) := Classical.decEq _

/-- Assemble the clean clock, same-sector colored concentration and
joint moment transfer on the actual disordered CSS hold. Energy and
loss budgets are in absolute units so they can be chosen extensively. -/
theorem native_hold_from_clock
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (blocks : List (Finset (Term rx rz))) (r : ℕ) (color : X ⊕ Z → G)
    (V ρ : Mat Chip) (pos : ρ.PosSemidef) (norm : ρ.trace.re=1)
    (cutIn center meshCost θ loss cutOut : ℝ) (hθ : 0 < θ)
    (supported : (1-upperBand (E ∘ (labeledBasis rx rz orth).label) cutIn)*ρ=ρ)
    (ref : ∀ a : Syn, E a ≤ cutIn →
      LogisticSemigroup.clock E (CSSReferenceMean.sites rx rz) β t E a ≤ center) :
    let n := ⌈t/α^2⌉₊
    let C := labeledBasis rx rz orth
    let P := packets blocks dt n
    let H := terms (termInBasis rx rz C g) n
    let W := meshProduct H (packetMesh r P)
    let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) n
    let e := fun i : Chip × Registers Bath n => E (C.label i.1)
    let hit := fun g (c : ChecksOf color g) (i : Chip × Registers Bath n) =>
      CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label i.1) c.val
    let U₀ := stream (cleanCollision rx rz orth g dt) n
    let U := propagate (physicalSchedule (physicalPhase H (chipLift (C.Uᴴ*V*C.U))) P) (duration P)
    let Wphys := propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n)
        (qubitReindex I Freq n (chipLift V))) P) (duration P)
    let F := basisToNative rx rz C n
    let μ := center+(Fintype.card (X ⊕ Z):ℝ)*energyError w₀ d₀ t*α+meshCost
    let spread := (Fintype.card G:ℝ)*(Fintype.card (X ⊕ Z):ℝ)/8
    Wᴴ*W=1 →
    ‖pull W (Diagonal.realDiag e)-pull U₀ (Diagonal.realDiag e)‖ ≤ meshCost →
    (∀ a : {a : Syn // E a ≤ cutIn}, ∀ ψ : EuclideanSpace ℂ Chip, ‖ψ‖=1 →
      syndromeProjector rx rz C a.val *ᵥ (fun i => ψ i)=(fun i => ψ i) →
      PacketConcentration.WithinColor (fun i => (push W (withPacket (pureDensity ψ) b β) i i).re) hit) →
    (∀ ψ : EuclideanSpace ℂ (Chip × Registers Bath n), ‖ψ‖=1 →
      (∑ i, born U ψ i*Real.exp (θ*e i)) ≤
        Real.exp (θ*loss)*(∑ i, born W ψ i*Real.exp (θ*e i))) →
    μ+loss+θ*spread < cutOut →
    0 < θ*(cutOut-μ-loss-θ*spread) ∧
      Thermal.expect (push Wphys (F (withPacket ρ b β))) (F (upperBand e cutOut)) ≤
        Real.exp (-(θ*(cutOut-μ-loss-θ*spread))) := by
  intro n C P H W b e hit U₀ U Wphys F μ spread unit defect indep transfer margin
  have sharp := sharp_mesh_from_clock rx rz orth β g dt α angle ha ha1 ht w₀ d₀ wpos width degree
    blocks r color cutIn center meshCost θ hθ.le ref unit defect
  have h := CSSHoldReturn.native_hold_return rx rz C g dt β blocks n r V ρ pos norm cutIn supported
    1 θ μ loss spread cutOut hθ margin
    (fun a ψ hn hs => by simpa only [Nat.cast_one,mul_one] using sharp a ψ hn hs (indep a ψ hn hs))
    (fun ψ hn => by simpa only [Nat.cast_one,mul_one] using transfer ψ hn)
  simp only [Nat.cast_one,mul_one] at h
  exact h

end
end MemoryProofs.CSSHoldClock

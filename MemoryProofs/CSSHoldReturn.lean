import MemoryProofs.CSSResonantCoordinates

namespace MemoryProofs.CSSHoldReturn
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSDecodedPauli MemoryProofs.CSSSyndromeBasis
open MemoryProofs.CSSPacketFrequencies MemoryProofs.CSSPacketSchedule MemoryProofs.CSSMeshCharge
open MemoryProofs.CSSResonantCoordinates MemoryProofs.FreshPacketStream
open MemoryProofs.PacketStreamSchedule MemoryProofs.PacketQubitStream MemoryProofs.PacketMeshClosure
open MemoryProofs.PacketProtocolSubdivision MemoryProofs.PacketProtocolPath
open MemoryProofs.PacketHamiltonianVolterra MemoryProofs.PacketThermalReturn
open MemoryProofs.PacketOrbitReturn (upperBand pureDensity born sharp_sectors_to_band)
open MemoryProofs.PacketContactConstruction (chipLift)
open MemoryProofs.ResonantPackets (withPacket)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators ComplexOrder Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Syn" => syndromeType rx rz
local notation "Chip" => (I → Bool)
local notation "Bath" => (Freq → Bool)
local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)

omit [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
private theorem sector_hermitian (C : LabeledBasis rx rz) (a : Syn) :
    (syndromeProjector rx rz C a)ᴴ=syndromeProjector rx rz C a := by
  simp [syndromeProjector,Diagonal.realDiag,Matrix.diagonal_conjTranspose]

omit [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
private theorem sector_idempotent (C : LabeledBasis rx rz) (a : Syn) :
    syndromeProjector rx rz C a*syndromeProjector rx rz C a=syndromeProjector rx rz C a := by
  unfold syndromeProjector Diagonal.realDiag
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : C.label i=a <;> simp [h]

/-- The band contains exactly the sharp syndrome projectors of energy at
most the cut, with all logical columns retained. -/
theorem band_partition (C : LabeledBasis rx rz) (cut : ℝ) :
    (∑ a : {a : Syn // E a ≤ cut}, syndromeProjector rx rz C a.val) =
      1-upperBand (E ∘ C.label) cut := by
  classical
  ext i j
  simp only [Matrix.sum_apply,Matrix.sub_apply,syndromeProjector,upperBand,Diagonal.realDiag]
  by_cases eq : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Function.comp_apply]
    by_cases h : E (C.label i) ≤ cut
    · let a : {a : Syn // E a ≤ cut} := ⟨C.label i,h⟩
      rw [Finset.sum_eq_single a]
      · simp [a,not_lt.mpr h]
      · intro x _ neq
        have ne : C.label i ≠ x.val := fun eq => neq (Subtype.ext eq.symm)
        simp [ne]
      · simp
    · have off (a : {a : Syn // E a ≤ cut}) : C.label i ≠ a.val := fun eq => h (eq ▸ a.property)
      simp [off,lt_of_not_ge h]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,eq]

/-- Actual charge conservation extends a bound on the thermally loaded
sharp syndrome columns to every mixed or coherent input in the band. -/
theorem loaded_mesh_from_sharp (C : LabeledBasis rx rz) (g dt β : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ)
    (cut : ℝ) (ρ : Mat Chip) (pos : ρ.PosSemidef) (norm : ρ.trace.re=1)
    (supported : (1-upperBand (E ∘ C.label) cut)*ρ=ρ)
    (f : Chip × Registers Bath n → ℝ) (bound : ℝ)
    (sharp : let W := meshProduct (terms (termInBasis rx rz C g) n) (packetMesh r (packets blocks dt n))
      let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) n
      ∀ a : {a : Syn // E a ≤ cut}, ∀ ψ : EuclideanSpace ℂ Chip, ‖ψ‖=1 →
        syndromeProjector rx rz C a.val *ᵥ (fun i => ψ i)=(fun i => ψ i) →
        Thermal.expect (push W (withPacket (pureDensity ψ) b β)) (Diagonal.realDiag f) ≤ bound) :
    let W := meshProduct (terms (termInBasis rx rz C g) n) (packetMesh r (packets blocks dt n))
    let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) n
    Thermal.expect (push W (withPacket ρ b β)) (Diagonal.realDiag f) ≤ bound := by
  let W := meshProduct (terms (termInBasis rx rz C g) n) (packetMesh r (packets blocks dt n))
  let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) n
  let T := thermalCompress b β (pull W (Diagonal.realDiag f))
  have eq (σ : Mat Chip) :
      Thermal.expect (push W (withPacket σ b β)) (Diagonal.realDiag f)=Thermal.expect σ T := by
    rw [Thermal.transport,thermal_trace]
  change Thermal.expect (push W (withPacket ρ b β)) (Diagonal.realDiag f) ≤ bound
  rw [eq]
  have h := sharp_sectors_to_band (1 : Mat Chip) T (1-upperBand (E ∘ C.label) cut) ρ
    (fun a : {a : Syn // E a ≤ cut} => syndromeProjector rx rz C a.val)
    (fun a => sector_hermitian rx rz C a.val) (fun a => sector_idempotent rx rz C a.val)
    (band_partition rx rz C cut)
    (fun a => by simpa only [pull,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using
      stream_sector_charge rx rz C g dt β blocks n r a.val f)
    pos norm supported bound (fun a ψ hn hs => by simpa only [push,Matrix.conjTranspose_one,
      Matrix.one_mul,Matrix.mul_one,← eq] using sharp a ψ hn hs)
  simpa only [push,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using h

local instance termDecidableEq : DecidableEq (Term rx rz) := Classical.decEq _

/-- The spectral return estimate applies to the actual time-ordered joint
CSS evolution with a static chip field. The mesh certificate is tested
only on sharp syndromes, while the exact moment transfer is on joint
columns with all packets retained. -/
theorem native_hold_return (C : LabeledBasis rx rz) (g dt β : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ)
    (V ρ : Mat Chip) (pos : ρ.PosSemidef) (norm : ρ.trace.re=1)
    (cutIn : ℝ) (supported : (1-upperBand (E ∘ C.label) cutIn)*ρ=ρ)
    (M : ℕ) (θ center loss spread cut : ℝ)
    (hθ : 0 < θ) (margin : center+loss+θ*spread < cut)
    (sharp : let W := meshProduct (terms (termInBasis rx rz C g) n) (packetMesh r (packets blocks dt n))
      let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) n
      let e := fun i : Chip × Registers Bath n => E (C.label i.1)
      ∀ a : {a : Syn // E a ≤ cutIn}, ∀ ψ : EuclideanSpace ℂ Chip, ‖ψ‖=1 →
        syndromeProjector rx rz C a.val *ᵥ (fun i => ψ i)=(fun i => ψ i) →
        Thermal.expect (push W (withPacket (pureDensity ψ) b β))
          (Diagonal.realDiag fun i => Real.exp (θ*e i)) ≤ Real.exp ((θ*center+θ^2*spread)*M))
    (transfer : let P := packets blocks dt n
      let H := terms (termInBasis rx rz C g) n
      let U := propagate (physicalSchedule (physicalPhase H (chipLift (C.Uᴴ*V*C.U))) P) (duration P)
      let W := meshProduct H (packetMesh r P)
      let e := fun i : Chip × Registers Bath n => E (C.label i.1)
      ∀ ψ : EuclideanSpace ℂ (Chip × Registers Bath n), ‖ψ‖=1 →
        (∑ i, born U ψ i*Real.exp (θ*e i)) ≤
          Real.exp (θ*loss*M)*(∑ i, born W ψ i*Real.exp (θ*e i))) :
    let P := packets blocks dt n
    let U := propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n)
        (qubitReindex I Freq n (chipLift V))) P) (duration P)
    let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) n
    let e := fun i : Chip × Registers Bath n => E (C.label i.1)
    let F := basisToNative rx rz C n
    0 < θ*(cut-center-loss-θ*spread) ∧
      Thermal.expect (push U (F (withPacket ρ b β))) (F (upperBand e (cut*M))) ≤
        Real.exp (-(θ*(cut-center-loss-θ*spread))*M) := by
  dsimp only
  rw [native_disordered_in_basis rx rz C g dt blocks n V, basisToNative_push, basisToNative_expect]
  apply loaded_return_tail _ _ ρ _ β pos norm _ M θ center loss spread cut hθ margin _ transfer
  exact loaded_mesh_from_sharp rx rz C g dt β blocks n r cutIn ρ pos norm supported _ _ sharp

end
end MemoryProofs.CSSHoldReturn

import MemoryProofs.CSSHoldOutcomes
import MemoryProofs.CSSHoldTransfer
import MemoryProofs.CSSMeshEnergy

namespace MemoryProofs.CSSHoldClosure
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSSyndromeBasis MemoryProofs.CSSPacketFrequencies
open MemoryProofs.CSSPacketSchedule MemoryProofs.CSSResonantCoordinates MemoryProofs.CSSHoldCones
open MemoryProofs.CSSHoldTransfer MemoryProofs.CSSHoldOutcomes MemoryProofs.CSSConePauli
open MemoryProofs.CSSMeshCharge (termInBasis)
open MemoryProofs.CSSDecodedPauli (syndromeType chipCheck)
open MemoryProofs.CSSClockMean (cleanCollision energyError)
open MemoryProofs.SafeSwap (Word wx wz)
open MemoryProofs.PacketOrbitReturn (upperBand)
open MemoryProofs.PacketQubitStream MemoryProofs.PacketStreamSchedule MemoryProofs.FreshPacketStream
open MemoryProofs.PacketProtocolSubdivision MemoryProofs.PacketSupport MemoryProofs.PacketMeshClosure
open MemoryProofs.PacketProtocolPath MemoryProofs.PacketHamiltonianVolterra
open MemoryProofs.ResonantPackets (withPacket)
open MemoryProofs.PacketContactConstruction (chipLift chipLift_apply)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Matrix.L2OpNorm Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
  [DecidableEq X] [DecidableEq Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Chip" => (I → Bool)
local notation "Syn" => syndromeType rx rz
local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)
local instance termDecidableEq : DecidableEq (Term rx rz) := Classical.decEq _

/-- A finite extensive-energy return estimate for the actual disordered
CSS collision hold. The geometric and code assumptions are stated on
the native term list and Pauli words. The two mesh budgets are computed
from the local transfer bound. The same assumptions give the collar
bound at every intermediate endpoint of the hold. -/
theorem native_return
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1) (time : 0 ≤ dt)
    {t : ℝ} (ht : 0 ≤ t) (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (blocks : List (Finset (Term rx rz))) (cover : usedContacts blocks=univ) (r : ℕ)
    (dis : ∀ b ∈ blocks, (↑b : Set (Term rx rz)).Pairwise
      (fun i j => Disjoint (termPatch rx rz i) (termPatch rx rz j)))
    (p q d N seedCap b₀ R : ℕ) (T h μ m δ ε : ℝ)
    (mesh : dt/(r+1:ℝ) ≤ δ) (cap : blocks.length ≤ p)
    (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ) (he : 0 ≤ ε)
    (decay : ((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ) < 1)
    (distance : ∀ w : Word I, wx w<R → wz w<R → wordShift rx rz w=0 →
      ∃ (z : ℂ) (cs : List (X ⊕ Z)), nativeWord w=z • (cs.map (chipCheck rx rz)).prod)
    (V ρ : Mat Chip) (pos : ρ.PosSemidef) (norm : ρ.trace.re=1)
    (cutIn center θ cutOut : ℝ) (hθ : 0 < θ)
    (small : θ*(b₀*(seedCap*(1+(2*d)*q)^N : ℕ)) ≤ 1)
    (supported : (1-upperBand (E ∘ (labeledBasis rx rz orth).label) cutIn)*ρ=ρ)
    (ref : ∀ a : Syn, E a ≤ cutIn →
      LogisticSemigroup.clock E (CSSReferenceMean.sites rx rz) β t E a ≤ center) :
    let n := ⌈t/α^2⌉₊
    let C := labeledBasis rx rz orth
    let P := packets blocks dt n
    let S := packetMesh r P
    let patch := fun j : Fin n × Term rx rz => (termPatch rx rz j.2).map (phaseSite j.1)
    let roundTime := duration P
    let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) n
    let e := fun i : Chip × Registers (Freq → Bool) n => E (C.label i.1)
    let U := propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n)
        (qubitReindex I Freq n (chipLift V))) P) roundTime
    let F := basisToNative rx rz C n
    let meshCost := 2*b₀*localBudget p q d seedCap T h μ m δ 0*roundTime
    let loss := 3*b₀*localBudget p q d seedCap T h μ m δ ε*roundTime
    let mean := center+(Fintype.card (X ⊕ Z):ℝ)*energyError w₀ d₀ t*α+meshCost
    let ball := (1+d*q)^(PacketMeshCones.layers S).length
    let spread := (((q*ball)*(ball*d)+1 : ℕ):ℝ)*(Fintype.card (X ⊕ Z):ℝ)/8
    ∀ hn : 0<n,
    let k : Fin n := ⟨0,hn⟩
    (∀ l ∈ P, distinctBlocks l.2) →
    2*(p:ℝ)*roundTime ≤ T →
    p*(P.length*(r+1)+1) ≤ N →
    (Fintype.card (Sites I Freq n):ℝ) ≤ m →
    (∀ j, (patch j).card ≤ q) →
    (∀ x, (NativeSpinRates.siteChecks patch x).card ≤ d) →
    (∀ j, (patch j).Nonempty) →
    (∀ j, ‖nativeTerms (term rx rz g) n j‖ ≤ h) →
    (∀ z, (rawSeed patch p (fun y : Empty => nomatch y) z).card ≤ seedCap) →
    (∀ x, (NativeSpinRates.siteChecks (fun c : X ⊕ Z => patch (k,.inl c)) x).card ≤ b₀) →
    q*ball<R →
    ∀ onsite : Sites I Freq n → Op (Sites I Freq n) Bool,
    (∑ x, onsite x)=qubitReindex I Freq n (chipLift V) →
    (∀ i, (onsite i)ᴴ=onsite i) →
    (∀ i, ‖onsite i‖ ≤ ε) →
    (∀ i, onsite i ∈ algebra Bool {i}) →
    mean+loss+θ*spread < cutOut →
    (0 < θ*(cutOut-mean-loss-θ*spread) ∧
      Thermal.expect (push U (F (withPacket ρ b β))) (F (upperBand e cutOut)) ≤
        Real.exp (-(θ*(cutOut-mean-loss-θ*spread)))) ∧
    (0 ≤ β → ∀ τ : ℝ, 0 ≤ τ → τ ≤ roundTime → ∀ level target : ℝ,
      let Uτ := propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n)
          (qubitReindex I Freq n (chipLift V))) P) τ
      let lossτ := 3*b₀*localBudget p q d seedCap T h μ m δ ε*τ
      Thermal.expect (push Uτ (F (withPacket ρ b β))) (F (upperBand e target)) ≤
        Real.exp (θ*(lossτ+level-target)) +
          (2:ℝ)^Fintype.card I*Real.exp (θ*(lossτ+Fintype.card (X ⊕ Z)-target)-β*(level-cutIn))) := by
  intro n C P S patch roundTime b e U F meshCost loss mean ball spread hn k partition rt st sz
    size inc nonempty strength seed checkInc safe onsite field herm disorder localX margin
  letI siteEq : DecidableEq (Sites I Freq n) := inferInstance
  let H := terms (termInBasis rx rz C g) n
  let W := meshProduct H S
  let U₀ := stream (cleanCollision rx rz orth g dt) n
  let V₀ := propagate (physicalSchedule (physicalPhase H
    (chipLift (C.Uᴴ*(0 : Mat Chip)*C.U))) P) roundTime
  have clean : V₀=U₀ := by
    apply basisToNative_injective rx rz C n
    have native := native_disordered_in_basis rx rz C g dt blocks n (0 : Mat Chip) roundTime
    dsimp only at native
    rw [map_zero,map_zero] at native
    change _=F V₀ at native
    have target := clean_schedule_endpoint rx rz orth β g dt α angle ha ha1 time w₀ d₀ wpos
      width degree blocks cover n
    dsimp only at target
    rw [← native, target]
    have L : (chipLift (B := Registers (Freq → Bool) n) C.U)ᴴ=chipLift C.Uᴴ := by
      simp only [chipLift_apply,CarrierSwap.adj_tensor,Matrix.conjTranspose_one]
    change _=qubitReindex I Freq n (chipLift C.U*U₀*(chipLift C.U)ᴴ)
    rw [L]
  have unit : Wᴴ*W=1 := by
    apply basisToNative_injective rx rz C n
    simp only [map_mul,← basisToNative_adjoint]
    rw [← native_mesh_in_basis rx rz C g dt blocks n r]
    have one : F 1 = (1 : Op (Sites I Freq n) Bool) := by
      convert F.map_one using 1
    change _=F 1
    rw [one]
    exact mul_eq_one_comm.mp (mesh_product_unitary (nativeTerms (term rx rz g) n) S
      (native_term_hermitian rx rz C g n))
  have cleanCost := (native_energy_transfer rx rz C g dt blocks n r k (fun _ => 0) (0 : Mat Chip)
    (by simp) 0 p q d N seedCap b₀ (θ := 0) (T := T) (h := h) (μ := μ) (m := m) (δ := δ) (ε := 0)
    time mesh cap partition dis rt st le_rfl hT hh hμ (by simp) le_rfl (by simp)
    (fun _ => (algebra Bool _).zero_mem) sz decay (by simp)
    size inc nonempty strength seed checkInc).1
  change ‖pull V₀ (Diagonal.realDiag e)-pull W (Diagonal.realDiag e)‖ ≤ meshCost at cleanCost
  rw [clean,norm_sub_rev] at cleanCost
  have moment (ψ : EuclideanSpace ℂ (Chip × Registers (Freq → Bool) n)) (_hp : ‖ψ‖=1) :
      (∑ i, PacketOrbitReturn.born (propagate (physicalSchedule
        (physicalPhase H (chipLift (C.Uᴴ*V*C.U))) P) roundTime) ψ i*Real.exp (θ*e i)) ≤
        Real.exp (θ*loss)*(∑ i, PacketOrbitReturn.born W ψ i*Real.exp (θ*e i)) := by
    have hd := (native_energy_transfer rx rz C g dt blocks n r k onsite V field ψ p q d N seedCap b₀
      time mesh cap partition dis rt st hθ.le hT hh hμ herm he disorder localX sz decay small
      size inc nonempty strength seed checkInc).2
    rw [show θ*loss=3*θ*b₀*localBudget p q d seedCap T h μ m δ ε*roundTime by
      unfold loss
      ring]
    exact hd
  have inc' (x : Sites I Freq n) :
      (@Finset.filter (Fin n × Term rx rz) (fun j => x ∈ patch j) (Classical.decPred _) univ).card ≤ d := by
    have same : (@Finset.filter (Fin n × Term rx rz) (fun j => x ∈ patch j) (Classical.decPred _) univ) =
        NativeSpinRates.siteChecks patch x := by
      ext j
      simp [NativeSpinRates.siteChecks]
    rw [same]
    exact inc x
  refine ⟨native_hold_from_geometry rx rz orth β g dt α angle ha ha1 ht w₀ d₀ wpos width degree
    blocks r dis q d R distance V ρ pos norm cutIn center meshCost θ loss cutOut hθ supported ref
    hn size inc' safe unit cleanCost moment margin,?_⟩
  intro βpos τ tpos tEnd level target Uτ lossτ
  apply CSSMeshEnergy.physical_prefix_collar rx rz C g dt β blocks n r τ cutIn level target θ lossτ
    V ρ βpos hθ.le pos norm supported
  intro ψ _
  have hd := (native_energy_at_time rx rz C g dt blocks n r k onsite V field ψ p q d N seedCap b₀
    tpos tEnd time mesh cap partition dis rt st hθ.le hT hh hμ herm he disorder localX sz decay small
    size inc nonempty strength seed checkInc).2
  rw [show θ*lossτ=3*θ*b₀*localBudget p q d seedCap T h μ m δ ε*τ by unfold lossτ; ring]
  exact hd

end
end MemoryProofs.CSSHoldClosure

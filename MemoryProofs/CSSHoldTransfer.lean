import MemoryProofs.CSSHoldCones
import MemoryProofs.PacketReindexBounds
import MemoryProofs.PacketHoldPrefix

namespace MemoryProofs.CSSHoldTransfer
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSSyndromeBasis MemoryProofs.CSSPacketFrequencies
open MemoryProofs.CSSPacketSchedule MemoryProofs.CSSResonantCoordinates MemoryProofs.CSSHoldCones
open MemoryProofs.CSSMeshCharge (termInBasis)
open MemoryProofs.PacketQubitStream MemoryProofs.PacketStreamSchedule MemoryProofs.FreshPacketStream
open MemoryProofs.PacketProtocolSubdivision MemoryProofs.PacketSupport MemoryProofs.PacketMeshClosure
open MemoryProofs.PacketProtocolPath MemoryProofs.PacketHamiltonianVolterra
open MemoryProofs.PacketContactConstruction (chipLift chipLift_apply)
open MemoryProofs.PacketReindexBounds
open MemoryProofs.PacketOrbitReturn (born)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Chip" => (I → Bool)
local notation "Joint" n:arg => (Chip × Registers (Freq → Bool) n)
local notation "Native" n:arg => (Sites I Freq n → Bool)

def nativeBasis (C : LabeledBasis rx rz) (n : ℕ) : Mat (Native n) :=
  qubitReindex I Freq n (chipLift C.U)

theorem nativeBasis_iso (C : LabeledBasis rx rz) (n : ℕ) :
    (nativeBasis rx rz C n)ᴴ*nativeBasis rx rz C n=1 := by
  unfold nativeBasis
  rw [qubitReindex_adjoint,← map_mul]
  have h : (chipLift (B := Registers (Freq → Bool) n) C.U)ᴴ=chipLift C.Uᴴ := by
    simp only [chipLift_apply,CarrierSwap.adj_tensor,Matrix.conjTranspose_one]
  rw [h,← map_mul,C.iso,map_one]
  convert (qubitReindex I Freq n).map_one using 1

theorem basisToNative_eq (C : LabeledBasis rx rz) (n : ℕ) (O : Mat (Joint n)) :
    basisToNative rx rz C n O =
      push (nativeBasis rx rz C n) (qubitReindex I Freq n O) := by
  change qubitReindex I Freq n (push (chipLift C.U) O)=_
  simp only [push,nativeBasis,qubitReindex_adjoint,map_mul]

theorem strip_nativeBasis (C : LabeledBasis rx rz) (n : ℕ) (O : Mat (Joint n)) :
    pull (nativeBasis rx rz C n) (basisToNative rx rz C n O)=qubitReindex I Freq n O := by
  rw [basisToNative_eq]
  let B := nativeBasis rx rz C n
  change Bᴴ*(B*qubitReindex I Freq n O*Bᴴ)*B=_
  calc
    _ = (Bᴴ*B)*qubitReindex I Freq n O*(Bᴴ*B) := by noncomm_ring
    _ = _ := by rw [show Bᴴ*B=1 from nativeBasis_iso rx rz C n,Matrix.one_mul,Matrix.mul_one]

theorem basisToNative_injective (C : LabeledBasis rx rz) (n : ℕ) :
    Function.Injective (basisToNative rx rz C n) := by
  intro A B h
  apply (qubitReindex I Freq n).injective
  rw [← strip_nativeBasis rx rz C n A,← strip_nativeBasis rx rz C n B,h]

theorem reindex_diagonal (n : ℕ) (f : Joint n → ℝ) :
    qubitReindex I Freq n (Diagonal.realDiag f) =
      Diagonal.realDiag (f ∘ qubitChart I Freq n) := by
  ext i j
  change Diagonal.realDiag f (qubitChart I Freq n i) (qubitChart I Freq n j)=_
  by_cases h : i=j
  · subst j
    simp [Diagonal.realDiag]
  · have other : qubitChart I Freq n i ≠ qubitChart I Freq n j :=
      fun eq => h ((qubitChart I Freq n).injective eq)
    simp [Diagonal.realDiag,Matrix.diagonal_apply,h,other]

theorem nativeBasis_check (C : LabeledBasis rx rz) (n : ℕ) (g : ℝ) (k : Fin n) (c : X ⊕ Z) :
    let f := fun i : Joint n =>
      if CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label i.1) c then (1:ℝ) else 0
    push (nativeBasis rx rz C n) (Diagonal.realDiag (f ∘ qubitChart I Freq n)) ∈
      algebra Bool ((termPatch rx rz (.inl c)).map (phaseSite k)) := by
  intro f
  rw [← reindex_diagonal,← basisToNative_eq]
  exact native_check_local rx rz C g n k c

theorem reindex_norm (n : ℕ) (O : Mat (Joint n)) :
    ‖qubitReindex I Freq n O‖=‖O‖ :=
  norm_reindex (qubitChart I Freq n).symm O

theorem reindex_moment (n : ℕ) (W : Mat (Joint n)) (ψ : EuclideanSpace ℂ (Joint n))
    (f : Joint n → ℝ) (θ : ℝ) :
    (∑ i : Native n, Real.exp (θ*f (qubitChart I Freq n i))*
        born (qubitReindex I Freq n W) (reindexVec (qubitChart I Freq n).symm ψ) i) =
      ∑ i, born W ψ i*Real.exp (θ*f i) :=
  moment_reindex (qubitChart I Freq n).symm W ψ f θ

variable [DecidableEq X] [DecidableEq Z]
local instance termDecidableEq : DecidableEq (Term rx rz) := Classical.decEq _

/-- Extensive local comparison budget before the final time integral. -/
def localBudget (p q d seedCap : ℕ) (T h μ m δ ε : ℝ) : ℝ :=
  let c := T*(seedCap*(2*d) : ℕ)*(2*h)*Real.exp ((2*h)*(q*(2*d) : ℕ)*T*Real.exp μ)*Real.exp μ
  let raw := m*((2*p*(q*d*h)*(d*h))*δ+ε)
  seedCap*(1+2*c)*(1-((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ))⁻¹*raw

/-- Transfer both energy moments at any time from the CSS mesh to the actual
simultaneous collision schedule. The field is a sum of supported
one-site operators and the check coordinate is the same one used by
the reference clock and the outcome laws. -/
theorem native_energy_at_time (C : LabeledBasis rx rz) (g dt : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ) (k : Fin n)
    (onsite : Sites I Freq n → Mat (Native n)) (V : Mat Chip)
    (field : (∑ x, onsite x)=qubitReindex I Freq n (chipLift V))
    (ψ : EuclideanSpace ℂ (Joint n)) (p q d N seedCap b₀ : ℕ)
    {θ T h μ m δ ε τ : ℝ} (ht : 0 ≤ τ) (endτ : τ ≤ duration (packets blocks dt n))
    (time : 0 ≤ dt) (mesh : dt/(r+1:ℝ) ≤ δ)
    (cap : blocks.length ≤ p)
    (partition : ∀ l ∈ packets blocks dt n, distinctBlocks l.2)
    (dis : ∀ b ∈ blocks, (↑b : Set (Term rx rz)).Pairwise
      (fun i j => Disjoint (termPatch rx rz i) (termPatch rx rz j)))
    (timeBound : 2*(p:ℝ)*duration (packets blocks dt n) ≤ T)
    (steps : p*((packets blocks dt n).length*(r+1)+1) ≤ N)
    (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
    (herm : ∀ i, (onsite i)ᴴ=onsite i)
    (he : 0 ≤ ε) (disorder : ∀ i, ‖onsite i‖ ≤ ε)
    (localX : ∀ i, onsite i ∈ algebra Bool {i})
    (physSize : (Fintype.card (Sites I Freq n):ℝ) ≤ m)
    (decay : ((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ) < 1)
    (small : θ*(b₀*(seedCap*(1+(2*d)*q)^N : ℕ)) ≤ 1) :
    let patch := fun j : Fin n × Term rx rz => (termPatch rx rz j.2).map (phaseSite j.1)
    let checkPatch := fun c : X ⊕ Z => patch (k,.inl c)
    let P := packets blocks dt n
    let S := packetMesh r P
    let H := terms (termInBasis rx rz C g) n
    let W := meshPath H S τ
    let U := propagate (physicalSchedule (physicalPhase H (chipLift (C.Uᴴ*V*C.U))) P) τ
    let e := fun i : Joint n => penaltyEnergy (rowMap rx) (rowMap rz) (C.label i.1)
    let budget := localBudget p q d seedCap T h μ m δ ε
    (∀ j, (patch j).card ≤ q) →
    (∀ i, (NativeSpinRates.siteChecks patch i).card ≤ d) →
    (∀ j, (patch j).Nonempty) →
    (∀ j, ‖nativeTerms (term rx rz g) n j‖ ≤ h) →
    (∀ z, (rawSeed patch p (fun y : Empty => nomatch y) z).card ≤ seedCap) →
    (∀ i, (NativeSpinRates.siteChecks checkPatch i).card ≤ b₀) →
    ‖pull U (Diagonal.realDiag e)-pull W (Diagonal.realDiag e)‖ ≤ 2*b₀*budget*τ ∧
      (∑ i, born U ψ i*Real.exp (θ*e i)) ≤
        Real.exp (3*θ*b₀*budget*τ)*(∑ i, born W ψ i*Real.exp (θ*e i)) := by
  intro patch checkPatch P S H W U e budget size inc nonempty strength seed checkInc
  let J := fun c (x : Joint n) =>
    if CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label x.1) c then (1:ℝ) else 0
  let K := fun c (x : Native n) => J c (qubitChart I Freq n x)
  have total : (∑ j, K j)=e ∘ qubitChart I Freq n := by
    funext x
    simp only [Finset.sum_apply,Function.comp_apply,e,K,J]
    rw [LogisticLocal.penalty_sum]
    simp only [CSSPhysicalReadout.bit,decide_eq_true_eq]
  have props (l : ℝ × List (Finset (Fin n × Term rx rz))) (hl : l ∈ P) :
      l.1=dt ∧ l.2.length=blocks.length := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    simp
  letI siteEq : DecidableEq (Sites I Freq n) := inferInstance
  have inc' (x : Sites I Freq n) :
      (univ.filter (fun j => x ∈ patch j)).card ≤ d := inc x
  have h := PacketHoldPrefix.packet_energy_at_time (nativeTerms (term rx rz g) n) P r
    onsite (fun y : Empty => nomatch y) patch (fun y : Empty => nomatch y) checkPatch K
    (nativeBasis rx rz C n) (reindexVec (qubitChart I Freq n).symm ψ)
    p q d N seedCap b₀ (θ := θ) (T := T) (h := h) (μ := μ) (m := m) (δ := δ) (ε := ε) (κ := 0) ht endτ
    (fun l hl => (props l hl).1.symm ▸ time) (fun l hl => (props l hl).1.symm ▸ mesh)
    (fun l hl => (props l hl).2.symm ▸ cap) partition
    (schedule_blocks_disjoint rx rz blocks dis dt n) timeBound steps hθ hT hh hμ
    (nativeBasis_iso rx rz C n) (native_term_hermitian rx rz C g n) (native_term_local rx rz g n)
    herm (fun y => nomatch y) size inc' nonempty strength localX (fun y => nomatch y) seed physSize he
    disorder (by simp) decay (nativeBasis_check rx rz C n g k)
    (fun j i => by simp [K,J]; split_ifs <;> norm_num)
    (fun j i => by simp [K,J]; split_ifs <;> norm_num) checkInc small
  dsimp only at h
  have uEq : pull (nativeBasis rx rz C n)
      (propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n)
        ((∑ x, onsite x)+(∑ y : Empty, nomatch y))) P) τ)=qubitReindex I Freq n U := by
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,field]
    rw [native_disordered_in_basis rx rz C g dt blocks n V,strip_nativeBasis]
  have fH : basisToNative rx rz C n ∘ H=nativeTerms (term rx rz g) n :=
    funext (native_basis_term rx rz C g n)
  have meshEq : meshPath (nativeTerms (term rx rz g) n) S τ = basisToNative rx rz C n W := by
    rw [← PacketMeshPrefix.mesh_cut,← fH,← map_meshProduct,PacketMeshPrefix.mesh_cut]
  have wEq : pull (nativeBasis rx rz C n) (meshPath (nativeTerms (term rx rz g) n) S τ)=
      qubitReindex I Freq n W := by
    rw [meshEq,strip_nativeBasis]
  unfold pull at uEq wEq
  rw [uEq,wEq,total] at h
  have mean := h.1
  change ‖pull _ _-pull _ _‖ ≤ _ at mean
  rw [← reindex_diagonal,show
    pull (qubitReindex I Freq n U) (qubitReindex I Freq n (Diagonal.realDiag e))-
        pull (qubitReindex I Freq n W) (qubitReindex I Freq n (Diagonal.realDiag e)) =
      qubitReindex I Freq n (pull U (Diagonal.realDiag e)-pull W (Diagonal.realDiag e)) by
    simp only [pull,qubitReindex_adjoint,map_mul,map_sub],reindex_norm] at mean
  refine ⟨by simpa only [budget,localBudget,add_zero] using mean,?_⟩
  have moment := h.2
  simp only [add_zero] at moment
  change (∑ i : Native n, Real.exp (θ*e (qubitChart I Freq n i))*
      born (qubitReindex I Freq n U) (reindexVec (qubitChart I Freq n).symm ψ) i) ≤
    Real.exp (3*θ*b₀*budget*τ)*
      (∑ i : Native n, Real.exp (θ*e (qubitChart I Freq n i))*
        born (qubitReindex I Freq n W) (reindexVec (qubitChart I Freq n).symm ψ) i) at moment
  simpa only [reindex_moment] using moment

/-- Transfer both energy moments from the CSS mesh to the actual
simultaneous collision schedule. The field is a sum of supported
one-site operators and the check coordinate is the same one used by
the reference clock and the outcome laws. -/
theorem native_energy_transfer (C : LabeledBasis rx rz) (g dt : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ) (k : Fin n)
    (onsite : Sites I Freq n → Mat (Native n)) (V : Mat Chip)
    (field : (∑ x, onsite x)=qubitReindex I Freq n (chipLift V))
    (ψ : EuclideanSpace ℂ (Joint n)) (p q d N seedCap b₀ : ℕ)
    {θ T h μ m δ ε : ℝ} (time : 0 ≤ dt) (mesh : dt/(r+1:ℝ) ≤ δ)
    (cap : blocks.length ≤ p)
    (partition : ∀ l ∈ packets blocks dt n, distinctBlocks l.2)
    (dis : ∀ b ∈ blocks, (↑b : Set (Term rx rz)).Pairwise
      (fun i j => Disjoint (termPatch rx rz i) (termPatch rx rz j)))
    (timeBound : 2*(p:ℝ)*duration (packets blocks dt n) ≤ T)
    (steps : p*((packets blocks dt n).length*(r+1)+1) ≤ N)
    (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
    (herm : ∀ i, (onsite i)ᴴ=onsite i)
    (he : 0 ≤ ε) (disorder : ∀ i, ‖onsite i‖ ≤ ε)
    (localX : ∀ i, onsite i ∈ algebra Bool {i})
    (physSize : (Fintype.card (Sites I Freq n):ℝ) ≤ m)
    (decay : ((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ) < 1)
    (small : θ*(b₀*(seedCap*(1+(2*d)*q)^N : ℕ)) ≤ 1) :
    let patch := fun j : Fin n × Term rx rz => (termPatch rx rz j.2).map (phaseSite j.1)
    let checkPatch := fun c : X ⊕ Z => patch (k,.inl c)
    let P := packets blocks dt n
    let S := packetMesh r P
    let H := terms (termInBasis rx rz C g) n
    let W := meshProduct H S
    let U := propagate (physicalSchedule (physicalPhase H (chipLift (C.Uᴴ*V*C.U))) P) (duration P)
    let e := fun i : Joint n => penaltyEnergy (rowMap rx) (rowMap rz) (C.label i.1)
    let budget := localBudget p q d seedCap T h μ m δ ε
    (∀ j, (patch j).card ≤ q) →
    (∀ i, (NativeSpinRates.siteChecks patch i).card ≤ d) →
    (∀ j, (patch j).Nonempty) →
    (∀ j, ‖nativeTerms (term rx rz g) n j‖ ≤ h) →
    (∀ z, (rawSeed patch p (fun y : Empty => nomatch y) z).card ≤ seedCap) →
    (∀ i, (NativeSpinRates.siteChecks checkPatch i).card ≤ b₀) →
    ‖pull U (Diagonal.realDiag e)-pull W (Diagonal.realDiag e)‖ ≤ 2*b₀*budget*duration P ∧
      (∑ i, born U ψ i*Real.exp (θ*e i)) ≤
        Real.exp (3*θ*b₀*budget*duration P)*(∑ i, born W ψ i*Real.exp (θ*e i)) := by
  intro patch checkPatch P S H W U e budget size inc nonempty strength seed checkInc
  have times (l : ℝ × List (Finset (Fin n × Term rx rz))) (hl : l ∈ P) : 0 ≤ l.1 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
    exact time
  have duration_nonneg : 0 ≤ duration P := List.sum_nonneg (fun x hx => by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    exact times l hl)
  have meshTimes (l : ℝ × List (Finset (Fin n × Term rx rz))) (hl : l ∈ S) : 0 ≤ l.1 := by
    obtain ⟨j,hj,rfl⟩ := packet_mesh_steps r P l hl
    exact div_nonneg (times j hj) (by positivity)
  have out := native_energy_at_time rx rz C g dt blocks n r k onsite V field ψ p q d N seedCap b₀
    duration_nonneg le_rfl time mesh cap partition dis timeBound steps hθ hT hh hμ herm he
    disorder localX physSize decay small size inc nonempty strength seed checkInc
  dsimp only at out
  have eq : meshPath H S (duration P)=W := by
    rw [← packet_mesh_duration r P,meshPath_terminal H S meshTimes]
  change _ ≤ _ ∧ _ at out
  rw [eq] at out
  exact out

end
end MemoryProofs.CSSHoldTransfer

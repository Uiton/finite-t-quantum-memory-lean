import MemoryProofs.PacketQubitStream
import MemoryProofs.CSSClockMean

namespace MemoryProofs.CSSPacketSchedule
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.LogisticLocal MemoryProofs.CSSPauliChecks MemoryProofs.CSSJointBasis
open MemoryProofs.CSSSyndromeBasis MemoryProofs.CSSPacketFrequencies MemoryProofs.CSSNativeLogicalClock
open MemoryProofs.FreshPacketStream MemoryProofs.PacketStreamSchedule MemoryProofs.PacketQubitStream
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolPath MemoryProofs.PacketHamiltonianVolterra
open MemoryProofs.PacketSupport MemoryProofs.PacketCheckReadout
open MemoryProofs.CSSPhysicalReadout (bit)
open MemoryProofs.CSSDecodedPauli (chipCheck syndromeType)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open MemoryProofs.ResonantPackets (withPacket)
open MemoryProofs.PacketContactConstruction (chipLift chipLift_apply)
open scoped BigOperators Matrix.L2OpNorm Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I X Z : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Sites₁" => I ⊕ Freq
local notation "ω" => frequency rx rz

/-- Every term of a simultaneous clean CSS collision keeps its own
label, including the chip penalties and the private-spin free energies. -/
abbrev Term := (X ⊕ Z) ⊕ (Freq ⊕ Freq)

local instance termDecidableEq : DecidableEq (Term rx rz) := Classical.decEq _

def term (g : ℝ) : Term rx rz → Op Sites₁ Bool
  | .inl c => PhysicalCNOT.penalty (check (chip I Freq) (CSSPauliChecks.row rx rz c) (axis c))
  | .inr (.inl j) => ModeTensor.localOp (Sum.inr j : Sites₁)
      (Diagonal.realDiag (PrivatePacket.spinEnergy (ω j)))
  | .inr (.inr j) => (g:ℂ) • nativeContact rx rz ω (owner rx rz) j

def termPatch : Term rx rz → Finset Sites₁
  | .inl c => patch (chip I Freq) (CSSPauliChecks.row rx rz c)
  | .inr (.inl j) => {(Sum.inr j : Sites₁)}
  | .inr (.inr j) => canonicalPatch rx rz j

omit [DecidableEq X] [DecidableEq Z] in
theorem sum_terms (g : ℝ) :
    (∑ j, term rx rz g j) = nativeHamiltonian rx rz ω (owner rx rz) g := by
  simp only [Fintype.sum_sum_type,term,nativeHamiltonian,nativeBare,smul_sum,add_assoc]

omit [DecidableEq X] [DecidableEq Z] in
theorem term_local (g : ℝ) (j : Term rx rz) :
    term rx rz g j ∈ algebra Bool (termPatch rx rz j) := by
  rcases j with c | j | j
  · let p := patch (chip I Freq) (CSSPauliChecks.row rx rz c)
    exact (algebra Bool p).smul_mem ((algebra Bool p).sub_mem
      (algebra Bool p).one_mem (check_local _ _ (axis c))) _
  · exact site _ (mem_singleton_self _) _
  · exact (algebra Bool _).smul_mem (canonical_contact_local rx rz j) _

omit [DecidableEq X] [DecidableEq Z] in
/-- All the actual local generators retain their support after insertion
at the active phase on the enlarged physical register. -/
theorem native_term_local (g : ℝ) (n : ℕ) (j : Fin n × Term rx rz) :
    nativeTerms (term rx rz g) n j ∈
      algebra Bool ((termPatch rx rz j.2).map (phaseSite j.1)) :=
  nativeLift_local j.1 _ (term_local rx rz g j.2)

omit [DecidableEq X] [DecidableEq Z] in
/-- The per-packet coloring witnesses disjoint support for every full
register block to which the collision comparison is applied. -/
theorem schedule_blocks_disjoint (blocks : List (Finset (Term rx rz)))
    (disjoint : ∀ b ∈ blocks, (↑b : Set (Term rx rz)).Pairwise
      (fun i j => Disjoint (termPatch rx rz i) (termPatch rx rz j)))
    (dt : ℝ) (n : ℕ) (l : ℝ × List (Finset (Fin n × Term rx rz)))
    (hl : l ∈ packets blocks dt n) (b : Finset (Fin n × Term rx rz)) (hb : b ∈ l.2) :
    (↑b : Set (Fin n × Term rx rz)).Pairwise
      (fun i j => Disjoint ((termPatch rx rz i.2).map (phaseSite i.1))
        ((termPatch rx rz j.2).map (phaseSite j.1))) := by
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  intro i hi j hj neq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hj
  exact (Finset.disjoint_map _).mpr (disjoint c hc hp hq (fun eq => neq (congrArg (phaseLabel k) eq)))

omit [DecidableEq X] [DecidableEq Z] in
theorem split_joint_product (V : Mat (I → Bool))
    (W : Mat ((I → Bool) × (Freq → Bool))) :
    splitOperator (joint V*W*(joint V)ᴴ) = chipLift V*W*chipLift Vᴴ := by
  let e := (CSSJointBasis.split I Freq).symm
  let A := joint (J := Freq) V
  change (A*W*Aᴴ).submatrix e e=_
  rw [← Matrix.submatrix_mul_equiv (A*W) Aᴴ e (Equiv.refl _) e,
      ← Matrix.submatrix_mul_equiv A W e (Equiv.refl _) (Equiv.refl _)]
  have basis : A.submatrix e (Equiv.refl _) = chipLift V := by
    ext x y
    simp only [A,e,joint,Matrix.submatrix_apply,Equiv.apply_symm_apply,Equiv.refl_apply,id_eq,chipLift_apply]
  have adj : Aᴴ.submatrix (Equiv.refl _) e=chipLift (B := Freq → Bool) Vᴴ := by
    rw [← Matrix.conjTranspose_submatrix,basis]
    simp only [chipLift_apply,CarrierSwap.adj_tensor,Matrix.conjTranspose_one]
  rw [basis,adj]
  rfl

/-- The physical full-register schedule built from the CSS penalties,
packet energies and simultaneous exchanges has exactly the clean endpoint
used by the clock comparison, expressed in the shared chip check basis. -/
theorem clean_schedule_endpoint
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1) (hdt : 0 ≤ dt)
    (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (blocks : List (Finset (Term rx rz))) (cover : usedContacts blocks=univ) (n : ℕ) :
    let P := packets blocks dt n
    let V := (labeledBasis rx rz orth).U
    propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n) 0) P) (duration P) =
      qubitReindex I Freq n (chipLift V*stream (CSSClockMean.cleanCollision rx rz orth g dt) n*chipLift Vᴴ) := by
  dsimp only
  rw [native_physical_endpoint _ blocks cover dt hdt n, sum_terms]
  let V := (labeledBasis rx rz orth).U
  have single := (clock_from_rows rx rz orth β g dt α angle ha ha1
    (fun _ => 0) (show 0 ≤ (0:ℝ) from le_rfl) ∅ (fun _ _ _ => rfl)
    w₀ d₀ wpos width degree).1
  change evolution (nativeHamiltonian rx rz ω (owner rx rz) g) dt =
    joint V*CSSClockMean.cleanCollision rx rz orth g dt*(joint V)ᴴ at single
  rw [single,split_joint_product,stream_chip_conj _ _ (labeledBasis rx rz orth).iso]

local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)

/-- The occupied-check energy observable on the chip before adjoining
the idle packet registers. -/
def chipEnergy : Mat (I → Bool) :=
  ∑ c : X ⊕ Z, PhysicalCNOT.penalty (chipCheck rx rz c)

omit [DecidableEq X] [DecidableEq Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem chip_energy_basis (orth : ∀ x z, ∑ i, rx x i*rz z i=0) :
    let C := labeledBasis rx rz orth
    chipEnergy rx rz=push C.U (Diagonal.realDiag (E ∘ C.label)) := by
  let C := labeledBasis rx rz orth
  let f (c : X ⊕ Z) (x : I → Bool) : ℝ :=
    if checkBit (rowMap rx) (rowMap rz) (C.label x) c ≠ 0 then 1 else 0
  have sign (c : X ⊕ Z) :
      PhysicalCNOT.penalty (chipCheck rx rz c)*C.U=C.U*Diagonal.realDiag (f c) := by
    simpa only [checkProjector,if_true,f,bit,decide_eq_true_iff] using
      projector_action (chipCheck rx rz c) C.U
        (fun x => bit (rowMap rx) (rowMap rz) (C.label x) c) (C.checkAction c) true
  have diag : (∑ c, Diagonal.realDiag (f c))=Diagonal.realDiag (E ∘ C.label) := by
    ext a b
    by_cases eq : a=b
    · subst b
      simp only [Matrix.sum_apply,Diagonal.realDiag,Matrix.diagonal_apply_eq,← Complex.ofReal_sum,
        Function.comp_apply]
      exact congrArg Complex.ofReal (penalty_sum _ _ (C.label a)).symm
    · simp [Matrix.sum_apply,Diagonal.realDiag,Matrix.diagonal_apply,eq]
  have actions : chipEnergy rx rz*C.U=C.U*Diagonal.realDiag (E ∘ C.label) := by
    simp only [chipEnergy,Matrix.sum_mul,sign,← Matrix.mul_sum,diag]
  change chipEnergy rx rz = push C.U _
  rw [push,← actions,Matrix.mul_assoc,C.onto,Matrix.mul_one]

/-- The exact native schedule, loaded from the chip and all fresh thermal
packets, has the same chip energy mean as the stream in the CSS basis. -/
theorem clean_schedule_loaded_mean
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1) (hdt : 0 ≤ dt)
    (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (blocks : List (Finset (Term rx rz))) (cover : usedContacts blocks=univ)
    (n : ℕ) (ρ : Mat (I → Bool)) :
    let P := packets blocks dt n
    let C := labeledBasis rx rz orth
    let F := qubitReindex I Freq n
    let b := streamEnergy (PrivatePacket.energy ω) n
    let σ := F (withPacket (push C.U ρ) b β)
    let U := propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n) 0) P) (duration P)
    Thermal.expect (push U σ) (F (chipLift (chipEnergy rx rz))) =
      Thermal.expect (push (stream (CSSClockMean.cleanCollision rx rz orth g dt) n) (withPacket ρ b β))
        (Diagonal.realDiag fun i => E (C.label i.1)) := by
  dsimp only
  rw [clean_schedule_endpoint rx rz orth β g dt α angle ha ha1 hdt
    w₀ d₀ wpos width degree blocks cover n]
  let C := labeledBasis rx rz orth
  let F := qubitReindex I Freq n
  let L : Mat (I → Bool) →ₐ[ℂ] Mat ((I → Bool) × Registers (Freq → Bool) n) := chipLift
  let B := L C.U
  let U := stream (CSSClockMean.cleanCollision rx rz orth g dt) n
  let b := streamEnergy (PrivatePacket.energy ω) n
  let G := Diagonal.realDiag (E ∘ C.label)
  have adj : Bᴴ=L C.Uᴴ := by simp only [B,L,chipLift_apply,CarrierSwap.adj_tensor,Matrix.conjTranspose_one]
  have iso : Bᴴ*B=1 := by rw [adj,← map_mul,C.iso,map_one]
  have load : withPacket (push C.U ρ) b β = push B (withPacket ρ b β) := by
    have expand (Q : Mat (I → Bool)) :
        withPacket Q b β=Q ⊗ₖ Diagonal.realDiag (ResonantPackets.probability b β) := by
      ext ⟨x,i⟩ ⟨y,j⟩
      simp [withPacket,Matrix.kronecker_apply,Diagonal.realDiag,Matrix.diagonal_apply]
    rw [expand,expand]
    unfold push
    rw [adj]
    simp only [L,B,chipLift_apply,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have obs : L (chipEnergy rx rz)=push B (L G) := by
    rw [chip_energy_basis rx rz orth,push,push,map_mul,map_mul,adj]
  have conj :
      push (push B U) (push B (withPacket ρ b β))=push B (push U (withPacket ρ b β)) := by
    let σ := withPacket ρ b β
    unfold push
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = B*U*(Bᴴ*B)*σ*(Bᴴ*B)*Uᴴ*Bᴴ := by noncomm_ring
      _ = _ := by simp only [σ,iso,Matrix.mul_one,Matrix.mul_assoc]
  change Thermal.expect (push (F (B*U*L C.Uᴴ)) (F (withPacket (push C.U ρ) b β)))
    (F (L (chipEnergy rx rz)))=_
  rw [← adj,load,obs]
  change Thermal.expect (push (F (push B U)) (F (push B (withPacket ρ b β)))) (F (push B (L G)))=_
  have pushMap (W σ : Mat ((I → Bool) × Registers (Freq → Bool) n)) :
      push (F W) (F σ)=F (push W σ) := by
    simp only [push,qubitReindex_adjoint,F,map_mul]
  rw [pushMap,qubitReindex_expect,conj,Thermal.transport]
  have pullPush : pull B (push B (L G))=L G := by
    unfold pull push
    calc _ = (Bᴴ*B)*L G*(Bᴴ*B) := by noncomm_ring
         _ = _ := by rw [iso,Matrix.one_mul,Matrix.mul_one]
  rw [pullPush]
  exact congrArg (Thermal.expect (push U (withPacket ρ b β))) (PacketOperatorClock.lift_realDiag _)

/-- The entrance-band energy bound applies to the actual time-ordered,
thermally loaded CSS Hamiltonian schedule on the full physical register. -/
theorem clean_schedule_mean_from_band
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1) (hdt : 0 ≤ dt)
    {t : ℝ} (ht : 0 ≤ t) (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (blocks : List (Finset (Term rx rz))) (cover : usedContacts blocks=univ)
    (ρ : Mat (I → Bool)) (pos : ρ.PosSemidef) (normalized : ρ.trace=1) (cut center : ℝ)
    (supported : (1-PacketOrbitReturn.upperBand (E ∘ (labeledBasis rx rz orth).label) cut)*ρ=ρ)
    (reference : ∀ a : syndromeType rx rz, E a ≤ cut →
      LogisticSemigroup.clock E (fun p x => x+shift rx rz p) β t E a ≤ center) :
    let n := ⌈t/α^2⌉₊
    let P := packets blocks dt n
    let C := labeledBasis rx rz orth
    let F := qubitReindex I Freq n
    let b := streamEnergy (PrivatePacket.energy ω) n
    let σ := F (withPacket (push C.U ρ) b β)
    let U := propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n) 0) P) (duration P)
    Thermal.expect (push U σ) (F (chipLift (chipEnergy rx rz))) ≤
      center+(Fintype.card (X ⊕ Z):ℝ)*CSSClockMean.energyError w₀ d₀ t*α := by
  dsimp only
  rw [clean_schedule_loaded_mean rx rz orth β g dt α angle ha ha1 hdt
    w₀ d₀ wpos width degree blocks cover ⌈t/α^2⌉₊ ρ]
  exact CSSClockMean.stream_energy_mean_from_band rx rz orth β g dt α angle ha ha1
    ht w₀ d₀ wpos width degree ρ pos normalized cut center supported reference

end
end MemoryProofs.CSSPacketSchedule

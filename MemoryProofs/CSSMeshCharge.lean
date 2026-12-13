import MemoryProofs.CSSPacketSchedule
import MemoryProofs.PacketStreamCharge

namespace MemoryProofs.CSSMeshCharge
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPauliChecks MemoryProofs.LogisticLocal MemoryProofs.CSSDecodedPauli
open MemoryProofs.CSSJointBasis MemoryProofs.CSSSyndromeBasis MemoryProofs.CSSPacketFrequencies
open MemoryProofs.CSSNativeLogicalClock MemoryProofs.CSSPhysicalContacts MemoryProofs.CSSContactBounds
open MemoryProofs.CSSPhysicalReadout (bit)
open MemoryProofs.PacketCheckReadout (sign projector_action checkProjector)
open MemoryProofs.PacketContactConstruction (chipLift packetComponent)
open MemoryProofs.PacketOperatorClock (lift_realDiag)
open MemoryProofs.PacketSupport MemoryProofs.PacketCharge MemoryProofs.PacketStreamCharge
open MemoryProofs.PacketStreamSchedule MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolSubdivision
open MemoryProofs.PacketThermalReturn MemoryProofs.FreshPacketStream
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {I X Z : Type*} [Fintype I] [DecidableEq I]
  [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Syn" => syndromeType rx rz
local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)
local notation "coord" => bit (rowMap rx) (rowMap rz)
local notation "ω" => frequency rx rz
local notation "Chip" => (I → Bool)
local notation "Pair" => ((I → Bool) × (Freq → Bool))

def signOf (label : Chip → Syn) (c : X ⊕ Z) (i : Chip) : ℝ :=
  sign (coord (label i) c)

def oddOn (c : X ⊕ Z) (j : Freq) : Bool :=
  coord (shift rx rz (owner rx rz j)) c

def oneRead (label : Chip → Syn) (c : X ⊕ Z) (i : Pair) : ℝ :=
  if coord (label i.1) c then 1 else 0

def numberRead (j : Freq) (i : Pair) : ℝ := PrivatePacket.spinEnergy (ω j) (i.2 j)

def termInBasis (C : LabeledBasis rx rz) (g : ℝ) : CSSPacketSchedule.Term rx rz → Mat Pair
  | .inl c => Diagonal.realDiag (oneRead rx rz C.label c)
  | .inr (.inl j) => Diagonal.realDiag (numberRead rx rz j)
  | .inr (.inr j) => (g:ℂ) • PrivatePacket.contact (E ∘ C.label) ω j (decoded C.U (owner rx rz j))

omit [DecidableEq X] [DecidableEq Z] in
private theorem chip_signs (C : LabeledBasis rx rz) (c : X ⊕ Z) :
    check (chip I Freq) (CSSPauliChecks.row rx rz c) (axis c) * joint C.U =
      joint C.U * Diagonal.realDiag (fun i : Pair => signOf rx rz C.label c i.1) := by
  rw [← lift_realDiag (signOf rx rz C.label c)]
  exact chip_action C.U _ _ _
    (lift_check (J := Freq) (CSSPauliChecks.row rx rz c) (axis c)) (C.checkAction c)

omit [DecidableEq X] [DecidableEq Z] in
private theorem contact_action (C : LabeledBasis rx rz) (j : Freq) :
    nativeContact rx rz ω (owner rx rz) j*joint C.U =
      joint C.U*PrivatePacket.contact (E ∘ C.label) ω j (decoded C.U (owner rx rz j)) := by
  let p := owner rx rz j
  let A := raw ((Sum.inl p.1 : I ⊕ Freq),p.2)
  let R := unitPacket (Sum.inr j : I ⊕ Freq) (ω j)
  let Q (c : X ⊕ Z) := check (chip I Freq) (CSSPauliChecks.row rx rz c) (axis c)
  let P (c : X ⊕ Z) := patch (chip I Freq) (CSSPauliChecks.row rx rz c)
  have pauli : A * joint C.U=joint C.U * chipLift (decoded C.U p) :=
    chip_action C.U A (raw p) _ (lift_chip_site p.1 (spin p.2)) (decoded_action C.U C.onto p)
  have packet : R * joint C.U=joint C.U*((1:Mat Chip) ⊗ₖ packetComponent ω j) :=
    packet_action C.U R _ (lift_packet_site j (if ω j=0 then PrivatePacket.flip else PrivatePacket.raising))
  have adjoint : Rᴴ * joint C.U=joint C.U*((1:Mat Chip) ⊗ₖ (packetComponent ω j)ᴴ) := by
    apply packet_action
    let r : Mat Bool := if ω j=0 then PrivatePacket.flip else PrivatePacket.raising
    change ((ModeTensor.localOp (Sum.inr j : I ⊕ Freq) r)ᴴ).submatrix
      (split I Freq).symm (split I Freq).symm = _
    rw [ModeTensor.local_adjoint,lift_packet_site]
    change _ = (1:Mat Chip) ⊗ₖ (ModeTensor.localOp j r)ᴴ
    rw [ModeTensor.local_adjoint]
  exact (css_contact_spec_labeled (rowMap rx) (rowMap rz) C.label (joint C.U)
    (joint_iso C.U C.iso) Q (shift rx rz p) A R (decoded C.U p) ω j (label_nonneg rx rz j)
    (raw_herm _) (raw_square _) (decoded_herm _ _) (decoded_shift rx rz C.U C.label C.checkAction p)
    pauli packet adjoint (fun c => check_herm _ _ (axis c)) (chip_signs rx rz C)
    P (.inl p.1) (.inr j) (fun c => check_local _ _ (axis c))
    (site _ (mem_singleton_self _) _) (site _ (mem_singleton_self _) _)).1

omit [DecidableEq X] [DecidableEq Z] in
private theorem spin_number_diagonal (j : Freq) :
    ModeTensor.localOp j (Diagonal.realDiag (PrivatePacket.spinEnergy (ω j))) =
      Diagonal.realDiag (fun b : Freq → Bool => PrivatePacket.spinEnergy (ω j) (b j)) := by
  ext x y
  by_cases eq : x=y
  · subst y
    simp only [ModeTensor.diag_local,Diagonal.realDiag,Matrix.diagonal_apply_eq]
  · obtain ⟨k,ne⟩ := Function.ne_iff.mp eq
    unfold ModeTensor.localOp ModeTensor.tensor Diagonal.realDiag
    rw [Matrix.diagonal_apply_ne _ eq]
    apply prod_eq_zero (mem_univ k)
    by_cases same : j=k <;> simp [same,Matrix.diagonal_apply,Matrix.one_apply,ne]

omit [DecidableEq X] [DecidableEq Z] in
/-- The native clean term list and its basis representation intertwine
one term at a time. The mesh does not have to use the simultaneous sum. -/
theorem term_basis_action (C : LabeledBasis rx rz) (g : ℝ) (j : CSSPacketSchedule.Term rx rz) :
    CSSPacketSchedule.term rx rz g j*joint C.U=joint C.U*termInBasis rx rz C g j := by
  rcases j with c | j | j
  · simpa only [CSSPacketSchedule.term,termInBasis,oneRead,checkProjector,if_true,
      signOf] using projector_action
        (check (chip I Freq) (CSSPauliChecks.row rx rz c) (axis c)) (joint C.U)
        (fun i : Pair => coord (C.label i.1) c) (chip_signs rx rz C c) true
  · let M := Diagonal.realDiag (PrivatePacket.spinEnergy (ω j))
    have act := packet_action C.U (ModeTensor.localOp (Sum.inr j : I ⊕ Freq) M) _
      (lift_packet_site (I := I) j M)
    rw [spin_number_diagonal rx rz j] at act
    have tensor : (1:Mat Chip) ⊗ₖ Diagonal.realDiag (fun b : Freq → Bool => PrivatePacket.spinEnergy (ω j) (b j)) =
        Diagonal.realDiag (numberRead rx rz j) := by
      ext ⟨x,p⟩ ⟨y,q⟩
      by_cases h : x=y <;> by_cases k : p=q <;>
        simp [numberRead,Matrix.kronecker_apply,Matrix.one_apply,Diagonal.realDiag,Matrix.diagonal_apply,h,k]
    rw [tensor] at act
    exact act
  · simp only [CSSPacketSchedule.term,termInBasis,Matrix.smul_mul,Matrix.mul_smul,contact_action rx rz C]

omit [DecidableEq I] [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
private theorem sign_add (a b : Syn) (c : X ⊕ Z) :
    sign (coord (a+b) c)=sign (coord a c)*sign (coord b c) := by
  simp only [bit,checkBit_add]
  generalize checkBit (rowMap rx) (rowMap rz) a c=x
  generalize checkBit (rowMap rx) (rowMap rz) b c=y
  have two : (2:ZMod 2)=0 := by decide
  fin_cases x <;> fin_cases y <;> norm_num [sign,two]
  all_goals exact two

omit [DecidableEq X] [DecidableEq Z] in
private theorem pauli_check_sign (C : LabeledBasis rx rz) (c : X ⊕ Z) (j : Freq) :
    Diagonal.realDiag (signOf rx rz C.label c)*decoded C.U (owner rx rz j) =
      (contactSign (oddOn rx rz c) j:ℂ) •
        (decoded C.U (owner rx rz j)*Diagonal.realDiag (signOf rx rz C.label c)) := by
  ext y x
  simp only [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases nz : decoded C.U (owner rx rz j) y x ≠ 0
  · rw [signOf,decoded_shift rx rz C.U C.label C.checkAction _ _ _ nz,sign_add,Complex.ofReal_mul]
    have h : contactSign (oddOn rx rz c) j=sign (coord (shift rx rz (owner rx rz j)) c) := rfl
    rw [h]
    unfold signOf
    ring
  · rw [not_ne_iff.mp nz,mul_zero,zero_mul,mul_zero]

omit [DecidableEq X] [DecidableEq Z] in
/-- Every actual clean term in the check basis conserves each check
sign with its associated product of private packet signs. -/
theorem term_check_charge (C : LabeledBasis rx rz) (g : ℝ) (c : X ⊕ Z)
    (j : CSSPacketSchedule.Term rx rz) :
    Commute (Diagonal.realDiag fun i : Pair =>
      signOf rx rz C.label c i.1*packetSign (oddOn rx rz c) i.2) (termInBasis rx rz C g j) := by
  rcases j with i | j | j
  · show _*_=_*_
    simp only [termInBasis,Diagonal.realDiag,Matrix.diagonal_mul_diagonal,mul_comm]
  · show _*_=_*_
    simp only [termInBasis,Diagonal.realDiag,Matrix.diagonal_mul_diagonal,mul_comm]
  · let D := Diagonal.realDiag (signOf rx rz C.label c)
    let b := packetSign (oddOn rx rz c)
    have tensor : D ⊗ₖ Diagonal.realDiag b = Diagonal.realDiag (fun i : Pair => signOf rx rz C.label c i.1*b i.2) := by
      ext ⟨x,p⟩ ⟨y,q⟩
      by_cases h : x=y <;> by_cases k : p=q <;>
        simp [D,Matrix.kronecker_apply,Diagonal.realDiag,Matrix.diagonal_apply,h,k,Complex.ofReal_mul]
    dsimp only [termInBasis]
    rw [← tensor,PrivatePacket.contact]
    apply Commute.smul_right
    apply Commute.smul_right
    exact private_exchange_charge (E ∘ C.label) (PrivatePacket.energy ω) (ω j) D
      (decoded C.U (owner rx rz j)) (oddOn rx rz c) j PrivatePacket.flip
      (by simp [D,Diagonal.realDiag,Matrix.diagonal_conjTranspose])
      (by show _*_=_*_; simp only [D,Diagonal.realDiag,Matrix.diagonal_mul_diagonal,mul_comm])
      (pauli_check_sign rx rz C c j)
      (fun k => by cases k <;> simp [PrivatePacket.flip])

omit [DecidableEq X] [DecidableEq Z] in
/-- The whole refined clean circuit preserves the chip check algebra
after compression of the actual fresh packet register. -/
theorem stream_check_charge (C : LabeledBasis rx rz) (g dt β : ℝ)
    (blocks : List (Finset (CSSPacketSchedule.Term rx rz))) (n r : ℕ) (c : X ⊕ Z)
    (f : Chip × Registers (Freq → Bool) n → ℝ) :
    let W := meshProduct (terms (termInBasis rx rz C g) n) (packetMesh r (packets blocks dt n))
    let b := streamEnergy (PrivatePacket.energy ω) n
    Commute (Diagonal.realDiag (signOf rx rz C.label c))
      (thermalCompress b β (pull W (Diagonal.realDiag f))) :=
  mesh_stream_charge (termInBasis rx rz C g) blocks (signOf rx rz C.label c)
    (packetSign (oddOn rx rz c)) (packet_sign_ne_zero _) (term_check_charge rx rz C g c)
    dt β n r (PrivatePacket.energy ω) f

def syndromeProjector (C : LabeledBasis rx rz) (a : Syn) : Mat Chip :=
  Diagonal.realDiag (fun i => if C.label i=a then 1 else 0)

omit [DecidableEq I] [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
private theorem coord_eq (a b : Syn) (h : ∀ c, coord a c=coord b c) : a=b := by
  have hb (c : X ⊕ Z) : checkBit (rowMap rx) (rowMap rz) a c=checkBit (rowMap rx) (rowMap rz) b c := by
    have hh := h c
    dsimp only [bit] at hh
    generalize checkBit (rowMap rx) (rowMap rz) a c=x at hh ⊢
    generalize checkBit (rowMap rx) (rowMap rz) b c=y at hh ⊢
    fin_cases x <;> fin_cases y <;> simp_all
  apply Prod.ext <;> apply Subtype.ext <;> funext i
  · exact hb (.inl i)
  · exact hb (.inr i)

omit [DecidableEq X] [DecidableEq Z] in
/-- Actual thermal compression of the CSS mesh preserves every sharp
syndrome projector. This covers all band moments and outcome tests. -/
theorem stream_sector_charge (C : LabeledBasis rx rz) (g dt β : ℝ)
    (blocks : List (Finset (CSSPacketSchedule.Term rx rz))) (n r : ℕ) (a : Syn)
    (f : Chip × Registers (Freq → Bool) n → ℝ) :
    let W := meshProduct (terms (termInBasis rx rz C g) n) (packetMesh r (packets blocks dt n))
    let b := streamEnergy (PrivatePacket.energy ω) n
    Commute (syndromeProjector rx rz C a) (thermalCompress b β (pull W (Diagonal.realDiag f))) := by
  dsimp only
  let Q := (univ : Finset (X ⊕ Z)).toList
  let W := meshProduct (terms (termInBasis rx rz C g) n) (packetMesh r (packets blocks dt n))
  let b := streamEnergy (PrivatePacket.energy ω) n
  let T := thermalCompress b β (pull W (Diagonal.realDiag f))
  have fact :
      syndromeProjector rx rz C a =
        (Q.map fun c => (1/2:ℂ) • (1+(sign (coord a c):ℂ) • Diagonal.realDiag (signOf rx rz C.label c))).prod := by
    have eq (i : Chip) : (∀ c ∈ Q, coord (C.label i) c=coord a c) ↔ C.label i=a := by
      constructor
      · intro h
        exact coord_eq rx rz _ _ (fun c => h c (by simp [Q]))
      · intro h
        simp [h]
    simpa only [syndromeProjector,eq,sign,signOf] using
      (syndrome_mask_factors Q (fun i => coord (C.label i)) (coord a))
  change Commute (syndromeProjector rx rz C a) T
  rw [fact]
  apply (Commute.list_prod_right _ T ?_).symm
  intro A ha
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
  have co : Commute (Diagonal.realDiag (signOf rx rz C.label c)) T :=
    stream_check_charge rx rz C g dt β blocks n r c f
  exact (((Commute.one_left T).add_left (co.smul_left _)).smul_left _).symm

end
end MemoryProofs.CSSMeshCharge

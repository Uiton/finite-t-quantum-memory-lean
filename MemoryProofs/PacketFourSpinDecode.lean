import MemoryProofs.CNOT
import MemoryProofs.PacketIntegerReplay
import Mathlib.Tactic

namespace MemoryProofs.PacketFourSpinDecode

open MemoryProofs.CNOT MemoryProofs.PacketIntegerReplay
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

abbrev Mask := Bits (Fin 4)

/-- The two pair parity checks in the finite control. -/
def syndrome (x : Mask) : Bit × Bit :=
  (x 0+x 1,x 2+x 3)

/-- Correct each pair's odd syndrome on that pair's first site. -/
def correct (s : Bit × Bit) : Mask :=
  fun i => if i=0 then s.1 else if i=2 then s.2 else 0

def leftPair : Mask := fun i => if i<2 then 1 else 0
def rightPair : Mask := fun i => if i<2 then 0 else 1
def fullCheck : Mask := fun _ => 1

theorem full_check_split : fullCheck=leftPair+rightPair := by
  funext i
  fin_cases i <;> decide

private theorem add_cancel (a b : Bit) : a+(a+b)=b := by
  rw [← add_assoc,add_self_bit,zero_add]

/-- The decoded X mask is a representative of the one logical X using
the first pair, up to a multiple of the actual XXXX stabilizer. -/
theorem corrected_logical_mask (x : Mask) :
    x+correct (syndrome x)=(x 1+x 3) • leftPair+x 3 • fullCheck := by
  have split : x+correct (syndrome x)=x 1 • leftPair+x 3 • rightPair := by
    funext i
    fin_cases i <;>
      simp [Pi.add_apply,Pi.smul_apply,correct,syndrome,leftPair,rightPair,
        smul_eq_mul,add_cancel]
  rw [split,full_check_split,smul_add,add_smul]
  have eqv : x 3 • leftPair+x 3 • leftPair=0 := by
    funext i
    exact add_self_bit _
  rw [show x 1 • leftPair + x 3 • leftPair + (x 3 • leftPair+x 3 • rightPair)=
    (x 1 • leftPair+x 3 • rightPair)+(x 3 • leftPair+x 3 • leftPair) by abel]
  rw [eqv,add_zero]

/-- The reference law keeps eight bits, four for each CSS bank. Its
decoded logical label is the parity of bits 1 and 3 in each bank. -/
def packedLogical (x : ℕ) : Bit × Bit :=
  ((↑((x/2)%2):Bit)+(↑((x/8)%2):Bit),(↑((x/32)%2):Bit)+(↑((x/128)%2):Bit))

theorem packed_success (x : ℕ) :
    packedLogical x=0 ↔ (x/2)%2=(x/8)%2 ∧ (x/32)%2=(x/128)%2 := by
  have bit_sum (a b : ℕ) (ha : a<2) (hb : b<2) :
      (a:Bit)+(b:Bit)=0 ↔ a=b := by
    interval_cases a <;> interval_cases b <;> decide
  change ((↑((x/2)%2):Bit)+(↑((x/8)%2):Bit),(↑((x/32)%2):Bit)+(↑((x/128)%2):Bit))=(0,0) ↔ _
  rw [Prod.mk.injEq,bit_sum _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
    bit_sum _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]

/-- The executable success bit is precisely zero decoded logical parity. -/
theorem replay_decoder_correct (x : ℕ) : decoded x=true ↔ packedLogical x=0 := by
  simp [decoded,packed_success]

theorem pulseMask_closed (odd : Bool) : ∀ x : Fin 256, pulseMask odd x<256 := by
  cases odd <;> decide

theorem pulseMask_inverse (odd : Bool) : ∀ x : Fin 256, pulseMask odd (pulseMask odd x)=x := by
  cases odd <;> decide

theorem packed_cnot (odd : Bool) : ∀ x : Fin 256,
    packedLogical (pulseMask odd x)=
      if odd then ((packedLogical x).1+(packedLogical x).2,(packedLogical x).2)
      else ((packedLogical x).1,(packedLogical x).2+(packedLogical x).1) := by
  cases odd <;> decide

end MemoryProofs.PacketFourSpinDecode

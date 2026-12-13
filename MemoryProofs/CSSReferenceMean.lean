import MemoryProofs.PacketReferenceSlack
import MemoryProofs.CSSPacketSchedule

namespace MemoryProofs.CSSReferenceMean
open Finset Matrix MemoryProofs.Barrier MemoryProofs.SafeSwap MemoryProofs.Thermal
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSDecodedPauli MemoryProofs.LogisticLocal
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open MemoryProofs.LogisticSemigroup (clock)
open MemoryProofs.LogisticDirichlet MemoryProofs.LogisticPaths MemoryProofs.PacketReferenceSlack
open scoped BigOperators ComplexOrder Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
variable [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Syn" => syndromeType rx rz
local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)
local notation "M" => Fintype.card I

def sites (p : I × Axis) (x : Syn) : Syn := x+shift rx rz p

omit [DecidableEq I] [Fintype X] [Fintype Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem translate_involutive (δ : Syn) : Function.Involutive (fun x => x+δ) := by
  intro x
  have two : δ+δ=0 := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> exact CNOT.add_self_bit _
  change x+δ+δ=x
  rw [add_assoc,two,add_zero]

omit [Fintype X] [Fintype Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem sites_involutive (p : I × Axis) : Function.Involutive (sites rx rz p) :=
  translate_involutive rx rz (shift rx rz p)

omit [Fintype X] [Fintype Z] in
/-- A syndrome pair is an image of two binary words. This elementary
bound suffices for the low-temperature reference estimate. -/
theorem syndrome_entropy :
    (Fintype.card Syn:ℝ) ≤ Real.exp ((2*Real.log 2)*M) := by
  let f : Bits I × Bits I → Syn := fun p =>
    (⟨rowMap rx p.1,⟨p.1,rfl⟩⟩,⟨rowMap rz p.2,⟨p.2,rfl⟩⟩)
  have surj : Function.Surjective f := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨(x,y),Prod.ext (Subtype.ext hx) (Subtype.ext hy)⟩
  have size := Fintype.card_le_of_surjective f surj
  have two : Fintype.card (ZMod 2)=2 := ZMod.card 2
  have prod : Fintype.card (Bits I × Bits I)=2^M*2^M := by
    rw [Fintype.card_prod]
    change Fintype.card (I → ZMod 2)*Fintype.card (I → ZMod 2)=_
    simp only [Fintype.card_fun,two]
  rw [prod] at size
  refine (show (Fintype.card Syn:ℝ) ≤ ((2:ℝ)^M)*((2:ℝ)^M) by exact_mod_cast size).trans_eq ?_
  rw [show (2*Real.log 2)*(M:ℝ) = (M:ℝ)*Real.log 2+(M:ℝ)*Real.log 2 by ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : 0 < (2:ℝ))]

omit [DecidableEq I] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem energy_nonneg (x : Syn) : 0 ≤ E x := by
  rw [penalty_sum]
  exact sum_nonneg fun c _ => by split_ifs <;> norm_num

omit [DecidableEq I] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem energy_le_checks (x : Syn) : E x ≤ Fintype.card (X ⊕ Z) := by
  rw [penalty_sum]
  calc
    _ ≤ ∑ _c : X ⊕ Z, (1:ℝ) := sum_le_sum fun c _ => by split_ifs <;> norm_num
    _ = _ := by simp

/-- The physical all-axis reference chain gets its uniform energy mean
from the bounded dictionary certificate and the binary check list.
The entropy estimate uses two binary words per syndrome pair. -/
theorem reference_mean_from_dictionary
    {D : Type*} [Fintype D] (shiftD : D → Syn)
    (β t l m b u Jdict Jsite Jprefix Jmax δ h lower upper : ℝ)
    (hb : 0 ≤ β) (ht : 0 ≤ t) (hm : 0 ≤ m) (hbu : b ≤ u) (hJmax : 0 ≤ Jmax)
    (hδ : 0 < δ) (hh : 0 < h) (n B : ℕ) (hn : 0 < n) (hB : 0 < B)
    (checks : (Fintype.card (X ⊕ Z):ℝ) ≤ Jmax*M)
    (maxJump : ∀ d x, E (x+shiftD d)-E x ≤ Jdict)
    (gap : ∀ d x, E x < E (x+shiftD d) → δ ≤ E (x+shiftD d)-E x)
    (many : ∀ x, l*M < E x ∧ E x ≤ u*M →
      lower*M ≤ ((univ.filter fun d => E (x+shiftD d)-E x ≤ -δ).card:ℝ))
    (total : (Fintype.card D:ℝ) ≤ upper*M)
    (word : D → ℕ → Option (I × Axis))
    (endPath : ∀ d x, walk (sites rx rz) (word d) n x=x+shiftD d)
    (congestion : ∀ p, (univ.filter fun dk : D × Fin n => word dk.1 dk.2=some p).card ≤ B)
    (prefixBound : ∀ d (k : Fin n) x, E (walk (sites rx rz) (word d) k x)-E x ≤ Jprefix)
    (site : ∀ p x, E (sites rx rz p x)-E x ≤ Jsite)
    (x : Syn) (hx : E x ≤ b*M) :
    let s := 2*Real.log 2
    let c := (n:ℝ)*(Real.exp (β*Jprefix)*(1+Real.exp (β*Jsite)))*B
    let v := (1-Real.exp (-h*δ))/2*lower-Real.exp (-β*δ)*Real.exp (h*Jdict)*upper
    let γ := v/c
    clock E (sites rx rz) β t E x ≤
      (m+Jmax*(Real.exp (-(β*(m-l)-s)*M) +
        t*3*Real.exp (β*Jsite)*M*Real.exp (-(β*(u-b)-s)*M) +
        Real.exp (-(γ*t-(s+β*Jmax)/2)*M)))*M := by
  dsimp only
  let s := 2*Real.log 2
  let c := (n:ℝ)*(Real.exp (β*Jprefix)*(1+Real.exp (β*Jsite)))*B
  let v := (1-Real.exp (-h*δ))/2*lower-Real.exp (-β*δ)*Real.exp (h*Jdict)*upper
  have moves : (Fintype.card (I × Axis):ℝ) ≤ 3*M := by
    rw [Fintype.card_prod,show Fintype.card Axis=3 by decide,Nat.cast_mul]
    norm_num [mul_comm]
  have lo := fun j => (energy_le_checks rx rz j).trans checks
  exact scaled_endpoint E (sites rx rz) (sites_involutive rx rz) M
    β t l m b u Jsite Jmax s 3 (v/c) hb ht hm hbu hJmax (energy_nonneg rx rz) lo
    (syndrome_entropy rx rz) moves site
    (gap_from_dictionary E (sites rx rz) (fun d x => x+shiftD d) (sites_involutive rx rz)
      (fun d => translate_involutive rx rz (shiftD d)) β δ Jdict Jsite Jprefix h lower upper hb hδ hh
      M n B hn hB (fun x => l*M < E x ∧ E x ≤ u*M) maxJump gap many total word endPath congestion
      prefixBound site) x hx

end
end MemoryProofs.CSSReferenceMean

import MemoryProofs.SyndromeEnergy
import Mathlib.Data.Finset.Card

namespace MemoryProofs.CSSFaceCharacters
open Finset MemoryProofs.Barrier
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- The physical binary checks are the nonzero character masks of the
face stalk, paired with its value by the binary dot product. -/
def checkBit (mask value : Bits F) : ZMod 2 := ∑ i, mask i*value i

omit [DecidableEq F] in
private theorem bit_add (a b x : Bits F) : checkBit (a+b) x=checkBit a x+checkBit b x := by
  simp only [checkBit,Pi.add_apply,add_mul,sum_add_distrib]

/-- Exactly half the character masks evaluate to one on a nonzero
face value. The discarded zero mask always evaluates to zero. -/
theorem half_violations (x : Bits F) (nonzero : x≠0) :
    2*(univ.filter (fun m => checkBit m x=1)).card=2^Fintype.card F := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nonzero
  have xi : x i=1 := by
    generalize x i = a at hi ⊢
    fin_cases a <;> simp_all
  let v : Bits F := Pi.single i 1
  have flip : checkBit v x=1 := by simp [v,checkBit,Pi.single_apply,ite_mul,xi]
  let zero := univ.filter (fun m => checkBit m x=0)
  let one := univ.filter (fun m => checkBit m x=1)
  have toOne : ∀ a ∈ zero, a+v∈one := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,by rw [bit_add,(mem_filter.mp ha).2,flip,zero_add]⟩
  have toZero : ∀ a ∈ one, a+v∈zero := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,by rw [bit_add,(mem_filter.mp ha).2,flip]; decide⟩
  have cov : zero ∪ one=univ := by
    ext a
    simp only [zero,one,mem_union,mem_filter,mem_univ,true_and,iff_true]
    generalize checkBit a x=b
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have dis : Disjoint zero one := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have h : (0:ZMod 2)=1 := ((mem_filter.mp ha).2).symm.trans (mem_filter.mp hb).2
    exact zero_ne_one h
  have inj : Function.Injective (fun a : Bits F => a+v) := fun _ _ h => add_right_cancel h
  have cards : zero.card=one.card := le_antisymm
    (card_le_card_of_injOn _ toOne inj.injOn) (card_le_card_of_injOn _ toZero inj.injOn)
  have sum : zero.card+one.card=2^Fintype.card F := by
    rw [← Finset.card_union_of_disjoint dis,cov,Finset.card_univ,Fintype.card_fun]
    rw [ZMod.card]
  have eo : (univ.filter (fun m => checkBit m x=1)).card=one.card := rfl
  omega

/-- On a certain face the zero mask can be omitted without changing
the violated-check count, even if the physical check list keeps it. -/
theorem count_nonzero_masks (x : Bits F) :
    (univ.filter (fun m => m≠0 ∧ checkBit m x=1)).card =
      (univ.filter (fun m => checkBit m x=1)).card := by
  congr 1
  ext m
  simp only [mem_filter,mem_univ,true_and]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  rintro rfl
  simp [checkBit] at h

/-- Repeating each nonzero character to compensate for stalk widths
gives precisely the block penalty from S13, including zero-valued faces. -/
theorem compensated_face_energy (x : Bits F) (bmax : ℕ) (size : Fintype.card F≤bmax) :
    2*(2^(bmax-Fintype.card F))*(univ.filter (fun m => m≠0 ∧ checkBit m x=1)).card =
      if x=0 then 0 else 2^bmax := by
  rw [count_nonzero_masks]
  by_cases h : x=0
  · subst x
    simp [checkBit]
  · rw [if_neg h,show (2:ℕ)*2^(bmax-Fintype.card F)*
        (univ.filter (fun m => checkBit m x=1)).card=
      2^(bmax-Fintype.card F)*(2*(univ.filter (fun m => checkBit m x=1)).card) by ring,
      half_violations x h,← pow_add,Nat.sub_add_cancel size]

section WholeFace
variable {C : Type*} [Fintype C] [DecidableEq C]
variable (Idx : C → Type*) [∀ c, Fintype (Idx c)] [∀ c, DecidableEq (Idx c)]

/-- Sum the actual repeated binary-character counts over all tagged
faces, including faces of different stalk dimensions. -/
def characterEnergy (bmax : ℕ) (value : ∀ c, Bits (Idx c)) : ℕ :=
  ∑ c, 2*(2^(bmax-Fintype.card (Idx c)))*
    (univ.filter (fun m => m≠0 ∧ checkBit m (value c)=1)).card

omit [DecidableEq C] in
theorem energy_eq_faces (bmax : ℕ) (size : ∀ c, Fintype.card (Idx c)≤bmax)
    (value : ∀ c, Bits (Idx c)) :
    characterEnergy Idx bmax value=2^bmax*(univ.filter (fun c => value c≠0)).card := by
  unfold characterEnergy
  have one (c : C) : (if value c=0 then 0 else (2:ℕ)^bmax) =
      if value c≠0 then 2^bmax else 0 := by by_cases h : value c=0 <;> simp [h]
  calc
    _ = ∑ c, if value c≠0 then (2:ℕ)^bmax else 0 := by
      apply sum_congr rfl
      intro c _
      exact (compensated_face_energy (value c) bmax (size c)).trans (one c)
    _ = _ := by rw [← sum_filter]; simp [mul_comm]

/-- Clearing one occupied measured residual face while preserving the
other measured faces lowers the exact physical energy by one block. -/
theorem clearing_face (bmax : ℕ) (size : ∀ c, Fintype.card (Idx c)≤bmax)
    (value next : ∀ c, Bits (Idx c)) (a : C) (was : value a≠0)
    (clear : next a=0) (rest : ∀ c, c≠a → next c=value c) :
    characterEnergy Idx bmax value=characterEnergy Idx bmax next+2^bmax := by
  have eq : univ.filter (fun c => value c≠0) = insert a (univ.filter (fun c => next c≠0)) := by
    ext c
    by_cases h : c=a
    · subst c
      simp [was]
    · simp [h,rest c h]
  have absent : a ∉ univ.filter (fun c => next c≠0) := by simp [clear]
  rw [energy_eq_faces Idx bmax size,energy_eq_faces Idx bmax size,eq,card_insert_of_not_mem absent,mul_add,mul_one]
end WholeFace
end
end MemoryProofs.CSSFaceCharacters

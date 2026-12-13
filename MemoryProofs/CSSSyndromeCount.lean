import MemoryProofs.CSSConePauli
import MemoryProofs.CSSReferenceMean

namespace MemoryProofs.CSSSyndromeCount
open Matrix Finset MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSDecodedPauli MemoryProofs.CSSSyndromeBasis
open MemoryProofs.CSSConePauli
open MemoryProofs.LogisticSemigroup (clock)
open MemoryProofs.LogisticPaths (walk)
open MemoryProofs.PacketReferenceSlack
open MemoryProofs.CSSReferenceMean (sites sites_involutive translate_involutive energy_le_checks energy_nonneg)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
local notation "Syn" => syndromeType rx rz
local notation "Chip" => (I → Bool)
local notation "M" => Fintype.card I
local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)

private theorem one_site_reaches (C : LabeledBasis rx rz) (p : I × Axis) (x : Chip) :
    ∃ y, C.label y=C.label x+shift rx rz p := by
  let F := decoded C.U p
  have unit : Fᴴ*F=1 := decoded_unitary C.U C.iso C.onto p
  have support : ∃ y, F y x≠0 := by
    by_contra! all
    have eq := congrFun (congrFun unit x) x
    simp only [Matrix.mul_apply,all,mul_zero,Finset.sum_const_zero,Matrix.one_apply_eq] at eq
    exact zero_ne_one eq
  obtain ⟨y,hy⟩ := support
  exact ⟨y,decoded_shift rx rz C.U C.label C.checkAction p y x hy⟩

theorem word_reaches (C : LabeledBasis rx rz) (w : Word I) (x : Chip) :
    ∃ y, C.label y=C.label x+wordShift rx rz w := by
  induction w generalizing x with
  | nil => exact ⟨x,by simp [wordShift]⟩
  | cons p w ih =>
    obtain ⟨z,hz⟩ := ih x
    obtain ⟨y,hy⟩ := one_site_reaches rx rz C p z
    refine ⟨y,?_⟩
    rw [hy,hz]
    simp only [wordShift,List.map_cons,List.sum_cons]
    abel

omit [Fintype X] [Fintype Z] in
private theorem span_axis (f : Bits I →+ Syn) (axis : Axis)
    (on : ∀ i, shift rx rz (i,axis)=f (Pi.single i 1)) (u : Bits I) :
    ∃ w : Word I, wordShift rx rz w=f u := by
  let z (i : I) : Word I := if u i=0 then [] else [(i,axis)]
  have body (xs : List I) :
      wordShift rx rz (xs.flatMap z)=f ((xs.map fun i => Pi.single i (u i)).sum) := by
    induction xs with
    | nil => simp [wordShift]
    | cons i xs ih =>
      by_cases zero : u i=0
      · simpa [z,zero,wordShift] using ih
      · have one : u i=1 := by
          generalize h : u i=k at zero ⊢
          fin_cases k <;> simp_all
        simp only [List.flatMap_cons,z,if_neg zero,if_neg (show (1:ZMod 2)≠0 by decide),
          List.cons_append,List.nil_append,wordShift,
          List.map_cons,List.sum_cons,one,on,map_add] at *
        exact congrArg (f (Pi.single i 1) + ·) ih
  have sum_list (xs : List I) (nd : xs.Nodup) :
      ((xs.map fun i => Pi.single i (u i)).sum : Bits I)=
        ∑ i ∈ xs.toFinset, Pi.single i (u i) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using fresh),ih tail]
  have sum : ((univ : Finset I).toList.map (fun i => Pi.single i (u i))).sum=u := by
    rw [sum_list _ (univ : Finset I).nodup_toList,Finset.toList_toFinset]
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  exact ⟨(univ : Finset I).toList.flatMap z,by rw [body,sum]⟩

omit [Fintype X] [Fintype Z] in
private theorem span_left (u : Bits I) :
    ∃ w : Word I, wordShift rx rz w=(⟨rowMap rx u,⟨u,rfl⟩⟩,0) := by
  let f : Bits I →+ Syn :=
    { toFun := fun u => (⟨rowMap rx u,⟨u,rfl⟩⟩,0)
      map_zero' := by apply Prod.ext <;> apply Subtype.ext <;> simp
      map_add' := by intros; apply Prod.ext <;> apply Subtype.ext <;> simp [map_add] }
  exact span_axis rx rz f .Z (fun i => by
    apply Prod.ext <;> apply Subtype.ext <;> simp [f,shift,zbit,xbit]) u

omit [Fintype X] [Fintype Z] in
private theorem span_right (v : Bits I) :
    ∃ w : Word I, wordShift rx rz w=(0,⟨rowMap rz v,⟨v,rfl⟩⟩) := by
  let f : Bits I →+ Syn :=
    { toFun := fun v => (0,⟨rowMap rz v,⟨v,rfl⟩⟩)
      map_zero' := by apply Prod.ext <;> apply Subtype.ext <;> simp
      map_add' := by intros; apply Prod.ext <;> apply Subtype.ext <;> simp [map_add] }
  exact span_axis rx rz f .X (fun i => by
    apply Prod.ext <;> apply Subtype.ext <;> simp [f,shift,zbit,xbit]) v

/-- Every formal syndrome is represented by the actual check basis.
Independent one-site X and Z words realize the two image labels. -/
theorem label_onto (C : LabeledBasis rx rz) : Function.Surjective C.label := by
  intro a
  let x : Chip := fun _ => false
  let d := a-C.label x
  obtain ⟨u,hu⟩ := d.1.property
  obtain ⟨v,hv⟩ := d.2.property
  obtain ⟨w,hw⟩ := span_left rx rz u
  obtain ⟨z,hz⟩ := span_right rx rz v
  obtain ⟨y,hy⟩ := word_reaches rx rz C (w++z) x
  refine ⟨y,?_⟩
  rw [hy,show wordShift rx rz (w++z)=wordShift rx rz w+wordShift rx rz z by
    simp only [wordShift,List.map_append,List.sum_append],hw,hz]
  have he : (⟨rowMap rx u,⟨u,rfl⟩⟩,0)+(0,⟨rowMap rz v,⟨v,rfl⟩⟩) = d := by
    apply Prod.ext
    · exact (add_zero _).trans (Subtype.ext hu)
    · exact (zero_add _).trans (Subtype.ext hv)
  rw [he]
  simp [d,add_comm]

variable [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]

/-- The physical register has at least as many columns as syndromes.
This gives the one-bit entropy cost used by the reference collar. -/
theorem syndrome_entropy (C : LabeledBasis rx rz) :
    (Fintype.card Syn:ℝ) ≤ Real.exp ((Fintype.card I:ℝ)*Real.log 2) := by
  have card := Fintype.card_le_of_surjective C.label (label_onto rx rz C)
  rw [Fintype.card_fun,Fintype.card_bool] at card
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : 0 < (2:ℝ))]
  exact_mod_cast card

/-- The actual CSS check basis reduces the reference endpoint entropy
cost to one binary word. -/
theorem reference_mean_from_dictionary
    (C : LabeledBasis rx rz)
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
    let s := Real.log 2
    let c := (n:ℝ)*(Real.exp (β*Jprefix)*(1+Real.exp (β*Jsite)))*B
    let v := (1-Real.exp (-h*δ))/2*lower-Real.exp (-β*δ)*Real.exp (h*Jdict)*upper
    let γ := v/c
    clock E (sites rx rz) β t E x ≤
      (m+Jmax*(Real.exp (-(β*(m-l)-s)*M) +
        t*3*Real.exp (β*Jsite)*M*Real.exp (-(β*(u-b)-s)*M) +
        Real.exp (-(γ*t-(s+β*Jmax)/2)*M)))*M := by
  dsimp only
  let s := Real.log 2
  let c := (n:ℝ)*(Real.exp (β*Jprefix)*(1+Real.exp (β*Jsite)))*B
  let v := (1-Real.exp (-h*δ))/2*lower-Real.exp (-β*δ)*Real.exp (h*Jdict)*upper
  have moves : (Fintype.card (I × Axis):ℝ) ≤ 3*M := by
    rw [Fintype.card_prod,show Fintype.card Axis=3 by decide,Nat.cast_mul]
    norm_num [mul_comm]
  have lo := fun j => (energy_le_checks rx rz j).trans checks
  exact scaled_endpoint E (sites rx rz) (sites_involutive rx rz) M
    β t l m b u Jsite Jmax s 3 (v/c) hb ht hm hbu hJmax (energy_nonneg rx rz) lo
    (by simpa only [s,mul_comm] using syndrome_entropy rx rz C) moves site
    (gap_from_dictionary E (sites rx rz) (fun d x => x+shiftD d) (sites_involutive rx rz)
      (fun d => translate_involutive rx rz (shiftD d)) β δ Jdict Jsite Jprefix h lower upper hb hδ hh
      M n B hn hB (fun x => l*M < E x ∧ E x ≤ u*M) maxJump gap many total word endPath congestion
      prefixBound site) x hx

end
end MemoryProofs.CSSSyndromeCount

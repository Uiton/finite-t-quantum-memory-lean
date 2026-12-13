import MemoryProofs.LogisticSemigroup
import MemoryProofs.SyndromeEnergy

namespace MemoryProofs.LogisticLocal
open Finset MemoryProofs.LogisticSemigroup MemoryProofs.PacketIncidence
open scoped BigOperators
noncomputable section

variable {X S P V : Type*} [DecidableEq X] [Fintype S] [Fintype P] [DecidableEq P]

def Agrees (coord : S → X → V) (s : Finset X) (a b : S) : Prop :=
  ∀ x ∈ s, coord a x=coord b x

def Supported (coord : S → X → V) (s : Finset X) (f : S → ℝ) : Prop :=
  ∀ a b, Agrees coord s a b → f a=f b

/-- The support contains the coordinates read and changed by a proposal.
The energy increment only needs to agree within that support. -/
structure LocalMoves (coord : S → X → V) (e : S → ℝ)
    (dest : P → S → S) (patch : P → Finset X) : Prop where
  outside : ∀ p a, ∀ x ∉ patch p, coord (dest p a) x=coord a x
  inside : ∀ p a b, Agrees coord (patch p) a b →
    Agrees coord (patch p) (dest p a) (dest p b)
  increment : ∀ p a b, Agrees coord (patch p) a b →
    e (dest p a)-e a=e (dest p b)-e b

theorem generator_local (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (moves : LocalMoves coord e dest patch)
    (s : Finset X) (f : S → ℝ) (support : Supported coord s f)
    (β : ℝ) (d q : ℕ) (degree : ∀ x, (univ.filter fun p => x∈patch p).card ≤ d)
    (size : ∀ p, (patch p).card ≤ q) :
    ∃ t : Finset X, t.card ≤ s.card*(1+d*q) ∧ Supported coord t (generator e dest β f) ∧
      ‖generator e dest β f‖ ≤ 2*d*s.card*‖f‖ := by
  let near := touching s patch
  let t := s ∪ near.biUnion patch
  have count : near.card ≤ s.card*d := cardinal s patch d (fun x _ => degree x)
  have row (a : S) : generator e dest β f a =
      ∑ p ∈ near, rate e dest β p a*(f (dest p a)-f a) := by
    rw [generator_apply]
    symm
    apply sum_subset (subset_univ near)
    intro p _ far
    have eq := support (dest p a) a (fun x hx =>
      moves.outside p a x (fun hp => far (mem_touching.mpr ⟨x,hx,hp⟩)))
    simp [eq]
  refine ⟨t,?_,?_,?_⟩
  · have many : (near.biUnion patch).card ≤ near.card*q := by
      refine card_biUnion_le.trans ?_
      simpa using (sum_le_sum (fun p _ => size p) :
        (∑ p ∈ near, (patch p).card) ≤ ∑ _p ∈ near, q)
    calc
      t.card ≤ s.card+(near.biUnion patch).card := card_union_le _ _
      _ ≤ s.card+(s.card*d)*q := Nat.add_le_add_left (many.trans (Nat.mul_le_mul_right _ count)) _
      _ = _ := by ring
  · intro a b h
    rw [row,row]
    apply sum_congr rfl
    intro p hp
    have orig : Agrees coord s a b := fun x hx => h x (mem_union_left _ hx)
    have read : Agrees coord (patch p) a b :=
      fun x hx => h x (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,hx⟩))
    have moved : Agrees coord s (dest p a) (dest p b) := by
      intro x hx
      by_cases inPatch : x ∈ patch p
      · exact moves.inside p a b read x inPatch
      · rw [moves.outside p a x inPatch,moves.outside p b x inPatch]
        exact orig x hx
    have rates : rate e dest β p a=rate e dest β p b := by
      unfold rate
      rw [moves.increment p a b read]
    rw [rates,support _ _ orig,support _ _ moved]
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    rw [row]
    refine (norm_sum_le _ _).trans ?_
    have term (p : P) : ‖rate e dest β p a*(f (dest p a)-f a)‖ ≤ 2*‖f‖ := by
      rw [norm_mul,Real.norm_of_nonneg (rate_nonneg e dest β p a)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (rate_le_one e dest β p a)).trans ?_
      exact (norm_sub_le _ _).trans ((add_le_add (norm_le_pi_norm f _) (norm_le_pi_norm f _)).trans_eq (by ring))
    refine (sum_le_sum (fun p _ => term p)).trans ?_
    simp only [sum_const,nsmul_eq_mul]
    have countR : (near.card:ℝ) ≤ s.card*d := by exact_mod_cast count
    exact (mul_le_mul_of_nonneg_right countR (by positivity)).trans_eq (by ring)

/-- The square of the explicit logistic generator costs only two rounds
of local support growth. The coefficient is uniform in the chip size. -/
theorem generator_square_local (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (moves : LocalMoves coord e dest patch)
    (s : Finset X) (f : S → ℝ) (support : Supported coord s f)
    (β : ℝ) (d q : ℕ) (degree : ∀ x, (univ.filter fun p => x∈patch p).card ≤ d)
    (size : ∀ p, (patch p).card ≤ q) :
    ‖generator e dest β (generator e dest β f)‖ ≤
      (2*(d:ℝ)*s.card)^2*(1+(d:ℝ)*q)*‖f‖ := by
  obtain ⟨t,n,h,b⟩ := generator_local coord e dest patch moves s f support β d q degree size
  obtain ⟨_,_,_,b₂⟩ := generator_local coord e dest patch moves t (generator e dest β f) h β d q degree size
  have nR : (t.card:ℝ) ≤ s.card*(1+(d:ℝ)*q) := by exact_mod_cast n
  refine b₂.trans ?_
  calc
    _ ≤ 2*(d:ℝ)*(s.card*(1+(d:ℝ)*q))*(2*(d:ℝ)*s.card*‖f‖) := by gcongr
    _ = _ := by ring

/-- The exact reference clock has a quadratic local Euler error at all
nonnegative times, with no factor counting proposals outside the support. -/
theorem reference_local_euler (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (moves : LocalMoves coord e dest patch)
    (s : Finset X) (f : S → ℝ) (support : Supported coord s f)
    (β : ℝ) (d q : ℕ) (degree : ∀ x, (univ.filter fun p => x∈patch p).card ≤ d)
    (size : ∀ p, (patch p).card ≤ q) {z : ℝ} (hz : 0 ≤ z) :
    ‖clock e dest β z f-(f+z • generator e dest β f)‖ ≤
      ((2*(d:ℝ)*s.card)^2*(1+(d:ℝ)*q)*‖f‖)*z^2 :=
  (PacketClockBridge.reference_euler (clock e dest β) (generator e dest β)
    (clock_zero e dest β) (clock_contract e dest β) (clock_derivative e dest β) f hz).trans
    (mul_le_mul_of_nonneg_right (generator_square_local coord e dest patch moves
      s f support β d q degree size) (sq_nonneg z))

section CSS
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy
variable {I J K : Type*} [Fintype J] [Fintype K]
variable (H : Bits I →+ Bits J) (Kz : Bits I →+ Bits K)

def checkBit (a : H.range × Kz.range) : J ⊕ K → ZMod 2 :=
  Sum.elim a.1.val a.2.val

def changedChecks (flip : H.range × Kz.range) : Finset (J ⊕ K) :=
  univ.filter fun x => checkBit H Kz flip x ≠ 0

omit [Fintype J] [Fintype K] in
theorem checkBit_add (a b : H.range × Kz.range) (x : J ⊕ K) :
    checkBit H Kz (a+b) x=checkBit H Kz a x+checkBit H Kz b x := by
  cases x <;> rfl

theorem penalty_sum (a : H.range × Kz.range) :
    penaltyEnergy H Kz a = ∑ x : J ⊕ K, if checkBit H Kz a x ≠ 0 then (1:ℝ) else 0 := by
  rw [Fintype.sum_sum_type]
  simp only [penaltyEnergy, weight, checkBit, Sum.elim_inl, Sum.elim_inr,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

omit [Fintype P] [DecidableEq P] in
/-- Translation by the syndrome of a Pauli proposal acts on exactly its
changed checks. Its half-penalty energy increment reads only those checks,
also when the realizable check coordinates are constrained. -/
theorem css_local_moves (flip : P → H.range × Kz.range) :
    LocalMoves (checkBit H Kz) (penaltyEnergy H Kz) (fun p a => a+flip p)
      (fun p => changedChecks H Kz (flip p)) := by
  have outside (p : P) (a : H.range × Kz.range) (x : J ⊕ K)
      (h : x ∉ changedChecks H Kz (flip p)) :
      checkBit H Kz (a+flip p) x=checkBit H Kz a x := by
    have zero : checkBit H Kz (flip p) x=0 := by simpa [changedChecks] using h
    rw [checkBit_add, zero, add_zero]
  refine ⟨outside, ?_, ?_⟩
  · intro p a b agrees x hx
    rw [checkBit_add, checkBit_add, agrees x hx]
  · intro p a b agrees
    let term (a : H.range × Kz.range) (x : J ⊕ K) : ℝ :=
      (if checkBit H Kz (a+flip p) x ≠ 0 then 1 else 0) -
      (if checkBit H Kz a x ≠ 0 then 1 else 0)
    have increment (a : H.range × Kz.range) :
        penaltyEnergy H Kz (a+flip p)-penaltyEnergy H Kz a =
          ∑ x ∈ changedChecks H Kz (flip p), term a x := by
      simp only [penalty_sum, ← sum_sub_distrib]
      symm
      apply sum_subset (subset_univ _)
      intro x _ off
      simp [term, outside p a x off]
    rw [increment, increment]
    apply sum_congr rfl
    intro x hx
    simp only [term, checkBit_add, agrees x hx]

private theorem changedChecks_def (a : H.range × Kz.range) (x : J ⊕ K) :
    x ∈ changedChecks H Kz a ↔ checkBit H Kz a x ≠ 0 := by
  simp [changedChecks]

/-- The local Euler estimate for the clean CSS check-penalty clock.
The degree and patch size refer to the incidence of Pauli proposals on
changed checks, with no dependence on the number of realizable syndromes. -/
theorem css_reference_local_euler [Fintype H.range] [Fintype Kz.range]
    [DecidableEq J] [DecidableEq K]
    (flip : P → H.range × Kz.range)
    (s : Finset (J ⊕ K)) (f : H.range × Kz.range → ℝ) (support : Supported (checkBit H Kz) s f)
    (β : ℝ) (d q : ℕ) (degree : ∀ x, (univ.filter fun p => checkBit H Kz (flip p) x ≠ 0).card ≤ d)
    (size : ∀ p, (changedChecks H Kz (flip p)).card ≤ q) {z : ℝ} (hz : 0 ≤ z) :
    let e := penaltyEnergy H Kz
    let dest := fun p a => a+flip p
    ‖clock e dest β z f-(f+z • generator e dest β f)‖ ≤
      ((2*(d:ℝ)*s.card)^2*(1+(d:ℝ)*q)*‖f‖)*z^2 :=
  reference_local_euler (checkBit H Kz) (penaltyEnergy H Kz) (fun p a => a+flip p)
    (fun p => changedChecks H Kz (flip p)) (css_local_moves H Kz flip) s f support β d q
    (fun x => by simpa only [changedChecks_def] using degree x) size hz

/-- A supported reference shell with a patch budget B ≥ 1 satisfies the
cubic envelope used by the physical repeated-packet comparison. -/
theorem css_shell_generator_budget [Fintype H.range] [Fintype Kz.range]
    [DecidableEq J] [DecidableEq K]
    (flip : P → H.range × Kz.range)
    (s : Finset (J ⊕ K)) (f : H.range × Kz.range → ℝ) (support : Supported (checkBit H Kz) s f)
    (β : ℝ) (d q : ℕ) (degree : ∀ x, (univ.filter fun p => checkBit H Kz (flip p) x ≠ 0).card ≤ d)
    (size : ∀ p, (changedChecks H Kz (flip p)).card ≤ q)
    {B : ℝ} (base : 1 ≤ B) (budget : (s.card:ℝ) ≤ B) :
    let K := generator (penaltyEnergy H Kz) (fun p a => a+flip p) β
    ‖K (K f)‖ ≤ ((2*(d:ℝ))^2*(1+(d:ℝ)*q))*B^3*‖f‖ := by
  dsimp only
  refine (generator_square_local (checkBit H Kz) (penaltyEnergy H Kz) (fun p a => a+flip p)
    (fun p => changedChecks H Kz (flip p)) (css_local_moves H Kz flip) s f support β d q
      (fun x => by simpa only [changedChecks_def] using degree x) size).trans ?_
  have sq_le_cube : (s.card:ℝ)^2 ≤ B^3 := calc
    _ ≤ B^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) budget 2
    _ = B^2*1 := (mul_one _).symm
    _ ≤ B^2*B := mul_le_mul_of_nonneg_left base (sq_nonneg _)
    _ = _ := by ring
  rw [mul_pow, mul_right_comm ((2*(d:ℝ))^2) _ (1+(d:ℝ)*q)]
  gcongr

end CSS

end
end MemoryProofs.LogisticLocal

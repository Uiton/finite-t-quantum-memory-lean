import MemoryProofs.LogisticLocal

namespace MemoryProofs.LogisticShells
open Finset MemoryProofs.LogisticSemigroup MemoryProofs.LogisticLocal MemoryProofs.PacketIncidence
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {X S P V : Type*} [DecidableEq X] [Fintype S] [Fintype P] [DecidableEq P]

/-- Keep exactly the proposals whose whole read/change patch lies in the cut. -/
def active (patch : P → Finset X) (s : Finset X) : Finset P :=
  univ.filter fun p => patch p ⊆ s

def cutGenerator (e : S → ℝ) (dest : P → S → S) (β : ℝ) (allowed : Finset P) :
    Obs S →L[ℝ] Obs S :=
  generator e (fun p : allowed => dest p) β

def cutClock (e : S → ℝ) (dest : P → S → S) (β : ℝ) (allowed : Finset P) (t : ℝ) :
    Obs S →L[ℝ] Obs S :=
  clock e (fun p : allowed => dest p) β t

omit [Fintype P] [DecidableEq P] in
theorem cutGenerator_apply (e : S → ℝ) (dest : P → S → S) (β : ℝ) (allowed : Finset P)
    (f : Obs S) (a : S) :
    cutGenerator e dest β allowed f a =
      ∑ p ∈ allowed, rate e dest β p a*(f (dest p a)-f a) := by
  rw [cutGenerator,generator_apply]
  change (∑ p : allowed, rate e dest β p a*(f (dest p a)-f a)) = _
  exact Finset.sum_coe_sort allowed (fun p => rate e dest β p a*(f (dest p a)-f a))

omit [Fintype P] [DecidableEq P] in
theorem cutClock_contract (e : S → ℝ) (dest : P → S → S) (β : ℝ) (allowed : Finset P)
    (t : ℝ) (ht : 0 ≤ t) (f : Obs S) : ‖cutClock e dest β allowed t f‖ ≤ ‖f‖ :=
  clock_contract e (fun p : allowed => dest p) β t ht f

omit [Fintype P] [DecidableEq P] in
private theorem cutGenerator_supported (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (moves : LocalMoves coord e dest patch) (s : Finset X) (allowed : Finset P)
    (inside : ∀ p ∈ allowed, patch p ⊆ s) (β : ℝ) (f : Obs S) (support : Supported coord s f) :
    Supported coord s (cutGenerator e dest β allowed f) := by
  intro a b eq
  rw [cutGenerator_apply,cutGenerator_apply]
  apply sum_congr rfl
  intro p hp
  have read : Agrees coord (patch p) a b := fun x hx => eq x (inside p hp hx)
  have moved : Agrees coord s (dest p a) (dest p b) := by
    intro x hx
    by_cases crosses : x ∈ patch p
    · exact moves.inside p a b read x crosses
    · rw [moves.outside p a x crosses,moves.outside p b x crosses]
      exact eq x hx
  have rates : rate e dest β p a=rate e dest β p b := by
    unfold rate
    rw [moves.increment p a b read]
  rw [rates,support _ _ eq,support _ _ moved]

private theorem exp_apply_hasSum (K : Obs S →L[ℝ] Obs S) (f : Obs S) :
    HasSum (fun n : ℕ => ((n.factorial:ℝ)⁻¹) • (K^n) f) (NormedSpace.exp ℝ K f) := by
  have h := (NormedSpace.expSeries_summable' (𝕂 := ℝ) K).hasSum
  rw [← congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Obs S →L[ℝ] Obs S)) K] at h
  exact h.mapL (ContinuousLinearMap.apply ℝ (Obs S) f)

omit [DecidableEq X] [Fintype S] in
private theorem supported_tsum (coord : S → X → V) (s : Finset X)
    {g : ℕ → Obs S} {f : Obs S} (hs : HasSum g f) (supp : ∀ i, Supported coord s (g i)) :
    Supported coord s f := by
  intro a b eq
  apply (isClosed_eq ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) a).continuous)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) b).continuous)).mem_of_tendsto hs
  exact Filter.Eventually.of_forall (fun v => by simpa [Finset.sum_apply] using
    (sum_congr rfl fun i (_ : i∈v) => supp i a b eq))

omit [DecidableEq P] in
/-- Exponentiating a cut generator preserves the initial observable's
support inside the cut, even on a constrained configuration space. -/
theorem cutClock_supported (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (moves : LocalMoves coord e dest patch) (s : Finset X)
    (β t : ℝ) (f : Obs S) (support : Supported coord s f) :
    Supported coord s (cutClock e dest β (active patch s) t f) := by
  let K := cutGenerator e dest β (active patch s)
  have step (y : Obs S) (localY : Supported coord s y) : Supported coord s (K y) :=
    cutGenerator_supported coord e dest patch moves s _
      (fun p hp => (mem_filter.mp hp).2) β y localY
  have powers (n : ℕ) : Supported coord s (((t • K)^n) f) := by
    induction n with
    | zero => simpa only [pow_zero,ContinuousLinearMap.one_apply] using support
    | succ k ih =>
      rw [pow_succ']
      have h := step _ ih
      exact fun a b eq => congrArg (fun x : ℝ => t*x) (h a b eq)
  apply supported_tsum coord s (exp_apply_hasSum (t • K) f)
  intro n a b eq
  exact congrArg (fun x : ℝ => ((n.factorial:ℝ)⁻¹)*x) (powers n a b eq)

omit [DecidableEq P] in
private theorem cut_generator_exact (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (moves : LocalMoves coord e dest patch) (s : Finset X)
    (closed : ∀ p, (∃ x ∈ s, x∈patch p) → patch p ⊆ s)
    (β : ℝ) (f : Obs S) (support : Supported coord s f) :
    cutGenerator e dest β (active patch s) f = generator e dest β f := by
  ext a
  rw [cutGenerator_apply,generator_apply]
  apply sum_subset (subset_univ _)
  intro p _ omitP
  have unchanged : Agrees coord s (dest p a) a := by
    intro x hx
    apply moves.outside p a x
    intro hp
    exact omitP (mem_filter.mpr ⟨mem_univ _,closed p ⟨x,hx,hp⟩⟩)
  rw [support _ _ unchanged,sub_self,mul_zero]

omit [DecidableEq P] in
/-- A stabilized cut contains every proposal touching its support.
There the restricted clock agrees exactly with the full clock. -/
theorem cutClock_exact (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (moves : LocalMoves coord e dest patch) (s : Finset X)
    (closed : ∀ p, (∃ x ∈ s, x∈patch p) → patch p ⊆ s)
    (β t : ℝ) (f : Obs S) (support : Supported coord s f) :
    cutClock e dest β (active patch s) t f=clock e dest β t f := by
  let K := cutGenerator e dest β (active patch s)
  let A := generator e dest β
  have powers (n : ℕ) : ((t • K)^n) f=((t • A)^n) f ∧ Supported coord s (((t • K)^n) f) := by
    induction n with
    | zero => simpa only [pow_zero,ContinuousLinearMap.one_apply,true_and] using support
    | succ n ih =>
      rw [pow_succ',pow_succ']
      refine ⟨?_,?_⟩
      · have eq := cut_generator_exact coord e dest patch moves s closed β _ ih.2
        change t • K (((t • K)^n) f)=t • A (((t • A)^n) f)
        rw [show K (((t • K)^n) f)=A (((t • K)^n) f) from eq,ih.1]
      · have localK : Supported coord s (K (((t • K)^n) f)) :=
          cutGenerator_supported coord e dest patch moves s _
            (fun p hp => (mem_filter.mp hp).2) β _ ih.2
        exact fun a b eq => congrArg (fun x : ℝ => t*x) (localK a b eq)
  have sums := exp_apply_hasSum (t • K) f
  have same : (fun n : ℕ => ((n.factorial:ℝ)⁻¹) • ((t • K)^n) f) =
      fun n : ℕ => ((n.factorial:ℝ)⁻¹) • ((t • A)^n) f :=
    funext (fun n => congrArg (fun v : Obs S => ((n.factorial:ℝ)⁻¹) • v) (powers n).1)
  rw [same] at sums
  exact sums.unique (exp_apply_hasSum (t • A) f)

def omittedBudget (dest : P → S → S) (allowed : Finset P) (f : Obs S) : ℝ :=
  ∑ p ∈ univ \ allowed, ‖(fun x => f (dest p x))-f‖

private theorem omitted_generator_le (e : S → ℝ) (dest : P → S → S) (β : ℝ)
    (allowed : Finset P) (f : Obs S) :
    ‖(generator e dest β-cutGenerator e dest β allowed) f‖ ≤ omittedBudget dest allowed f := by
  apply (pi_norm_le_iff_of_nonneg (by unfold omittedBudget; positivity)).mpr
  intro x
  simp only [ContinuousLinearMap.sub_apply, Pi.sub_apply,generator_apply,cutGenerator_apply]
  let w := fun p => rate e dest β p x*(f (dest p x)-f x)
  have difference : (∑ p, w p) - ∑ p ∈ allowed, w p = ∑ p ∈ univ \ allowed, w p :=
    sub_eq_of_eq_add (sum_sdiff (subset_univ allowed)).symm
  change ‖(∑ p,w p)-∑ p ∈ allowed, w p‖ ≤ _
  rw [difference]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  change ‖rate e dest β p x*(f (dest p x)-f x)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (rate_nonneg e dest β p x)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rate_le_one e dest β p x)).trans
    (norm_le_pi_norm ((fun a => f (dest p a))-f) x)

/-- Interpolate between the full and cut clocks. Only omitted proposals
acting on the evolving cut observable enter the comparison. -/
theorem cutClock_defect (e : S → ℝ) (dest : P → S → S) (β : ℝ)
    (allowed : Finset P) (f : Obs S) {t B : ℝ} (ht : 0 ≤ t)
    (boundary : ∀ s ∈ Set.Ico 0 t, omittedBudget dest allowed (cutClock e dest β allowed s f) ≤ B) :
    ‖cutClock e dest β allowed t f-clock e dest β t f‖ ≤ B*t := by
  let K := generator e dest β
  let Kc := cutGenerator e dest β allowed
  let C := cutClock e dest β allowed
  let R := clock e dest β
  let Z (s : ℝ) := R (t-s) (C s f)
  have diff (s : ℝ) : HasDerivAt Z (R (t-s) ((Kc-K) (C s f))) s := by
    have inner : HasDerivAt (fun u : ℝ => t-u) (0-1) s :=
      (hasDerivAt_const s t).sub (hasDerivAt_id s)
    have r := (hasDerivAt_exp_smul_const K (t-s)).scomp s inner
    have c := clock_derivative e (fun p : allowed => dest p) β f s
    have all := r.clm_apply c
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,Function.comp_apply] at all
    change HasDerivAt Z
      ((0-1) • (R (t-s) (K (C s f)))+R (t-s) (C s (Kc f))) s at all
    have together : C s (Kc f)=Kc (C s f) := by
      have h : Commute Kc (C s) := ((Commute.refl Kc).smul_right s).exp_right ℝ
      exact congrArg (fun B : Obs S →L[ℝ] Obs S => B f) h.eq.symm
    rw [together,sub_eq_add_neg,zero_add,neg_smul,one_smul,add_comm,← sub_eq_add_neg,
      ← map_sub] at all
    exact all
  have major (s : ℝ) (hs : s ∈ Set.Ico 0 t) :
      ‖R (t-s) ((Kc-K) (C s f))‖ ≤ B := by
    refine (clock_contract e dest β _ (sub_nonneg.mpr hs.2.le) _).trans ?_
    rw [← neg_sub,ContinuousLinearMap.neg_apply,norm_neg]
    exact (omitted_generator_le e dest β allowed _).trans (boundary s hs)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (diff s).hasDerivWithinAt) major t
    (show t ∈ Set.Icc (0:ℝ) t from ⟨ht,le_rfl⟩)
  simpa [Z,C,R,cutClock,clock_zero] using h

section Geometry

/-- One step of growing the cut by all incident read/change patches. -/
def grow (patch : P → Finset X) (s : Finset X) : Finset X :=
  s ∪ (touching s patch).biUnion patch

def ball (patch : P → Finset X) (seed : Finset X) : ℕ → Finset X
  | 0 => seed
  | n+1 => grow patch (ball patch seed n)

theorem ball_mono (patch : P → Finset X) (seed : Finset X) : Monotone (ball patch seed) :=
  monotone_nat_of_le_succ (fun _ => subset_union_left)

theorem ball_card (patch : P → Finset X) (seed : Finset X) (d q : ℕ)
    (degree : ∀ x, (univ.filter fun p => x∈patch p).card ≤ d)
    (width : ∀ p, (patch p).card ≤ q) (n : ℕ) :
    (ball patch seed n).card ≤ seed.card*(1+d*q)^n := by
  induction n with
  | zero => simp [ball]
  | succ k ih =>
    let s := ball patch seed k
    let near := touching s patch
    have count : near.card ≤ s.card*d := cardinal s patch d (fun x _ => degree x)
    have many : (near.biUnion patch).card ≤ near.card*q := by
      refine card_biUnion_le.trans ?_
      simpa using (sum_le_sum (fun p _ => width p) :
        (∑ p ∈ near, (patch p).card) ≤ ∑ _p ∈ near, q)
    calc
      (ball patch seed (k+1)).card ≤ s.card+(near.biUnion patch).card := card_union_le _ _
      _ ≤ s.card+(s.card*d)*q := Nat.add_le_add_left (many.trans (Nat.mul_le_mul_right _ count)) _
      _ = s.card*(1+d*q) := by ring
      _ ≤ (seed.card*(1+d*q)^k)*(1+d*q) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,mul_assoc]

theorem ball_stabilizes [Fintype X] (patch : P → Finset X) (seed : Finset X) :
    ∃ R ≤ Fintype.card X, ball patch seed (R+1)=ball patch seed R := by
  by_contra! strict
  have count (n : ℕ) (hn : n ≤ Fintype.card X+1) : n ≤ (ball patch seed n).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have subset := ball_mono patch seed (Nat.le_succ k)
      have p : ball patch seed k ⊂ ball patch seed (k+1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨subset,(strict k (by omega)).symm⟩
      exact (ih (by omega)).trans_lt (card_lt_card p)
  have big := count (Fintype.card X+1) le_rfl
  have bound := card_le_univ (ball patch seed (Fintype.card X+1))
  omega

theorem stable_closed (patch : P → Finset X) (seed : Finset X) (R : ℕ)
    (stop : ball patch seed (R+1)=ball patch seed R) :
    ∀ p, (∃ x ∈ ball patch seed R, x∈patch p) → patch p ⊆ ball patch seed R := by
  intro p hit x hx
  rw [← stop]
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_touching.mpr hit,hx⟩)

end Geometry

omit [DecidableEq X] [Fintype S] in
private theorem enlarge_support (coord : S → X → V) {s t : Finset X} {f : Obs S}
    (sub : s ⊆ t) (supp : Supported coord s f) : Supported coord t f :=
  fun a b same => supp a b (fun x hx => same x (sub hx))

/-- Difference of consecutive nested clock truncations, stopped at the
stabilized radius. The resulting sequence has finite support in the radius. -/
def referenceShell (e : S → ℝ) (dest : P → S → S) (β t : ℝ)
    (patch : P → Finset X) (seed : Finset X) (R : ℕ) (f : Obs S) : ℕ → Obs S :=
  PacketDefect.shell (fun k => cutClock e dest β (active patch (ball patch seed (min k R))) t f)

/-- Build the exact reference shells and their support and decay budgets
from the actual cut clocks. Only the quantitative cutoff error is supplied. -/
theorem reference_shells (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (moves : LocalMoves coord e dest patch) (seed : Finset X)
    (R : ℕ) (stop : ball patch seed (R+1)=ball patch seed R)
    (β t : ℝ) (ht : 0 ≤ t) (f : Obs S) (fLocal : Supported coord seed f)
    (d q : ℕ) (degree : ∀ x, (univ.filter fun p => x∈patch p).card ≤ d)
    (width : ∀ p, (patch p).card ≤ q) {C η : ℝ} (hc : 0 ≤ C) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (cutError : ∀ k ≤ R,
      ‖cutClock e dest β (active patch (ball patch seed k)) t f-clock e dest β t f‖ ≤
        C*η^(k+1)*‖f‖) :
    let shells := referenceShell e dest β t patch seed R f
    HasSum shells (clock e dest β t f) ∧
      (∀ k, ‖shells k‖ ≤ (1+2*C)*‖f‖*η^k) ∧
      (∀ k, ∃ s : Finset X, s.card ≤ seed.card*(1+d*q)^k ∧ Supported coord s (shells k)) := by
  let cut (k : ℕ) := cutClock e dest β (active patch (ball patch seed (min k R))) t f
  let shells := referenceShell e dest β t patch seed R f
  have cutLocal (k : ℕ) : Supported coord (ball patch seed (min k R)) (cut k) :=
    cutClock_supported coord e dest patch moves _ β t f
      (enlarge_support coord (ball_mono patch seed (Nat.zero_le _)) fLocal)
  have exactR : cut R=clock e dest β t f := by
    simpa only [cut,min_self] using cutClock_exact coord e dest patch moves
      (ball patch seed R) (stable_closed patch seed R stop) β t f
      (enlarge_support coord (ball_mono patch seed (Nat.zero_le R)) fLocal)
  have stopShell (k : ℕ) (hk : R<k) : shells k=0 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have h₁ : min (n+1) R=R := min_eq_right (by omega)
    have h₂ : min n R=R := min_eq_right (by omega)
    simp only [shells,referenceShell,PacketDefect.shell,h₁,h₂,sub_self]
  refine ⟨?_,?_,?_⟩
  · have hs : HasSum shells (∑ k ∈ range (R+1), shells k) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => stopShell k (by simpa using hk))
    simpa only [shells,referenceShell,PacketDefect.exact_shells,← show cut R=_
      from exactR] using hs
  · intro k
    by_cases hk : k ≤ R
    · have c : ‖cut R‖ ≤ ‖f‖ := exactR ▸ clock_contract e dest β t ht f
      have ap (n : ℕ) (hn : n ≤ R) : ‖cut n-cut R‖ ≤ C*η^(n+1)*‖f‖ := by
        rw [exactR]
        simpa only [cut,min_eq_left hn] using cutError n hn
      exact (PacketDefect.shell_size cut R (norm_nonneg f) hc hη hη₁ c ap k hk).trans_eq (by ring)
    · change ‖shells k‖ ≤ _
      rw [stopShell k (lt_of_not_ge hk),norm_zero]
      positivity
  · intro k
    use ball patch seed k, ball_card patch seed d q degree width k
    cases k with
    | zero =>
      exact enlarge_support coord (ball_mono patch seed (min_le_left 0 R)) (cutLocal 0)
    | succ k =>
      intro a b eq
      change cut (k+1) a-cut k a=cut (k+1) b-cut k b
      have big := enlarge_support coord (ball_mono patch seed (min_le_left (k+1) R)) (cutLocal (k+1))
      have small := enlarge_support coord
        (ball_mono patch seed ((min_le_left k R).trans (Nat.le_succ k))) (cutLocal k)
      rw [big a b eq,small a b eq]
/-- A cut observable is insensitive to omitted proposals disjoint from
the cut. The interpolation cost only charges the crossing proposals. -/
theorem omittedBudget_boundary (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (moves : LocalMoves coord e dest patch) (s : Finset X)
    (f : Obs S) (localF : Supported coord s f) :
    omittedBudget dest (active patch s) f =
      ∑ p ∈ touching s patch \ active patch s, ‖(fun x => f (dest p x))-f‖ := by
  unfold omittedBudget
  symm
  apply sum_subset
  · intro p hp
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hp).2⟩
  · intro p hp far
    have outside : p ∉ touching s patch := fun hits => far (mem_sdiff.mpr ⟨hits,(mem_sdiff.mp hp).2⟩)
    apply norm_eq_zero.mpr
    apply sub_eq_zero.mpr
    funext x
    exact localF _ _ (fun i hi => moves.outside p x i
      (fun h => outside (mem_touching.mpr ⟨i,hi,h⟩)))

/-- Boundary influence on the cut clock furnishes the error for the
canonical finite shell construction. -/
theorem reference_shells_from_boundary (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (moves : LocalMoves coord e dest patch) (seed : Finset X)
    (R : ℕ) (stop : ball patch seed (R+1)=ball patch seed R)
    (β t : ℝ) (ht : 0 ≤ t) (f : Obs S) (fLocal : Supported coord seed f)
    (d q : ℕ) (degree : ∀ x, (univ.filter fun p => x∈patch p).card ≤ d)
    (width : ∀ p, (patch p).card ≤ q) {C η : ℝ} (hc : 0 ≤ C) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (boundary : ∀ k ≤ R, ∀ s ∈ Set.Ico 0 t,
      let patchK := ball patch seed k
      let fK := cutClock e dest β (active patch patchK) s f
      (∑ p ∈ touching patchK patch \ active patch patchK, ‖(fun x => fK (dest p x))-fK‖) ≤
        C*η^(k+1)*‖f‖) :
    let shells := referenceShell e dest β t patch seed R f
    HasSum shells (clock e dest β t f) ∧
      (∀ k, ‖shells k‖ ≤ (1+2*(C*t))*‖f‖*η^k) ∧
      (∀ k, ∃ s : Finset X, s.card ≤ seed.card*(1+d*q)^k ∧ Supported coord s (shells k)) := by
  apply reference_shells coord e dest patch moves seed R stop β t ht f fLocal d q degree width
    (mul_nonneg hc ht) hη hη₁
  intro k hk
  let s := ball patch seed k
  have fCut : Supported coord s f :=
    enlarge_support coord (ball_mono patch seed (Nat.zero_le k)) fLocal
  have h := cutClock_defect e dest β (active patch s) f ht
    (B := C*η^(k+1)*‖f‖) (fun v hv => by
      rw [omittedBudget_boundary coord e dest patch moves s _
        (cutClock_supported coord e dest patch moves s β v f fCut)]
      exact boundary k hk v hv)
  exact h.trans_eq (by ring)

/-- One radius, chosen from the finite proposal graph, provides exact
shells and the same support and decay budgets throughout a time interval. -/
theorem reference_shells_uniform [Fintype X] (coord : S → X → V) (e : S → ℝ)
    (dest : P → S → S) (patch : P → Finset X) (moves : LocalMoves coord e dest patch)
    (seed : Finset X) (β : ℝ) (f : Obs S) (fLocal : Supported coord seed f)
    (d q : ℕ) (degree : ∀ x, (univ.filter fun p => x∈patch p).card ≤ d)
    (width : ∀ p, (patch p).card ≤ q) {T C η : ℝ}
    (hc : 0 ≤ C) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (boundary : ∀ k : ℕ, ∀ s ∈ Set.Ico 0 T,
      let patchK := ball patch seed k
      let fK := cutClock e dest β (active patch patchK) s f
      (∑ p ∈ touching patchK patch \ active patch patchK, ‖(fun x => fK (dest p x))-fK‖) ≤
        C*η^(k+1)*‖f‖) :
    ∃ R ≤ Fintype.card X, ∀ t ∈ Set.Icc 0 T,
      let sh := referenceShell e dest β t patch seed R f
      HasSum sh (clock e dest β t f) ∧
        (∀ k, ‖sh k‖ ≤ (1+2*(C*T))*‖f‖*η^k) ∧
        (∀ k, ∃ s : Finset X, s.card ≤ seed.card*(1+d*q)^k ∧ Supported coord s (sh k)) := by
  obtain ⟨R,hR,stop⟩ := ball_stabilizes patch seed
  refine ⟨R,hR,?_⟩
  intro t htime
  have h := reference_shells_from_boundary coord e dest patch moves seed R stop β t htime.1
    f fLocal d q degree width hc hη hη₁ (fun k _ s hs => boundary k s ⟨hs.1,hs.2.trans_le htime.2⟩)
  refine ⟨h.1,?_,h.2.2⟩
  intro k
  refine (h.2.1 k).trans ?_
  gcongr
  exact htime.2

section CSS
open MemoryProofs.Barrier
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
variable {I J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
variable (H : Bits I →+ Bits J) (Kz : Bits I →+ Bits K)
  [Fintype H.range] [Fintype Kz.range]

/-- At the collision clock's sample times, construct the three classical
shell inputs directly from the CSS shifts and a boundary-influence bound. -/
theorem css_shells_at_samples (flip : P → H.range × Kz.range)
    (seed : Finset (J ⊕ K)) (β : ℝ) (f : Obs (H.range × Kz.range))
    (fLocal : Supported (checkBit H Kz) seed f)
    (d q : ℕ) (degree : ∀ x, (univ.filter fun p => checkBit H Kz (flip p) x ≠ 0).card ≤ d)
    (width : ∀ p, (changedChecks H Kz (flip p)).card ≤ q)
    {t C η α : ℝ} (hα : 0 < α)
    (hc : 0 ≤ C) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (boundary : ∀ k : ℕ, ∀ s ∈ Set.Ico 0 t,
      let patch := fun p => changedChecks H Kz (flip p)
      let patchK := ball patch seed k
      let fK := cutClock (penaltyEnergy H Kz) (fun p x => x+flip p) β (active patch patchK) s f
      (∑ p ∈ touching patchK patch \ active patch patchK, ‖(fun x => fK (x+flip p))-fK‖) ≤
        C*η^(k+1)*‖f‖) :
    ∃ sh : ℕ → ℕ → Obs (H.range × Kz.range),
      (∀ i : ℕ, i < ⌈t/α^2⌉₊ →
        HasSum (sh i) (clock (penaltyEnergy H Kz) (fun p x => x+flip p) β (i*α^2) f)) ∧
      (∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ‖sh i k‖ ≤ (1+2*(C*t))*‖f‖*η^k) ∧
      (∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ∃ s : Finset (J ⊕ K),
        (s.card:ℝ) ≤ (max 1 seed.card:ℕ)*((1+d*q:ℕ):ℝ)^k ∧
          Supported (checkBit H Kz) s (sh i k)) := by
  let patch p := changedChecks H Kz (flip p)
  let e := penaltyEnergy H Kz
  let dest := fun p (x : H.range × Kz.range) => x+flip p
  have inc : ∀ x, (univ.filter fun p => x∈patch p).card ≤ d := by
    intro x
    simpa [patch,changedChecks] using degree x
  obtain ⟨R,_,h⟩ := reference_shells_uniform (checkBit H Kz) e dest patch
    (css_local_moves H Kz flip) seed β f fLocal d q inc width hc hη hη₁ boundary
  have sample (i : ℕ) (hi : i < ⌈t/α^2⌉₊) : (i:ℝ)*α^2 ∈ Set.Icc 0 t :=
    ⟨by positivity, ((lt_div_iff₀ (by positivity : 0 < α^2)).mp (Nat.lt_ceil.mp hi)).le⟩
  refine ⟨fun i => referenceShell e dest β (i*α^2) patch seed R f,
    fun i hi => (h _ (sample i hi)).1, fun i hi => (h _ (sample i hi)).2.1, ?_⟩
  intro i hi k
  obtain ⟨s,card,supp⟩ := (h _ (sample i hi)).2.2 k
  refine ⟨s, ?_, supp⟩
  exact_mod_cast card.trans (Nat.mul_le_mul_right _ (le_max_right 1 seed.card))

end CSS
end
end MemoryProofs.LogisticShells

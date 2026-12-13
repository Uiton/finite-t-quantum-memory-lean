import MemoryProofs.LogisticShells
import MemoryProofs.PacketContactGeometry

namespace MemoryProofs.LogisticInfluence
open Finset MeasureTheory MemoryProofs.LogisticSemigroup MemoryProofs.LogisticLocal
open MemoryProofs.LogisticShells MemoryProofs.PacketIncidence MemoryProofs.PacketBoundaryPaths
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

variable {X S P V : Type*} [DecidableEq X] [Fintype S] [Fintype P] [DecidableEq P]

/-- Pull an observable back along one proposed move. -/
def translate (move : S → S) : Obs S →L[ℝ] Obs S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f x => f (move x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def variation (move : S → S) (f : Obs S) : ℝ :=
  ‖(translate move-1) f‖

theorem variation_le (move : S → S) (f : Obs S) : variation move f ≤ 2*‖f‖ := by
  have pull : ‖translate move f‖ ≤ ‖f‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => norm_le_pi_norm f (move x)
  change ‖translate move f-f‖ ≤ _
  exact (norm_sub_le _ _).trans ((add_le_add_right pull ‖f‖).trans_eq (by ring))

omit [Fintype S] [Fintype P] [DecidableEq P] in
private theorem rate_change_le (e : S → ℝ) (dest : P → S → S) (β : ℝ)
    (j : P) (x y : S) :
    ‖rate e dest β j y-rate e dest β j x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [rate_nonneg e dest β j y,rate_nonneg e dest β j x,
    rate_le_one e dest β j y,rate_le_one e dest β j x]

/-- The source driving a translated observable depends only on proposals
whose read/change patches overlap. All translations need only commute on
the realizable configuration space. -/
theorem translated_generator_bound (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (localMoves : LocalMoves coord e dest patch)
    (comm : ∀ i j, Function.Commute (dest i) (dest j)) (β : ℝ) (allowed : Finset P)
    (i : P) (f : Obs S) :
    let D := translate (dest i)-1
    let K := cutGenerator e dest β allowed
    ‖D (K f)-K (D f)‖ ≤ advance (fun p => touching (patch p) patch) (fun p => variation (dest p) f) i := by
  dsimp only
  let K := cutGenerator e dest β allowed
  let L := translate (dest i)
  have cancel : (L-1) (K f)-K ((L-1) f) = L (K f)-K (L f) := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub]
    abel
  rw [cancel]
  let near := touching (patch i) patch
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).mpr
  intro x
  let term (j : P) :=
    (rate e dest β j (dest i x)-rate e dest β j x)*(f (dest j (dest i x))-f (dest i x))
  have row : (L (K f)-K (L f)) x = ∑ j ∈ allowed, term j := by
    change K f (dest i x)-K (L f) x = _
    simp only [K,cutGenerator_apply,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    change rate e dest β j (dest i x)*(f (dest j (dest i x))-f (dest i x))-
        rate e dest β j x*(f (dest i (dest j x))-f (dest i x)) = _
    rw [comm i j x]
    unfold term
    ring
  have cutoff : (∑ j ∈ allowed, term j) = ∑ j ∈ allowed ∩ near, term j := by
    symm
    apply sum_subset inter_subset_left
    intro j hj far
    have dis : Disjoint (patch i) (patch j) := Finset.disjoint_left.mpr (fun y hy hy' =>
      far (mem_inter.mpr ⟨hj,mem_touching.mpr ⟨y,hy,hy'⟩⟩))
    have same : Agrees coord (patch j) (dest i x) x := by
      intro y hy
      exact localMoves.outside i x y (fun hi => (Finset.disjoint_left.mp dis hi hy).elim)
    have rateSame : rate e dest β j (dest i x)=rate e dest β j x := by
      unfold rate
      rw [localMoves.increment j _ _ same]
    simp [term,rateSame]
  rw [row,cutoff]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun j _ => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j _ _ => norm_nonneg ( (translate (dest j)-1) f))))
  dsimp only [term]
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rate_change_le e dest β j x (dest i x))).trans
    (norm_le_pi_norm ((translate (dest j)-1) f) (dest i x))

omit [Fintype P] [DecidableEq P] in
private theorem continuous_cut (e : S → ℝ) (dest : P → S → S) (β : ℝ) (allowed : Finset P) :
    Continuous (cutClock e dest β allowed) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (hasDerivAt_exp_smul_const (cutGenerator e dest β allowed) t).continuousAt

omit [Fintype P] [DecidableEq P] in
private theorem continuous_variation (e : S → ℝ) (dest : P → S → S) (β : ℝ)
    (allowed : Finset P) (f : Obs S) (i : P) :
    Continuous (fun t => variation (dest i) (cutClock e dest β allowed t f)) := by
  unfold variation
  exact (((translate (dest i)-1).continuous).comp
    ((continuous_cut e dest β allowed).clm_apply continuous_const)).norm

/-- Duhamel interpolation on the actual cut clock gives a local Volterra
inequality for the variation of a single move. -/
theorem variation_volterra (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (localMoves : LocalMoves coord e dest patch)
    (comm : ∀ i j, Function.Commute (dest i) (dest j)) (β : ℝ) (allowed : Finset P)
    (i : P) (f : Obs S) {t : ℝ} (ht : 0 ≤ t) :
    variation (dest i) (cutClock e dest β allowed t f) ≤ variation (dest i) f +
      ∫ s in (0:ℝ)..t, advance (fun p => touching (patch p) patch)
        (fun p => variation (dest p) (cutClock e dest β allowed s f)) i := by
  let C := cutClock e dest β allowed
  let K := cutGenerator e dest β allowed
  let D := translate (dest i)-1
  let y (s : ℝ) := C s f
  let P (s : ℝ) := C (t-s) (D (y s))
  let der (s : ℝ) := C (t-s) (D (K (y s))-K (D (y s)))
  have cK (s : ℝ) : C s (K f)=K (y s) := by
    have h : Commute K (C s) := ((Commute.refl K).smul_right s).exp_right ℝ
    exact congrArg (fun L : Obs S →L[ℝ] Obs S => L f) h.eq.symm
  have derivatives (s : ℝ) : HasDerivAt P (der s) s := by
    have inner : HasDerivAt (fun u : ℝ => t-u) (0-1) s :=
      (hasDerivAt_const s t).sub (hasDerivAt_id s)
    have r := (hasDerivAt_exp_smul_const K (t-s)).scomp s inner
    have c : HasDerivAt y (C s (K f)) s := clock_derivative e (fun p : allowed => dest p) β f s
    rw [cK s] at c
    have total := r.clm_apply (D.hasFDerivAt.comp_hasDerivAt s c)
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,Function.comp_apply] at total
    change HasDerivAt P ((0-1) • (C (t-s) (K (D (y s))))+C (t-s) (D (K (y s)))) s at total
    rw [sub_eq_add_neg,zero_add,neg_smul,one_smul,add_comm,← sub_eq_add_neg,← map_sub] at total
    exact total
  have cc := continuous_cut e dest β allowed
  have cy : Continuous y := cc.clm_apply continuous_const
  have cd : Continuous der :=
    (cc.comp (continuous_const.sub continuous_id)).clm_apply
      ((D.continuous.comp (K.continuous.comp cy)).sub (K.continuous.comp (D.continuous.comp cy)))
  have integral : (∫ s in (0:ℝ)..t, der s)=P t-P 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => derivatives s)
      (cd.intervalIntegrable 0 t)
  have integrated : ‖P t-P 0‖ ≤
      ∫ s in (0:ℝ)..t, advance (fun p => touching (patch p) patch) (fun p => variation (dest p) (y s)) i := by
    rw [← integral]
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    have rhs : Continuous (fun s => advance (fun p => touching (patch p) patch)
        (fun p => variation (dest p) (y s)) i) :=
      continuous_finset_sum _ (fun p _ => continuous_variation e dest β allowed f p)
    apply intervalIntegral.integral_mono_on ht (cd.norm.intervalIntegrable 0 t)
      (rhs.intervalIntegrable 0 t)
    intro s hs
    exact (cutClock_contract e dest β allowed _ (sub_nonneg.mpr hs.2) _).trans
      (translated_generator_bound coord e dest patch localMoves comm β allowed i (y s))
  have p₀ : P 0=C t (D f) := by simp [P,y,C,cutClock,clock_zero]
  have pₜ : P t=D (y t) := by simp [P,C,cutClock,clock_zero]
  have endBound : ‖P 0‖ ≤ variation (dest i) f := by
    rw [p₀]
    exact cutClock_contract e dest β allowed t ht _
  change ‖D (y t)‖ ≤ _
  rw [← pₜ,← sub_add_cancel (P t) (P 0)]
  exact (norm_add_le _ _).trans ((add_le_add integrated endBound).trans_eq (add_comm _ _))

private theorem path_in_ball (patch : P → Finset X) (seed : Finset X) :
    ∀ n i, reaches (fun p => touching (patch p) patch) (fun p => p∈touching seed patch) n i →
      patch i ⊆ ball patch seed (n+1)
  | 0,i,h => fun y hy => mem_union_right _ (mem_biUnion.mpr ⟨i,h,hy⟩)
  | n+1,i,⟨j,hj,hs⟩ => by
    obtain ⟨x,hxi,hxj⟩ := mem_touching.mp hj
    intro y hy
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_touching.mpr ⟨x,path_in_ball patch seed n j hs hxj,hxi⟩,hy⟩)

/-- With no overlap path shorter than the cut radius, the variation
of an omitted move decays exponentially in that radius. -/
theorem omitted_variation (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (localMoves : LocalMoves coord e dest patch)
    (comm : ∀ i j, Function.Commute (dest i) (dest j)) (β : ℝ)
    (seed : Finset X) (f : Obs S) (fLocal : Supported coord seed f)
    (d q : ℕ) (degree : ∀ x, (univ.filter fun p => x∈patch p).card ≤ d)
    (width : ∀ p, (patch p).card ≤ q) (r : ℕ) (i : P) (missing : i ∉ active patch (ball patch seed r))
    {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) :
    let cut := cutClock e dest β (active patch (ball patch seed r)) t f
    variation (dest i) cut ≤ 2*‖f‖*Real.exp (-μ*(r:ℝ))*Real.exp ((q*d:ℕ)*t*Real.exp μ) := by
  let adj := fun p => touching (patch p) patch
  let hit := fun p => p∈touching seed patch
  let C := cutClock e dest β (active patch (ball patch seed r))
  have deg (p : P) : ((adj p).card:ℝ) ≤ (q*d:ℕ) := by
    exact_mod_cast (cardinal _ patch d (fun x _ => degree x)).trans
      (Nat.mul_le_mul_right d (width p))
  have localStart (p : P) (far : ¬hit p) : variation (dest p) f=0 := by
    apply norm_eq_zero.mpr
    ext x
    change f (dest p x)-f x=0
    rw [fLocal _ _ (fun y hy => localMoves.outside p x y (fun hp => far (mem_touching.mpr ⟨y,hy,hp⟩))),sub_self]
  have noShort (k : ℕ) (hk : k < r) : ¬reaches adj hit k i := by
    intro path
    apply missing
    exact mem_filter.mpr ⟨mem_univ _,(path_in_ball patch seed k i path).trans
      (ball_mono patch seed (Nat.succ_le_of_lt hk))⟩
  have h := factorial_boundary adj hit (fun p => variation (dest p) f)
    (fun p s => variation (dest p) (C s f)) (a := 1) (d := (q*d:ℕ)) (T := t)
    (K := 2*‖f‖) (cap := 2*‖f‖) (by norm_num) (by positivity) (by positivity) (by positivity) hμ
    deg localStart (fun p => ⟨norm_nonneg _,variation_le _ _⟩)
    (continuous_variation e dest β _ f) (fun p s hs => (variation_le _ _).trans
      (mul_le_mul_of_nonneg_left (cutClock_contract e dest β _ s hs.1 f) (by norm_num)))
    (fun p s hs => by rw [one_mul]; exact variation_volterra coord e dest patch localMoves comm β _ p f hs.1)
    i r noShort (show t ∈ Set.Icc 0 t from ⟨ht,le_rfl⟩)
  simpa only [one_mul] using h

/-- Summing only the crossing proposals gives the geometric boundary budget
needed by the clock shell theorem. Its constants use the seed size and
local geometry, with no total-site count. -/
theorem clock_boundary_decay (coord : S → X → V) (e : S → ℝ) (dest : P → S → S)
    (patch : P → Finset X) (localMoves : LocalMoves coord e dest patch)
    (comm : ∀ i j, Function.Commute (dest i) (dest j)) (β : ℝ)
    (seed : Finset X) (f : Obs S) (fLocal : Supported coord seed f)
    (d q : ℕ) (degree : ∀ x, (univ.filter fun p => x∈patch p).card ≤ d)
    (width : ∀ p, (patch p).card ≤ q) (r : ℕ) {t T μ : ℝ}
    (ht : 0 ≤ t) (hT : t ≤ T) (hμ : 0 ≤ μ) :
    let s := ball patch seed r
    let fK := cutClock e dest β (active patch s) t f
    let η := ((1+d*q:ℕ):ℝ)*Real.exp (-μ)
    let C := 2*(seed.card*d:ℕ)*Real.exp ((q*d:ℕ)*T*Real.exp μ)
    (∑ p ∈ touching s patch \ active patch s, ‖(fun x => fK (dest p x))-fK‖) ≤ C*η^r*‖f‖ := by
  dsimp only
  let s := ball patch seed r
  let boundary := touching s patch \ active patch s
  have count : (boundary.card:ℝ) ≤ (seed.card*d:ℕ)*((1+d*q:ℕ):ℝ)^r := by
    have h := (card_le_card (sdiff_subset (s := touching s patch) (t := active patch s))).trans
      (cardinal s patch d (fun x _ => degree x))
    have b := Nat.mul_le_mul_right d (ball_card patch seed d q degree width r)
    rw [Nat.mul_right_comm] at b
    exact_mod_cast h.trans b
  have expBound : Real.exp ((q*d:ℕ)*t*Real.exp μ) ≤ Real.exp ((q*d:ℕ)*T*Real.exp μ) := by
    apply Real.exp_le_exp.mpr
    gcongr
  have part (p : P) (hp : p∈boundary) :
      variation (dest p) (cutClock e dest β (active patch s) t f) ≤
        2*‖f‖*Real.exp (-μ*(r:ℝ))*Real.exp ((q*d:ℕ)*T*Real.exp μ) :=
    (omitted_variation coord e dest patch localMoves comm β seed f fLocal d q degree width
      r p (mem_sdiff.mp hp).2 ht hμ).trans
      (mul_le_mul_of_nonneg_left expBound (by positivity))
  refine (sum_le_sum (fun p hp => part p hp)).trans ?_
  simp only [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,show (r:ℝ)*(-μ)= -μ*(r:ℝ) by ring]
  ring

section CSS
open MemoryProofs.Barrier
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
variable {I J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
variable (H : Bits I →+ Bits J) (Kz : Bits I →+ Bits K)
  [Fintype H.range] [Fintype Kz.range]

/-- The CSS clock has exact shells at all collision-clock samples, with
geometric decay strong enough to pay the cubic support budget. The
coefficients depend on the seed and the local proposal geometry. -/
theorem css_geometric_shells (flip : P → H.range × Kz.range)
    (seed : Finset (J ⊕ K)) (β : ℝ) (f : Obs (H.range × Kz.range))
    (fLocal : Supported (checkBit H Kz) seed f)
    (d q : ℕ) (degree : ∀ x, (univ.filter fun p => checkBit H Kz (flip p) x ≠ 0).card ≤ d)
    (width : ∀ p, (changedChecks H Kz (flip p)).card ≤ q)
    {t α : ℝ} (ht : 0 ≤ t) (hα : 0 < α) :
    let growth := ((1+d*q:ℕ):ℝ)
    let μ := Real.log (growth^4)+1
    let η := growth*Real.exp (-μ)
    let C := (2*(seed.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
    let B := (1+2*(C*t))*‖f‖
    ∃ sh : ℕ → ℕ → Obs (H.range × Kz.range),
      0 ≤ B ∧ 0 ≤ η ∧ growth^3*η < 1 ∧
      (∀ i : ℕ, i < ⌈t/α^2⌉₊ →
        HasSum (sh i) (clock (penaltyEnergy H Kz) (fun p x => x+flip p) β (i*α^2) f)) ∧
      (∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ‖sh i k‖ ≤ B*η^k) ∧
      (∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ∃ s : Finset (J ⊕ K),
        (s.card:ℝ) ≤ (max 1 seed.card:ℕ)*growth^k ∧ Supported (checkBit H Kz) s (sh i k)) := by
  dsimp only
  let growth := ((1+d*q:ℕ):ℝ)
  have growOne : 1 ≤ growth := by
    dsimp only [growth]
    exact_mod_cast (show 1 ≤ (1+d*q:ℕ) by omega)
  have growPos : 0 < growth := zero_lt_one.trans_le growOne
  let μ := Real.log (growth^4)+1
  let η := growth*Real.exp (-μ)
  let C := (2*(seed.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
  have μ₀ : 0 ≤ μ := by
    dsimp only [μ]
    exact add_nonneg (Real.log_nonneg (one_le_pow₀ growOne)) zero_le_one
  have η₀ : 0 < η := mul_pos growPos (Real.exp_pos _)
  have small : growth^3*η<1 := by
    have eq : growth^3*η=Real.exp (-1) := by
      rw [show growth^3*η=(growth^4)*Real.exp (-μ) by dsimp [η]; ring,
        show -μ= -1-Real.log (growth^4) by dsimp [μ]; ring,Real.exp_sub,
        Real.exp_log (pow_pos growPos _)]
      field_simp
    rw [eq]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have η₁ : η≤1 :=
    (le_mul_of_one_le_left η₀.le (one_le_pow₀ growOne)).trans small.le
  have C₀ : 0 ≤ C := by dsimp [C]; positivity
  let patch p := changedChecks H Kz (flip p)
  let e := penaltyEnergy H Kz
  let dest := fun p (x : H.range × Kz.range) => x+flip p
  have commute (i j : P) : Function.Commute (dest i) (dest j) := by
    intro x
    simp only [dest,Function.comp_apply,add_assoc,add_comm (flip j) (flip i)]
  have inc : ∀ x, (univ.filter fun p => x∈patch p).card ≤ d := by
    intro x
    simpa [patch,changedChecks] using degree x
  obtain ⟨sh,expand,decay,support⟩ := css_shells_at_samples H Kz flip seed β f fLocal d q degree
    width (t := t) (C := C) (η := η) hα C₀ η₀.le η₁ (fun k s hs => by
      refine (clock_boundary_decay (checkBit H Kz) e dest patch (css_local_moves H Kz flip)
        commute β seed f fLocal d q inc width k (t := s) (T := t) hs.1 hs.2.le μ₀).trans_eq ?_
      change 2*(seed.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ)*η^k*‖f‖ = C*η^(k+1)*‖f‖
      rw [pow_succ]
      dsimp only [C]
      field_simp
      ring)
  have B₀ : 0 ≤ (1+2*(C*t))*‖f‖ := by positivity
  exact ⟨sh,B₀,η₀.le,small,expand,decay,support⟩

end CSS
end
end MemoryProofs.LogisticInfluence

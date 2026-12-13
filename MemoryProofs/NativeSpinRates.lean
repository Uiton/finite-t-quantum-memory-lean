import MemoryProofs.NativeContourWeight
import MemoryProofs.ContourSpinCost
import MemoryProofs.PacketSupport

namespace MemoryProofs.NativeSpinRates
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Diagonal
open MemoryProofs.WorkSamples MemoryProofs.NativeGaussianWork MemoryProofs.NativeWorkSum
open MemoryProofs.DrivenContour MemoryProofs.LabelledDyson MemoryProofs.Gibbs
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
set_option maxHeartbeats 2000000

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem diagonal_adj (e : I → ℝ) : (realDiag e)ᴴ = realDiag e := by
  ext i j
  by_cases eq : i = j
  · subst j; simp [realDiag,Matrix.conjTranspose_apply,Complex.star_def]
  · simp [realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply,eq,Ne.symm eq]

omit [Fintype I] in
private theorem diagonal_sum {C : Type*} [Fintype C] (e : C → I → ℝ) :
    ∑ j, realDiag (e j) = realDiag (∑ j, e j) := by
  ext i j
  by_cases eq : i=j
  · subst j
    simp [Matrix.sum_apply,realDiag,Finset.sum_apply]
  · simp [Matrix.sum_apply,realDiag,Matrix.diagonal_apply,eq]

private theorem heat_real (e : I → ℝ) (s : ℝ) :
    BranchExpansion.heat (realDiag e) (-(s:ℂ)) = SpinWords.heat e s := by
  rw [BoxOscillator.diagonal_heat]
  unfold SpinWords.heat realDiag
  apply congrArg Matrix.diagonal
  funext i
  rw [← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_exp]

private theorem forward_letter (e : I → ℝ) (A : Mat I) (t : ℝ) :
    spinAt (realDiag e) A (-1) t = SpinWords.rotate e t (-A) := by
  unfold spinAt SpinWords.rotate
  simpa only [mul_neg,mul_one,neg_neg,neg_smul,one_smul,Complex.ofReal_neg] using
    congrArg₂ (fun l r => l*(-A)*r) (heat_real e (-t)) (heat_real e t)

private theorem reverse_letter (e : I → ℝ) (A : Mat I) (t : ℝ) :
    spinAt (realDiag e) A 1 t = SpinWords.rotate e (-t) A := by
  unfold spinAt SpinWords.rotate
  simpa only [mul_one,neg_neg,one_smul,Complex.ofReal_neg] using
    congrArg₂ (fun l r => l*A*r) (heat_real e t) (heat_real e (-t))

theorem real_letter_norm (K A : Mat I) (herm : Kᴴ=K) (t : ℝ) :
    ‖spinAt K A Chip.negI t‖ = ‖A‖ := by
  let U := evolution K t
  have unit : U*Uᴴ=1 := evolution_unitary K herm t
  unfold spinAt
  rw [←mul_neg,← Chip.inverse_time K herm t,←Chip.evolution_as_heat,
    Sylvester.right_norm unit,Sylvester.left_norm (by simpa using unit),norm_smul]
  simp [Chip.negI]

private theorem local_neg {e : I → ℝ} {q : ℝ} {A : Mat I}
    (h : ContourSpinCost.Local e q A) : ContourSpinCost.Local e q (-A) := by
  obtain ⟨near,far,eq,lo,hi,comm⟩ := h
  exact ⟨near,far,eq,lo,hi,comm.neg_right⟩

private theorem local_adj {e : I → ℝ} {q : ℝ} {A : Mat I}
    (h : ContourSpinCost.Local e q A) : ContourSpinCost.Local e q (Aᴴ) := by
  obtain ⟨near,far,eq,lo,hi,comm⟩ := h
  refine ⟨near,far,eq,lo,hi,?_⟩
  have adj := congrArg Matrix.conjTranspose comm.eq
  simpa only [Matrix.conjTranspose_mul,diagonal_adj] using adj.symm

private theorem adj_prod (l : List (Mat I)) :
    l.prodᴴ = (l.reverse.map Matrix.conjTranspose).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp [List.reverse_cons,ih,List.prod_append]

private theorem budget_le {n : ℕ} (q T : ℝ) (L : Fin n → ℝ × Mat I) (R : Fin n → ℝ)
    (cap : ∀ i, ‖(L i).2‖ ≤ R i) :
    ContourSpinCost.budget q T (List.ofFn L) ≤ ∏ i, Real.exp (T*q)*R i := by
  simp only [ContourSpinCost.budget,List.map_ofFn,List.prod_ofFn]
  exact prod_le_prod (fun i _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun i _ => mul_le_mul_of_nonneg_left (cap i) (Real.exp_pos _).le)

private theorem budget_nonneg (q T : ℝ) (L : List (ℝ × Mat I)) : 0 ≤ ContourSpinCost.budget q T L := by
  induction L with
  | nil => simp [ContourSpinCost.budget]
  | cons v rest ih =>
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ih

private theorem budget_reverse (q T : ℝ) (L : List (ℝ × Mat I)) :
    ContourSpinCost.budget q T L.reverse = ContourSpinCost.budget q T L := by
  simp [ContourSpinCost.budget,List.map_reverse,List.prod_reverse]

private theorem rotate_zero (e : I → ℝ) (X : Mat I) : SpinWords.rotate e 0 X = X := by
  ext i j
  simp [SpinWords.rotate_entry]

variable {A C J : Type*} [Fintype C]

/-- The actual finite-box spin sample is bounded slot by slot, including
the adjointed and reversed first real branch. -/
theorem spin_sample_bound (e : C → I → ℝ) (K : Mat I) (site : A ⊕ J → Mat I)
    {β q : ℝ} (hb : 0 ≤ β) (hq : 0 ≤ q) (herm : Kᴴ=K)
    (heatCap : A ⊕ J → ℝ) (gateCap : C → ℝ)
    (heatNorm : ∀ l, ‖site l‖ ≤ heatCap l)
    (checkNorm : ∀ l, ‖realDiag (e l)‖ ≤ gateCap l)
    (heatLocal : ∀ l, ContourSpinCost.Local (∑ j, e j) q (site l))
    (realLocal : ∀ l s, ContourSpinCost.Local (∑ j, e j) q
      (spinAt K (Sum.elim (fun j => realDiag (e j)) site l) Chip.negI s))
    (phys : Bool) (t : ℝ) (w : Chip.Quad (A ⊕ J) C)
    (a : Fin w.1.1.1.1 → ℝ) (b : Fin w.1.1.2.1 → ℝ)
    (c : Fin w.1.2.1 → ℝ) (d : Fin w.2.1 → ℝ)
    (ha : OrderedIntegrals.Ordered (2*β) a) (hc : OrderedIntegrals.Ordered β c) :
    let E := ∑ j, e j
    let G := spinEndpoint K phys t
    let x := Real.exp (2*β*q)
    ‖spinSample β t K (fun j => realDiag (e j)) site phys w a b c d‖ ≤
      (Fintype.card I * ‖SpinWords.heat E (2*β)*Gᴴ*SpinWords.heat E (-β)‖) *
        wordWeight (fun l => x*heatCap l) (fun l => x*Sum.elim gateCap heatCap l) w := by
  dsimp only
  let E := ∑ j, e j
  let G := spinEndpoint K phys t
  let X := Sum.elim (fun j => realDiag (e j)) site
  let R := Sum.elim gateCap heatCap
  let T := 2*β
  let x := Real.exp (T*q)
  let U₁ i := (a i,-site (w.1.1.1.2 i))
  let U₂ i := ((0:ℝ),(spinAt K (X (w.1.1.2.2 i)) Chip.negI (b i))ᴴ)
  let U₃ i := (-c i,site (w.1.2.2 i))
  let U₄ i := ((0:ℝ),spinAt K (X (w.2.2 i)) Chip.negI (d i))
  let L₁ := List.ofFn U₁ ++ (List.ofFn U₂).reverse
  let L₂ := List.ofFn U₃
  let L₃ := List.ofFn U₄
  have unitG : Gᴴ*G=1 := by
    cases phys <;> simp [G,spinEndpoint,mul_eq_one_comm.mp (evolution_unitary K herm t)]
  have normR : ∀ l, ‖X l‖ ≤ R l := by
    intro l
    cases l with
    | inl j => exact checkNorm j
    | inr j => exact heatNorm j
  have clocks₁ : ∀ v ∈ L₁, |v.1-T| ≤ T ∧ ContourSpinCost.Local E q v.2 := by
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact ⟨abs_le.mpr ⟨by dsimp [U₁,T]; linarith [ha.2 i |>.1],
        by dsimp [U₁,T]; linarith [ha.2 i |>.2]⟩,local_neg (heatLocal _)⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp h)
      exact ⟨by simp [U₂,T,abs_of_nonneg (show 0 ≤ 2*β by positivity)],local_adj (realLocal _ _)⟩
  have clocks₂ : ∀ v ∈ L₂, |v.1-0| ≤ T ∧ ContourSpinCost.Local E q v.2 := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨by simpa [U₃,T,abs_of_nonneg (hc.2 i).1] using
       (show c i ≤ 2*β by linarith [(hc.2 i).2]),heatLocal _⟩
  have clocks₃ : ∀ v ∈ L₃, |v.1-0| ≤ T ∧ ContourSpinCost.Local E q v.2 := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨by simp [U₄,T,hb],realLocal _ _⟩
  have eq : spinSample β t K (fun j => realDiag (e j)) site phys w a b c d =
      (SpinWords.heat E T * ContourSpinCost.word E 0 L₁ * Gᴴ * SpinWords.heat E (-β) *
        ContourSpinCost.word E 0 L₂ * G * ContourSpinCost.word E 0 L₃).trace := by
    change (BranchExpansion.heat (∑ j, realDiag (e j)) (-(2*β:ℂ)) *
        ((timed w.1.1.1 a).map (fun p => spinAt (∑ j, realDiag (e j)) (site p.1) (-1) p.2)).prod *
        (((timed w.1.1.2 b).map (fun p => spinAt K (X p.1) Chip.negI p.2)).prod)ᴴ *
        Gᴴ * BranchExpansion.heat (∑ j, realDiag (e j)) (β:ℂ) *
        ((timed w.1.2 c).map (fun p => spinAt (∑ j, realDiag (e j)) (site p.1) 1 p.2)).prod *
        G * ((timed w.2 d).map (fun p => spinAt K (X p.1) Chip.negI p.2)).prod).trace = _
    rw [diagonal_sum]
    simp only [timed,List.map_ofFn]
    simp only [L₁,L₂,L₃,ContourSpinCost.word,List.map_append,List.prod_append,List.map_reverse,
      List.map_ofFn,U₁,U₂,U₃,U₄,sub_zero,rotate_zero,forward_letter,reverse_letter,adj_prod,
      List.map_ofFn]
    have h1 : BranchExpansion.heat (realDiag E) (-(2*β:ℂ)) = SpinWords.heat E T := by
      simpa [T] using heat_real E T
    have h2 : BranchExpansion.heat (realDiag E) (β:ℂ) = SpinWords.heat E (-β) := by simpa using heat_real E (-β)
    rw [h1,h2]
    simp only [Matrix.mul_assoc,Function.comp_def,rotate_zero]
    rfl
  rw [eq]
  have bound := ContourSpinCost.four_branch_trace E T β q T hq G unitG L₁ L₂ L₃ clocks₁ clocks₂ clocks₃
  have b1 := budget_le q T U₁ (fun i => heatCap (w.1.1.1.2 i)) (fun i => by simpa [U₁] using heatNorm (w.1.1.1.2 i))
  have b2 := budget_le q T U₂ (fun i => R (w.1.1.2.2 i)) (fun i => by
    simpa [U₂,Matrix.l2_opNorm_conjTranspose,real_letter_norm K _ herm] using normR (w.1.1.2.2 i))
  have b3 := budget_le q T U₃ (fun i => heatCap (w.1.2.2 i)) (fun i => heatNorm (w.1.2.2 i))
  have b4 := budget_le q T U₄ (fun i => R (w.2.2 i)) (fun i => by
    simpa [U₄,real_letter_norm K _ herm] using normR (w.2.2 i))
  have b12 : ContourSpinCost.budget q T L₁ ≤
      (∏ i, x*heatCap (w.1.1.1.2 i))*(∏ i, x*R (w.1.1.2.2 i)) := by
    simp only [L₁,ContourSpinCost.budget,List.map_append,List.prod_append]
    change ContourSpinCost.budget q T (List.ofFn U₁) *
      ContourSpinCost.budget q T (List.ofFn U₂).reverse ≤ _
    rw [budget_reverse]
    exact mul_le_mul b1 b2
      (budget_nonneg _ _ _)
      (prod_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (heatNorm _))))
  refine bound.trans ?_
  change _ ≤ (Fintype.card I * ‖SpinWords.heat E T*Gᴴ*SpinWords.heat E (-β)‖) *
     (((∏ i, x*heatCap (w.1.1.1.2 i))*(∏ i, x*R (w.1.1.2.2 i))) *
        (∏ i, x*heatCap (w.1.2.2 i))*(∏ i, x*R (w.2.2 i)))
  have h₁ : 0 ≤ ∏ i, x*heatCap (w.1.1.1.2 i) :=
    prod_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (heatNorm _)))
  have h₂ : 0 ≤ ∏ i, x*R (w.1.1.2.2 i) :=
    prod_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (normR _)))
  have h₃ : 0 ≤ ∏ i, x*heatCap (w.1.2.2 i) :=
    prod_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (heatNorm _)))
  rw [← mul_assoc,← mul_assoc]
  gcongr <;> apply budget_nonneg

section Physical
open MeasureTheory MemoryProofs.PhysicalBank
variable [Fintype A] [Fintype J] [DecidableEq J] [DecidableEq C]

omit [Fintype A] in
/-- From the physical incident-check lists and the on-site norm budgets to
the normalized joint finite-box sample with the native Wick word. -/
theorem sample_from_incidence
    (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] {β v q ε g : ℝ}
    (spec : PulseBath.Spectrum μ β v) (anchor : J) (m k : ℕ)
    (e : C → I → ℝ) (K : Mat I) (site : A ⊕ J → Mat I) (herm : Kᴴ=K)
    (checkLow : ∀ j i, 0 ≤ e j i) (checkHigh : ∀ j i, e j i ≤ 1)
    (disorder : ∀ j, ‖site (.inl j)‖ ≤ ε) (field : ∀ j, ‖site (.inr j)‖ ≤ g)
    (hq : 0 ≤ q) (heatNear : A ⊕ J → Finset C) (realNear : C ⊕ (A ⊕ J) → ℝ → Finset C)
    (heatWidth : ∀ l, ((heatNear l).card : ℝ) ≤ q)
    (realWidth : ∀ l s, ((realNear l s).card : ℝ) ≤ q)
    (heatFar : ∀ l j, j ∉ heatNear l → Commute (realDiag (e j)) (site l))
    (realFar : ∀ l s j, j ∉ realNear l s → Commute (realDiag (e j))
       (spinAt K (Sum.elim (fun j => realDiag (e j)) site l) Chip.negI s))
    (phys : Bool) (t : ℝ) (w : Chip.Quad (A ⊕ J) C)
    (a : Fin w.1.1.1.1 → ℝ) (b : Fin w.1.1.2.1 → ℝ)
    (c : Fin w.1.2.1 → ℝ) (d : Fin w.2.1 → ℝ)
    (ha : OrderedIntegrals.Ordered (2*β) a) (hc : OrderedIntegrals.Ordered β c) :
    let E := ∑ j, e j
    let G := spinEndpoint K phys t
    let x := Real.exp (2*β*q)
    let heatRate := Sum.elim (fun _ : A => x*ε) (fun _ : J => x*g)
    let pulseRate := Sum.elim (fun _ : C => x) heatRate
    ‖sample (chip μ β m k K (fun j => realDiag (e j)) site) phys β t w a b c d /
       (BranchExpansion.heat (free J m (k+1)) (-(β:ℂ))).trace‖ ≤
      ((Fintype.card I * ‖SpinWords.heat E (2*β)*Gᴴ*SpinWords.heat E (-β)‖) *
        wordWeight heatRate pulseRate w)*wickWeight v w := by
  dsimp only
  let heatCap : A ⊕ J → ℝ := Sum.elim (fun _ => ε) (fun _ => g)
  have hnorm (l : A ⊕ J) : ‖site l‖ ≤ heatCap l := by
    cases l with
    | inl j => exact disorder j
    | inr j => exact field j
  have checkNorm (j : C) : ‖realDiag (e j)‖ ≤ 1 := by
    apply diag_norm_le _ zero_le_one
    intro i
    simpa only [Complex.norm_real,Real.norm_of_nonneg (checkLow j i)] using checkHigh j i
  have heatLocal (l : A ⊕ J) := ContourSpinCost.local_of_checks e (site l) (heatNear l)
    checkLow checkHigh (heatFar l) (heatWidth l)
  have realLocal (l : C ⊕ (A ⊕ J)) (s : ℝ) :=
    ContourSpinCost.local_of_checks e _ (realNear l s) checkLow checkHigh (realFar l s) (realWidth l s)
  have h := spin_sample_bound e K site spec.beta.le hq herm heatCap (fun _ => 1)
    hnorm checkNorm heatLocal realLocal phys t w a b c d ha hc
  let x := Real.exp (2*β*q)
  have heat_eq : (fun l => x*heatCap l) = Sum.elim (fun _ : A => x*ε) (fun _ : J => x*g) := by
    funext l
    cases l <;> rfl
  have real_eq : (fun l => x*Sum.elim (fun _ : C => 1) heatCap l) =
      Sum.elim (fun _ : C => x) (Sum.elim (fun _ : A => x*ε) (fun _ : J => x*g)) := by
    funext l
    rcases l with j|(j|j) <;> simp [heatCap]
  dsimp only at h
  rw [heat_eq,real_eq] at h
  exact bound_sample μ spec anchor m k K (fun j => realDiag (e j)) site phys w a b c d ha hc _ h

end Physical

section Supports
variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] [DecidableEq C]

def siteChecks (patch : C → Finset X) (i : X) : Finset C := univ.filter fun j => i ∈ patch j

def incidentChecks (patch : C → Finset X) (s : Finset X) : Finset C :=
  s.biUnion (siteChecks patch)

omit [Fintype X] [Fintype K] [DecidableEq K] in
theorem incident_count (patch : C → Finset X) (s : Finset X) (q : ℕ)
    (degree : ∀ i, (siteChecks patch i).card ≤ q) :
    (incidentChecks patch s).card ≤ s.card*q :=
  card_biUnion_le_card_mul _ _ _ (fun i _ => degree i)

omit [Fintype K] [DecidableEq K] in
theorem nonempty_check_count (patch : C → Finset X) (q : ℕ)
    (degree : ∀ i, (siteChecks patch i).card ≤ q) (nonempty : ∀ j, (patch j).Nonempty) :
    Fintype.card C ≤ Fintype.card X*q := by
  have eq : incidentChecks patch univ = univ := by
    apply eq_univ_of_forall
    intro j
    obtain ⟨i,hi⟩ := nonempty j
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  simpa [eq] using incident_count patch univ q degree

private theorem basis_commute (V D Y : PacketSupport.Op X K) (unit : Vᴴ*V=1)
    (h : Commute (V*D*Vᴴ) (V*Y*Vᴴ)) : Commute D Y := by
  have pair (A B : PacketSupport.Op X K) :
      (V*A*Vᴴ)*(V*B*Vᴴ)=V*(A*B)*Vᴴ := by
    calc _ = V*A*(Vᴴ*V)*B*Vᴴ := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [unit,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have inv (A : PacketSupport.Op X K) : Vᴴ*(V*A*Vᴴ)*V=A := by
    rw [← Matrix.mul_assoc Vᴴ (V*A),← Matrix.mul_assoc Vᴴ V,unit,Matrix.one_mul,
      Matrix.mul_assoc A,unit,Matrix.mul_one]
  have eq := h.eq
  rw [pair,pair] at eq
  have out := congrArg (fun M => Vᴴ*M*V) eq
  simpa only [inv] using out

/-- The check-basis commutator hypothesis follows from disjoint physical
patches. Only the supports before changing basis enter the incidence bound. -/
theorem remote_from_support (V : PacketSupport.Op X K) (unit : Vᴴ*V=1)
    (e : C → (X → K) → ℝ) (patch : C → Finset X) (s : Finset X)
    (Y : PacketSupport.Op X K)
    (checks : ∀ j, V*realDiag (e j)*Vᴴ ∈ PacketSupport.algebra K (patch j))
    (supported : V*Y*Vᴴ ∈ PacketSupport.algebra K s)
    (j : C) (far : j ∉ incidentChecks patch s) : Commute (realDiag (e j)) Y := by
  have dis : Disjoint (patch j) s := by
    rw [Finset.disjoint_left]
    intro x hj hs
    exact far (mem_biUnion.mpr ⟨x,hs,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  exact basis_commute V _ _ unit (PacketSupport.disjoint_comm dis (checks j) supported)

end Supports

end
end MemoryProofs.NativeSpinRates

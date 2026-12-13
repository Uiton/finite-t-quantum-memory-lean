import MemoryProofs.NativeGaussianWork

namespace MemoryProofs.NativeOrderTotals
open Finset Matrix MemoryProofs.Thermal MemoryProofs.DrivenContour
open MemoryProofs.NativeWorkSum MemoryProofs.MomentEstimates
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 950000

abbrev Grade := ℕ × ℕ

/-- Enumerate the ordered grade vectors of a given total. Every slot is
assigned to one of the original branches. -/
def gradeVectors : ℕ → Grade → Finset (List Grade)
  | 0,g => if g = 0 then {[]} else ∅
  | m+1,g => (range (g.1+1)).biUnion fun i => (range (g.2+1)).biUnion fun j =>
      (gradeVectors m (g.1-i,g.2-j)).image (List.cons (i,j))

theorem mem_vectors {m : ℕ} {g : Grade} {xs : List Grade} :
    xs ∈ gradeVectors m g ↔ xs.length = m ∧ xs.sum = g := by
  induction m generalizing g xs with
  | zero =>
    cases xs with
    | nil =>
      by_cases h : g = 0 <;> simp [gradeVectors,h,eq_comm]
    | cons a xs => by_cases h : g = 0 <;> simp [gradeVectors,h]
  | succ m ih =>
    rcases g with ⟨k,n⟩
    cases xs with
    | nil => simp [gradeVectors]
    | cons a xs =>
      rcases a with ⟨i,j⟩
      simp only [gradeVectors,mem_biUnion,mem_range,mem_image, List.cons.injEq,exists_eq_right,
        Prod.mk.injEq,List.length_cons,Nat.succ.injEq,List.sum_cons]
      constructor
      · rintro ⟨l,hl,r,hr,xs',hx,⟨e₁,e₂⟩,e₃⟩
        subst l; subst r; subst xs'
        obtain ⟨hL,hG⟩ := ih.mp hx
        refine ⟨hL,Prod.ext ?_ ?_⟩
        · simp only [Prod.fst_add,hG]; omega
        · simp only [Prod.snd_add,hG]; omega
      · rintro ⟨hL,hG⟩
        have a := congrArg Prod.fst hG
        have b := congrArg Prod.snd hG
        simp only [Prod.fst_add,Prod.snd_add] at a b
        refine ⟨i,by omega,j,by omega,xs,ih.mpr ⟨hL,Prod.ext ?_ ?_⟩,⟨rfl,rfl⟩,rfl⟩
        · dsimp; omega
        · dsimp; omega

/-- The finite sum over native allocations is the same convolution used
by the Wick majorant. This proves the sum at each pair of total orders. -/
theorem convolution (rates : List (ℝ×ℝ)) (k n : ℕ) :
    (∑ g ∈ gradeVectors rates.length (k,n),
        ((rates.zip g).map (fun p => coeff p.1.1 p.2.1 * coeff p.1.2 p.2.2)).prod) =
      coeff (rates.map Prod.fst).sum k * coeff (rates.map Prod.snd).sum n := by
  calc _ = ContourActivities.allocation rates k n := by
          induction rates generalizing k n with
          | nil =>
            by_cases hk : k = 0 <;> by_cases hn : n = 0 <;>
              simp [gradeVectors,ContourActivities.allocation,coeff,hk,hn]
          | cons r rs ih =>
            rw [List.length_cons, gradeVectors, ContourActivities.allocation]
            rw [sum_biUnion]
            · apply sum_congr rfl; intro i _
              rw [sum_biUnion]
              · apply sum_congr rfl; intro j _
                rw [sum_image (by intro a _ b _ eq; exact (List.cons.inj eq).2)]
                simp only [List.zip_cons_cons,List.map_cons,List.prod_cons,← mul_sum,ih]
              · intro i₁ _ i₂ _ neq
                apply disjoint_left.mpr
                intro x p q
                obtain ⟨a,_,rfl⟩ := mem_image.mp p
                obtain ⟨b,_,e⟩ := mem_image.mp q
                exact neq (congrArg Prod.snd (List.cons.inj e).1).symm
            · intro i₁ _ i₂ _ neq
              apply disjoint_left.mpr
              intro x p q
              obtain ⟨j,_,p⟩ := mem_biUnion.mp p
              obtain ⟨l,_,q⟩ := mem_biUnion.mp q
              obtain ⟨a,_,rfl⟩ := mem_image.mp p
              obtain ⟨b,_,e⟩ := mem_image.mp q
              exact neq (congrArg Prod.fst (List.cons.inj e).1).symm
       _ = _ := ContourActivities.allocation_sum rates k n

variable {A C J : Type*} [Fintype A] [Fintype J] [Fintype C]

def branchGrades (w : Chip.Quad (A ⊕ J) C) : List Grade :=
  [Chip.counts ProtocolMoments.isField w.1.1.1,
    Chip.counts (Sum.elim (fun _ => false) ProtocolMoments.isField) w.1.1.2,
    Chip.counts ProtocolMoments.isField w.1.2,
    Chip.counts (Sum.elim (fun _ => false) ProtocolMoments.isField) w.2]

omit [Fintype A] [Fintype J] [Fintype C] in
theorem branch_total (w : Chip.Quad (A ⊕ J) C) :
    (branchGrades w).sum = Chip.workDegree ProtocolMoments.isField w := by
  simp only [branchGrades,Chip.workDegree,List.sum_cons,List.sum_nil,add_zero,add_assoc]

abbrev Native (A J C : Type*) (k n : ℕ) :=
  Fiber (C := C) (ProtocolMoments.isField (A := A) (F := J)) k n
abbrev Allocation (k n : ℕ) := {g : List Grade // g ∈ gradeVectors 4 (k,n)}

def assigned {k n : ℕ} (w : Native A J C k n) : Allocation k n :=
  ⟨branchGrades w.val,mem_vectors.mpr ⟨rfl,(branch_total w.val).trans w.property⟩⟩

/-- Partition the actual finite history fiber. This equivalence preserves
each history, so it applies to actual time integrals as well as majorants. -/
theorem native_regroup (k n : ℕ) (f : Native A J C k n → ℝ) :
    (∑' w, f w) =
      ∑ g : Allocation k n, ∑' w : {w : Native A J C k n // assigned w = g}, f w.val := by
  classical
  letI := Fintype.ofFinite (Native A J C k n)
  letI (g : Allocation k n) := Fintype.ofFinite {w : Native A J C k n // assigned w = g}
  rw [tsum_fintype]
  simp_rw [tsum_fintype]
  rw [← Fintype.sum_sigma (fun p : Σ g : Allocation k n, {w : Native A J C k n // assigned w = g} => f p.2.val)]
  exact ((Equiv.sigmaFiberEquiv (assigned (A := A) (J := J) (C := C) (k := k) (n := n))).sum_comp f).symm

def volumeWeight [DecidableEq J] (β t v : ℝ) (d : A → ℝ) (q : C → ℝ) (g : ℝ)
    (w : Chip.Quad (A ⊕ J) C) : ℝ :=
  volumes β t w *
    (wordWeight (Sum.elim d (fun _ => g)) (Sum.elim q (Sum.elim d (fun _ => g))) w *
    NativeGaussianWork.wickWeight v w)

/-- Given the estimate at each fixed vector of branch grades, the same
finite sum on the native fiber has the two factorial volumes and exactly
one Wick moment. The hypothesis concerns only the masked reindexing at
those fixed grades. -/
theorem native_total [DecidableEq J] (k n : ℕ) (β t v : ℝ) (d : A → ℝ) (q : C → ℝ) (g : ℝ)
    (fixed : ∀ z : Allocation k n,
      (∑' w : {w : Native A J C k n // assigned w = z}, volumeWeight β t v d q g w.val.val) ≤
       let h := ∑ a, d a
       let r := (∑ c, q c)+h
       let rates := [(2*β*h,2*β*g),(t*r,t*g),(β*h,β*g),(t*r,t*g)]
       ((rates.zip z.val).map (fun p => coeff p.1.1 p.2.1 * coeff p.1.2 p.2.2)).prod *
          Wick.moment (Fintype.card J*v) n) :
    (∑' w : Native A J C k n, volumeWeight β t v d q g w.val) ≤
      coeff (3*β*(∑ a, d a)+2*t*((∑ c, q c)+∑ a, d a)) k *
        coeff ((3*β+2*t)*g) n * Wick.moment (Fintype.card J*v) n := by
  rw [native_regroup k n]
  refine (sum_le_sum (fun z _ => fixed z)).trans_eq ?_
  let h := ∑ a, d a
  let r := (∑ c, q c)+h
  let rates := [(2*β*h,2*β*g),(t*r,t*g),(β*h,β*g),(t*r,t*g)]
  change (∑ z : Allocation k n,
     ((rates.zip z.val).map (fun p => coeff p.1.1 p.2.1 * coeff p.1.2 p.2.2)).prod *
       Wick.moment (Fintype.card J*v) n) = _
  rw [← sum_mul,sum_coe_sort (gradeVectors 4 (k,n))
    (fun g => ((rates.zip g).map (fun p => coeff p.1.1 p.2.1 * coeff p.1.2 p.2.2)).prod)]
  have conv := convolution rates k n
  change (∑ z ∈ gradeVectors 4 (k,n), _) = _ at conv
  rw [conv]
  simp only [rates,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  congr 3 <;> dsimp [h,r] <;> ring

/-- The four branch activities with checks only on the real branches. -/
def physicalRates (β t h r g : ℝ) : List (ℝ×ℝ) :=
  [(2*β*h,2*β*g),(t*r,t*g),(β*h,β*g),(t*r,t*g)]

def branchFactors (rates : List (ℝ×ℝ)) (z : List Grade) :=
  ((rates.zip z).map (fun p => coeff p.1.1 p.2.1 * coeff p.1.2 p.2.2)).prod

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Carry the actual per-history bound along the finite regrouping. Apart
from the pointwise sample inequality, only the fixed-allocation count is
needed. No estimated sum over all histories is an input. -/
theorem order_bound [DecidableEq J] (P : Chip I (A ⊕ J) C)
    (hd : P.driveFreeᴴ=P.driveFree) (phys : Bool) {β t B K v : ℝ}
    (hb : 0 ≤ β) (ht : 0 ≤ t) (hp : 0 < B) (hK : 0 ≤ K)
    (d : A → ℝ) (q : C → ℝ) (g : ℝ) (k n : ℕ)
    (positive : ∀ w : Chip.Quad (A ⊕ J) C, 0 ≤ wordWeight (Sum.elim d (fun _ => g))
      (Sum.elim q (Sum.elim d (fun _ => g))) w * NativeGaussianWork.wickWeight v w)
    (sampled : ∀ w a b c u, OrderedIntegrals.Ordered (2*β) a → OrderedIntegrals.Ordered t b →
      OrderedIntegrals.Ordered β c → OrderedIntegrals.Ordered t u →
      ‖sample P phys β t w a b c u‖ ≤ B*(K*(wordWeight (Sum.elim d (fun _ => g))
        (Sum.elim q (Sum.elim d (fun _ => g))) w * NativeGaussianWork.wickWeight v w)))
    (fixed : ∀ z : Allocation k n,
      (∑' w : {w : Native A J C k n // assigned w = z}, volumeWeight β t v d q g w.val.val) ≤
         branchFactors (physicalRates β t (∑ a, d a) ((∑ c, q c)+∑ a, d a) g) z.val *
           Wick.moment (Fintype.card J*v) n) :
    ‖(P.workExpansion hd phys β t hb ht).byOrder (Chip.workDegree ProtocolMoments.isField) B k n‖ ≤
      K*(coeff (3*β*(∑ a, d a)+2*t*((∑ c, q c)+∑ a, d a)) k *
        coeff ((3*β+2*t)*g) n * Wick.moment (Fintype.card J*v) n) := by
  have h := fiber_bound P hd phys hb ht hp ProtocolMoments.isField k n
    (fun w => K*(wordWeight (Sum.elim d (fun _ => g)) (Sum.elim q (Sum.elim d (fun _ => g))) w.val *
      NativeGaussianWork.wickWeight v w.val))
    (fun w => mul_nonneg hK (positive w.val)) (fun w => sampled w.val)
  have factor : (∑' w : Native A J C k n, volumes β t w.val *
      (K*(wordWeight (Sum.elim d (fun _ => g)) (Sum.elim q (Sum.elim d (fun _ => g))) w.val *
        NativeGaussianWork.wickWeight v w.val))) =
      K*∑' w : Native A J C k n, volumeWeight β t v d q g w.val := by
    rw [← tsum_mul_left]
    apply tsum_congr; intro w
    unfold volumeWeight; ring
  rw [factor] at h
  exact h.trans (mul_le_mul_of_nonneg_left (native_total k n β t v d q g fixed) hK)

/-- Pass from the native order sums to the manuscript's extensive
envelope, allowing the real-time observation to precede the scheduled end. -/
theorem extensive [DecidableEq J] (P : Chip I (A ⊕ J) C) (u : PhysicalMoments.Params)
    (hd : P.driveFreeᴴ=P.driveFree) (phys : Bool) {t B : ℝ}
    (hb : 0 ≤ u.β) (ht : 0 ≤ t) (hB : 0 < B) (hτ : t ≤ u.τ)
    (d : A → ℝ) (q : C → ℝ) (g : ℝ)
    (dpos : ∀ i, 0 ≤ d i) (qpos : ∀ i, 0 ≤ q i) (gpos : 0 ≤ g) (hv : 0 ≤ u.v₂)
    (labels : Fintype.card J=3*u.M)
    (scalars : 3*u.β*(∑ a, d a)+2*u.τ*((∑ c, q c)+∑ a, d a) ≤
      u.M*u.A*(u.L*u.ε+2*u.q*u.τ))
    (field : (3*u.β+2*u.τ)*g ≤ u.g*u.A*u.L)
    (positive : ∀ w : Chip.Quad (A ⊕ J) C, 0 ≤ wordWeight (Sum.elim d (fun _ => g))
      (Sum.elim q (Sum.elim d (fun _ => g))) w * NativeGaussianWork.wickWeight u.v₂ w)
    (sampled : ∀ w a b c z, OrderedIntegrals.Ordered (2*u.β) a → OrderedIntegrals.Ordered t b →
      OrderedIntegrals.Ordered u.β c → OrderedIntegrals.Ordered t z →
      ‖sample P phys u.β t w a b c z‖ ≤ B*((2:ℝ)^u.M*(wordWeight (Sum.elim d (fun _ => g))
        (Sum.elim q (Sum.elim d (fun _ => g))) w * NativeGaussianWork.wickWeight u.v₂ w)))
    (fixed : ∀ k n (z : Allocation k n),
      (∑' w : {w : Native A J C k n // assigned w = z}, volumeWeight u.β t u.v₂ d q g w.val.val) ≤
        branchFactors (physicalRates u.β t (∑ a, d a) ((∑ c, q c)+∑ a, d a) g) z.val *
         Wick.moment (Fintype.card J*u.v₂) n) :
    ∀ k n, ‖(P.workExpansion hd phys u.β t hb ht).byOrder (Chip.workDegree ProtocolMoments.isField) B k n‖ ≤
      (2:ℝ)^u.M*envelope u.M u.v₂ (u.M*u.A*(u.L*u.ε+2*u.q*u.τ)) (u.g*u.A*u.L) 0 k n := by
  intro k n
  have o := order_bound P hd phys hb ht hB (by positivity) d q g k n positive sampled (fixed k n)
  have hs : 0 ≤ ∑ a, d a := sum_nonneg fun i _ => dpos i
  have hq : 0 ≤ ∑ i, q i := sum_nonneg fun i _ => qpos i
  have sBound : 3*u.β*(∑ a, d a)+2*t*((∑ c, q c)+∑ a, d a) ≤
      u.M*u.A*(u.L*u.ε+2*u.q*u.τ) := calc
    _ ≤ 3*u.β*(∑ a, d a)+2*u.τ*((∑ c, q c)+∑ a, d a) := by gcongr
    _ ≤ _ := scalars
  have fBound : (3*u.β+2*t)*g ≤ u.g*u.A*u.L := calc
    _ ≤ (3*u.β+2*u.τ)*g := by gcongr
    _ ≤ _ := field
  have hm : 0 ≤ Wick.moment (Fintype.card J*u.v₂) n :=
    mixed_nonneg hv (mul_nonneg (Nat.cast_nonneg _) hv) 0 n
  rw [labels,Nat.cast_mul,Nat.cast_ofNat] at o hm
  refine o.trans ?_
  unfold envelope
  have coeff_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (k : ℕ) : coeff a k ≤ coeff b k :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ ha h k) (by positivity)
  have fpos : 0 ≤ coeff ((3*u.β+2*t)*g) n := by unfold coeff; positivity
  have spos : 0 ≤ coeff (u.M*u.A*(u.L*u.ε+2*u.q*u.τ)) k :=
    (show 0 ≤ coeff (3*u.β*(∑ a, d a)+2*t*((∑ c, q c)+∑ a, d a)) k by unfold coeff; positivity).trans
      (coeff_mono (by positivity) sBound k)
  have mult := mul_le_mul (coeff_mono (by positivity) sBound k)
    (coeff_mono (by positivity) fBound n) fpos spos
  simpa only [mul_assoc,PinnedWick.mixed] using
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mult hm)
      (pow_nonneg (by norm_num : 0 ≤ (2:ℝ)) u.M))

end
end MemoryProofs.NativeOrderTotals

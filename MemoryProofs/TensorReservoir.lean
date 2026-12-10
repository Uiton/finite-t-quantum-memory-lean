import MemoryProofs.OrderedReservoir
namespace MemoryProofs.TensorReservoir
open Filter Finset MeasureTheory MemoryProofs.WickLists MemoryProofs.Modes
open MemoryProofs.ReservoirSeries MemoryProofs.CutoffLimit MemoryProofs.GridBath
open MemoryProofs.PinnedWick MemoryProofs.ContourLimit MemoryProofs.NumberCutoff
open MemoryProofs.ThermalSpectrum MemoryProofs.SpectralQuadrature
open scoped Topology BigOperators
noncomputable section
variable {J A : Type*} [Fintype J] [DecidableEq J]

/-- Factor a Wick word into its interleaved independent reservoir subwords.
The statement applies to arbitrary kernels and preserves each subword's order. -/
theorem split_kernels (C : J → A → A → ℂ) (w : List (J × A)) :
    eval (independent C) w=∏ j, Wick.word (C j) (letters w j).length (fun i => ((letters w j).get i).2) := by
  rw [independent_product _ Prod.fst (fun a b h => by simp [independent,h])]
  apply prod_congr rfl; intro j _
  let u := letters w j
  have labels (i : Fin u.length) : (u.get i).1=j := of_decide_eq_true (List.mem_filter.mp (List.get_mem u i)).2
  change Wick.word _ u.length u.get=_
  have e := word_congr_on (independent C) (fun a b : J × A => C j a.2 b.2) u.length u.get
    (fun i k => by simp only [independent,labels i,labels k,if_true])
  exact e.trans (Wick.naturality (C j) Prod.snd _ _)

theorem const_word (v : ℝ) : ∀ n (w : Fin n → A), Wick.word (fun _ _ : A => (v:ℂ)) n w=(Wick.moment v n:ℂ)
  | 0,_ => by simp [Wick.word,Wick.moment]
  | 1,_ => by simp [Wick.word,Wick.moment]
  | n+2,w => by simp [Wick.word,Wick.moment,const_word v n,mul_assoc]

def listWord (pin : J × A) (p n : ℕ) (w : Fin n → J × A) := List.replicate p pin ++ List.ofFn w

theorem major_product (v : ℝ) (pin : J × A) (p n : ℕ) (w : Fin n → J × A) :
    (∏ j, Wick.moment v (letters (listWord pin p n w) j).length) =
      pinned (Wick.equalLabel v) pin.1 p n (Prod.fst ∘ w) := by
  let C := independent (fun (_ : J) (_ _ : A) => (v:ℂ))
  let z := listWord pin p n w
  let D := fun (a b : J) => (Wick.equalLabel v a b:ℂ)
  have c : C = fun a b => D a.1 b.1 := by
    funext a b; by_cases h : a.1=b.1 <;> simp [C,D,independent,Wick.equalLabel,h]
  have fac := split_kernels (fun (_ : J) (_ _ : A) => (v:ℂ)) z
  simp only [const_word,← Complex.ofReal_prod] at fac
  change eval C z=_ at fac
  rw [c] at fac
  have mapped : eval (fun (a b : J × A) => D a.1 b.1) z=eval D (z.map Prod.fst) := by
    have left := Wick.naturality D Prod.fst z.length z.get
    have right := eval_ofFn D (Prod.fst ∘ z.get)
    have mapEq : List.ofFn (Prod.fst ∘ z.get)=z.map Prod.fst := by rw [← List.map_ofFn,List.ofFn_get]
    rw [mapEq] at right; exact left.trans right.symm
  rw [mapped] at fac
  have mappedList : z.map Prod.fst=List.replicate p pin.1++List.ofFn (Prod.fst ∘ w) := by simp [z,listWord,List.map_ofFn]
  rw [mappedList,eval_pinned] at fac
  let Q : J → J → ℝ := Wick.equalLabel v
  have cast : ∀ l k (x : Fin k → J), pinned D pin.1 l k x = ((pinned Q pin.1 l k x:ℝ):ℂ) := by
    intro l; induction l using Nat.strong_induction_on with
    | h l ih =>
      intro k x
      cases l with
      | zero => exact real_word Q k x
      | succ l =>
        cases l with
        | zero => cases k <;> simp [pinned,D,Q,real_word]
        | succ l =>
          cases k <;> simp only [pinned,ih l (by omega),ih (l+1) (by omega),Complex.ofReal_sum,
            Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one,D,Q]
  rw [cast] at fac; exact Complex.ofReal_injective fac.symm

variable (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] (β : ℝ) (time : A → ℂ)
def mesh (m : ℕ) (j : J) (a b : A) := quadrature (μ j) β (time a-time b) m
def kernel (j : J) (a b : A) := covariance (μ j) β (time a-time b)
def rawTensor (m k : ℕ) (w : List (J × A)) :=
  ∏ j, sumRaw (boltz β m) (source (μ j) β m) k (letters w j).length (fun i => time ((letters w j).get i).2)
def normalizedTensor (m k : ℕ) (w : List (J × A)) :=
  ∏ j, traceWord (μ j) β m k (letters w j).length (fun i => time ((letters w j).get i).2)

omit [∀ j, IsFiniteMeasure (μ j)] in
theorem physical_normalization (hβ : 0<β) (m k : ℕ) (w : List (J × A)) :
    (∏ j, (1-boltz β m j)⁻¹/partition (boltz β m j) k)^(Fintype.card J) • rawTensor μ β time m k w =
      normalizedTensor μ β time m k w := by
  let R := ∏ j, (1-boltz β m j)⁻¹/partition (boltz β m j) k
  change (R^Fintype.card J) • (∏ j, _) = ∏ j, _
  rw [Complex.real_smul,Complex.ofReal_pow,show (R:ℂ)^Fintype.card J = ∏ _ : J,(R:ℂ) by simp,← prod_mul_distrib]
  apply prod_congr rfl; intro j _
  exact raw_grid_relation (μ j) β hβ m k _ _

theorem tensor_word_limit (hβ : 0<β) (m : ℕ) (w : List (J × A)) :
    Tendsto (fun k => rawTensor μ β time m k w) atTop (𝓝 (eval (independent (mesh μ β time m)) w)) := by
  rw [split_kernels]; apply tendsto_finset_prod; intro j _
  unfold mesh
  rw [Wick.naturality (fun a b => quadrature (μ j) β (a-b) m) time]
  exact raw_grid_limit (μ j) β hβ m _ _

def times (time : A → ℂ) (z : List (J × A)) (j : J) : Fin (letters z j).length → ℂ :=
  fun i => time ((letters z j).get i).2

theorem ordered_tensor_bound (hβ : 0<β) {v : ℝ} (hv : 0≤v) (m k : ℕ)
    (pin : J × A) (p n : ℕ) (w : Fin n → J × A)
    (cap : ∀ j (i l : Fin (letters (listWord pin p n w) j).length), i<l →
      (quadrature (μ j) β (((times time (listWord pin p n w) j i).re:ℂ)-
        ((times time (listWord pin p n w) j l).re:ℂ)) m).re≤v) :
    ‖rawTensor μ β time m k (listWord pin p n w)‖≤pinned (Wick.equalLabel v) pin.1 p n (Prod.fst ∘ w) := by
  rw [← major_product v pin p n w,rawTensor,norm_prod]
  apply prod_le_prod (fun _ _ => norm_nonneg _); intro j _
  have pos (j : ModesAt m) : 0<boltz β m j := Real.exp_pos _
  have lt (j : ModesAt m) : boltz β m j<1 := Real.exp_lt_one_iff.mpr (by have f := freq_pos m j; nlinarith)
  apply (sum_raw_bound _ pos lt ..).trans
  apply word_bound _ (fun _ _ => sum_nonneg (fun j _ => abs_pair_nonneg (pos j).le (lt j).le ..)) hv
  intro i l h; rw [abs_grid (μ j) β hβ]; exact cap j i l h

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (ν : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
variable (sites : (n : ℕ) → Ω n → Fin n → A) (spin : (n : ℕ) → Ω n → (Fin n → J) → ℂ)
def rawIntegrand (pin : J × A) (p m k n : ℕ) (t : Ω n) :=
  ∑ a, spin n t a * rawTensor μ β time m k (listWord pin p n (fun i => (a i,sites n t i)))
def rawOrder (pin : J × A) (p m k : ℕ) (x : ℝ) (n : ℕ) :=
  ((x^n/(n.factorial:ℝ):ℝ):ℂ)*∫ t, rawIntegrand μ β time sites spin pin p m k n t ∂ν n

def slots (pin : J × A) (p n : ℕ) (t : Ω n) (a : Fin n → J) :=
  listWord pin p n (fun i => (a i,sites n t i))

omit [DecidableEq J] in
private theorem total_limit (p : ℕ) {K v x : ℝ} (hx : 0≤x)
    (a : ℕ → (n : ℕ) → Ω n → ℂ) (b : (n : ℕ) → Ω n → ℂ)
    (conv : ∀ n t, Tendsto (fun k => a k n t) atTop (𝓝 (b n t)))
    (bound : ∀ k n t, ‖a k n t‖≤K*mixed v v (Fintype.card J*v) p n)
    (meas : ∀ k n, AEStronglyMeasurable (a k n) (ν n)) :
    Tendsto (fun k => ∑' n, ((x^n/(n.factorial:ℝ):ℝ):ℂ)*(∫ t, a k n t ∂ν n)) atTop
      (𝓝 (∑' n, ((x^n/(n.factorial:ℝ):ℝ):ℂ)*(∫ t, b n t ∂ν n))) := by
  apply tendsto_tsum_of_dominated_convergence ((pinned_sum v v (Fintype.card J*v) x p).mul_left K).summable
  · intro n; apply tendsto_const_nhds.mul
    apply tendsto_integral_of_dominated_convergence _ (fun k => meas k n) (integrable_const _)
      (fun k => ae_of_all _ (bound k n)) (ae_of_all _ (conv n))
  · apply Eventually.of_forall; intro k n
    have h := norm_integral_le_of_norm_le_const (μ := ν n) (ae_of_all _ (bound k n))
    simp only [measureReal_univ_eq_one,mul_one] at h
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)

def iterated (pin : J × A) (p : ℕ) (x : ℝ) : Prop :=
    (∀ m, Tendsto (fun k => (∏ j, (1-boltz β m j)⁻¹/partition (boltz β m j) k)^(Fintype.card J) •
      ∑' n, rawOrder μ β time ν sites spin pin p m k x n) atTop
       (𝓝 (∑' n, order ν sites spin (mesh μ β time m) pin p x n))) ∧
    Tendsto (fun m => ∑' n, order ν sites spin (mesh μ β time m) pin p x n) atTop
       (𝓝 (∑' n, order ν sites spin (kernel μ β time) pin p x n))

theorem ordered_bank (hβ : 0<β) {v K x : ℝ} (hv : 0≤v) (hk : 0≤K) (hx : 0≤x)
    (hs : ∀ n t w, ‖spin n t w‖≤K) (pin : J × A) (p : ℕ)
    (cap : ∀ m n t a j (i l : Fin (letters (slots sites pin p n t a) j).length), i<l →
      let u := times time (slots sites pin p n t a) j
      (quadrature (μ j) β (((u i).re:ℂ)-((u l).re:ℂ)) m).re≤v)
    (lim : ∀ n t a j (i l : Fin (letters (slots sites pin p n t a) j).length), i<l →
      let u := times time (slots sites pin p n t a) j
      Tendsto (quadrature (μ j) β (u i-u l)) atTop (𝓝 (covariance (μ j) β (u i-u l))))
    (mraw : ∀ m k n, AEStronglyMeasurable (rawIntegrand μ β time sites spin pin p m k n) (ν n))
    (mmesh : ∀ m n, AEStronglyMeasurable (fun t => integrand (mesh μ β time m) pin p n (sites n t) (spin n t)) (ν n)) :
    iterated μ β time ν sites spin pin p x := by
  have bound m k n t : ‖rawIntegrand μ β time sites spin pin p m k n t‖≤K*mixed v v (Fintype.card J*v) p n := by
    unfold rawIntegrand; apply (norm_sum_le _ _).trans
    rw [← PinnedWick.label_sum J pin.1 v,mul_sum]
    apply sum_le_sum; intro a _
    rw [norm_mul]; exact mul_le_mul (hs ..) (ordered_tensor_bound μ β time hβ hv m k pin p n _ (cap m n t a)) (norm_nonneg _) hk
  have conv m n t : Tendsto (fun k => rawIntegrand μ β time sites spin pin p m k n t) atTop
      (𝓝 (integrand (mesh μ β time m) pin p n (sites n t) (spin n t))) := by
    unfold rawIntegrand integrand; apply tendsto_finset_sum; intro w _
    apply tendsto_const_nhds.mul
    have h := tensor_word_limit μ β time hβ m (listWord pin p n (fun i => (w i,sites n t i)))
    rwa [listWord,eval_pinned] at h
  constructor
  · intro m
    have lt (j : ModesAt m) : boltz β m j<1 := Real.exp_lt_one_iff.mpr (by have f := freq_pos m j; nlinarith)
    have z := partition_ratio (boltz β m) (fun _ => Real.exp_pos _) lt (Fintype.card J)
    have t := total_limit (J := J) ν p hx _ _ (conv m) (bound m) (mraw m)
    simpa only [one_smul] using z.smul t
  · apply total_limit (J := J) ν p (v := v) (K := K) hx _ _ _ _ mmesh
    · intro n t; unfold integrand; apply tendsto_finset_sum; intro a _
      apply tendsto_const_nhds.mul
      let z := slots sites pin p n t a
      have split (C : J → A → A → ℂ) :
          pinned (independent C) pin p n (fun i => (a i,sites n t i)) =
          ∏ j, Wick.word (C j) (letters z j).length (fun i => ((letters z j).get i).2) :=
        (eval_pinned _ _ _ _ _).symm.trans (split_kernels C z)
      simp only [split]; apply tendsto_finset_prod; intro j _
      exact Wick.ordered_tendsto _ _ _ _ (lim n t a j)
    · intro m n t; exact le_of_tendsto (conv m n t).norm (Eventually.of_forall fun k => bound m k n t)

/-- Occupation and frequency limits of the complete pinned contour for an arbitrary
finite bank of independent continuum reservoirs at fixed volume and duration.
The occupation normalization appears once for each reservoir, regardless of order. -/
theorem continuum (hβ : 0<β) (D : ℝ) (hd : 0≤D) (strip : ∀ a b, -D≤(time a-time b).re ∧ (time a-time b).re≤D)
    (support : ∀ j, ∀ᵐ ω ∂μ j, 0<ω) (int : ∀ j, Integrable (fun ω => Real.exp (D*ω)) (μ j))
    {v K x : ℝ} (hv : 0≤v) (mass : ∀ j, (∫ ω, Real.exp (D*ω) ∂μ j)≤v)
    (hk : 0≤K) (hx : 0≤x) (hs : ∀ n t w, ‖spin n t w‖≤K) (pin : J × A) (p : ℕ)
    (mraw : ∀ m k n, AEStronglyMeasurable (rawIntegrand μ β time sites spin pin p m k n) (ν n))
    (mmesh : ∀ m n, AEStronglyMeasurable (fun t => integrand (mesh μ β time m) pin p n (sites n t) (spin n t)) (ν n)) :
    iterated μ β time ν sites spin pin p x := by
  apply ordered_bank μ β time ν sites spin hβ hv hk hx hs pin p _ _ mraw mmesh
  · intro m n t a j i l _
    have h := strip (((letters (slots sites pin p n t a) j).get i).2) (((letters (slots sites pin p n t a) j).get l).2)
    exact (Complex.re_le_norm _).trans ((mesh_reverse_bound (μ j) β D _ hd (by simpa [times] using h.1)
      (by simpa [times] using h.2) (support j) (int j) m).trans (mass j))
  · intro n t a j i l _
    exact quadrature_reverse (μ j) β D _ hd (strip _ _).1 (strip _ _).2 (support j) (int j)

/-- Arbitrarily many independent reservoirs on the forward thermal contour.
Finite thermal variance suffices; only pairs in their actual product order are tested. -/
theorem forward_continuum (hβ : 0<β) (support : ∀ j, ∀ᵐ ω ∂μ j, 0<ω)
    {v K x : ℝ} (hv : 0≤v) (mass : ∀ j, (μ j).real Set.univ≤v)
    (hk : 0≤K) (hx : 0≤x) (hs : ∀ n t w, ‖spin n t w‖≤K) (pin : J × A) (p : ℕ)
    (strip : ∀ n t a j (i l : Fin (letters (slots sites pin p n t a) j).length), i<l →
      let u := times time (slots sites pin p n t a) j
      0≤(u i-u l).re ∧ (u i-u l).re≤β)
    (mraw : ∀ m k n, AEStronglyMeasurable (rawIntegrand μ β time sites spin pin p m k n) (ν n))
    (mmesh : ∀ m n, AEStronglyMeasurable (fun t => integrand (mesh μ β time m) pin p n (sites n t) (spin n t)) (ν n)) :
    iterated μ β time ν sites spin pin p x := by
  apply ordered_bank μ β time ν sites spin hβ hv hk hx hs pin p _ _ mraw mmesh
  · intro m n t a j i l h; have ord := strip n t a j i l h
    exact (Complex.re_le_norm _).trans ((mesh_forward_bound (μ j) β _ (by simpa using ord.1)
      (by simpa using ord.2) m).trans (mass j))
  · intro n t a j i l h
    exact quadrature_forward (μ j) β _ (strip n t a j i l h).1 (strip n t a j i l h).2 (support j)

end
end MemoryProofs.TensorReservoir

import MemoryProofs.CSSBoundedStore

namespace MemoryProofs.BathRows
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.Dyson
open scoped Matrix.L2OpNorm Kronecker Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {S Ω : Type*} [Fintype S] [DecidableEq S] [DecidableEq Ω]

abbrev Family (S Ω : Type*) := (d : Finset Ω) → Mat (S × ↥d)

def entry (X : Family S Ω) (d : Finset Ω) (x y : Ω) (i j : S) :=
  if h : x ∈ d then if g : y ∈ d then X d (i,⟨x,h⟩) (j,⟨y,g⟩) else 0 else 0

/-- Each extended row is exactly independent of the finite box
once the box contains its finite neighbourhood, uniformly in time. -/
def Stable (X : ℝ → Family S Ω) :=
  ∀ x : Ω, ∃ k : Finset Ω, ∀ d, k ⊆ d → ∀ t y i j,
    entry (X t) d x y i j = entry (X t) k x y i j

omit [Fintype S] [DecidableEq S] in
theorem entry_of_mem (X : Family S Ω) (d : Finset Ω) {x y : Ω} (h : x ∈ d) (g : y ∈ d)
    (i j : S) : entry X d x y i j = X d (i,⟨x,h⟩) (j,⟨y,g⟩) := by simp [entry,h,g]

omit [Fintype S] [DecidableEq S] in
theorem Stable.add {X Y : ℝ → Family S Ω} (a : Stable X) (b : Stable Y) :
    Stable (fun t d => X t d + Y t d) := by
  intro x
  obtain ⟨l,hl⟩ := a x
  obtain ⟨r,hr⟩ := b x
  refine ⟨l ∪ r,fun d hd t y i j => ?_⟩
  have eq (e : Finset Ω) : entry (fun d => X t d + Y t d) e x y i j =
      entry (X t) e x y i j + entry (Y t) e x y i j := by
    unfold entry; split_ifs <;> simp
  rw [eq,eq,hl _ (union_subset_iff.mp hd).1,hr _ (union_subset_iff.mp hd).2,
    hl _ subset_union_left,hr _ subset_union_right]

omit [Fintype S] [DecidableEq S] in
theorem Stable.smul {X : ℝ → Family S Ω} (a : Stable X) (c : ℂ) :
    Stable (fun t d => c • X t d) := by
  intro x
  obtain ⟨k,h⟩ := a x
  refine ⟨k,fun d hd t y i j => ?_⟩
  have eq (e : Finset Ω) : entry (fun d => c • X t d) e x y i j =
      c * entry (X t) e x y i j := by unfold entry; split_ifs <;> simp
  rw [eq,eq,h d hd]

omit [DecidableEq S] in
theorem entry_mul (X Y : Family S Ω) (d : Finset Ω) (x y : Ω) (i j : S) :
    entry (fun e => X e * Y e) d x y i j =
      ∑ a : S, ∑ z ∈ d, entry X d x z i a * entry Y d z y a j := by
  by_cases h : x ∈ d
  · by_cases g : y ∈ d
    · rw [entry_of_mem _ _ h g,Matrix.mul_apply,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      rw [← Finset.sum_attach d (fun z => entry X d x z i a * entry Y d z y a j)]
      exact sum_congr rfl (fun z _ => by rw [entry_of_mem _ _ h z.property,entry_of_mem _ _ z.property g])
    · simp [entry,g]
  · simp [entry,h]

omit [DecidableEq S] in
theorem Stable.mul {X Y : ℝ → Family S Ω} (a : Stable X) (b : Stable Y) :
    Stable (fun t d => X t d * Y t d) := by
  intro x
  obtain ⟨l,hl⟩ := a x
  choose r hr using b
  let k := l ∪ l.biUnion r
  have sub : l ⊆ k := subset_union_left
  refine ⟨k,fun d hd t y i j => ?_⟩
  have rep (e : Finset Ω) (he : k ⊆ e) (p : S) :
      (∑ z ∈ e, entry (X t) e x z i p * entry (Y t) e z y p j) =
      ∑ z ∈ l, entry (X t) l x z i p * entry (Y t) (r z) z y p j := by
    rw [← sum_subset (sub.trans he) (f := fun z => entry (X t) e x z i p * entry (Y t) e z y p j)
      (by intro z _ hz; dsimp only; rw [hl e (sub.trans he)]; simp [entry,hz])]
    apply sum_congr rfl
    intro z hz
    have rs : r z ⊆ k := (subset_biUnion_of_mem r hz).trans subset_union_right
    rw [hl e (sub.trans he),hr z e (rs.trans he)]
  rw [entry_mul,entry_mul]
  exact sum_congr rfl fun p _ => (rep d hd p).trans (rep k (Subset.refl _) p).symm

omit [Fintype S] in
theorem stable_one : Stable (fun _ _ => 1 : ℝ → Family S Ω) := by
  intro x
  refine ⟨{x},fun d hd t y i j => ?_⟩
  have h := singleton_subset_iff.mp hd
  by_cases g : y=x
  · subst y; simp [entry,h,Matrix.one_apply]
  · by_cases z : y ∈ d <;> simp [entry,h,z,g,Matrix.one_apply,Ne.symm g]

omit [Fintype S] [DecidableEq S] in
theorem stable_sum {L : Type*} (s : Finset L) (X : L → ℝ → Family S Ω)
    (h : ∀ l, Stable (X l)) : Stable (fun t d => ∑ l ∈ s, X l t d) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x; exact ⟨∅,by intros; simp [entry]⟩
  | @insert l s hl ih => simp only [sum_insert hl]; exact (h l).add ih


local instance matReal {I : Type*} [Fintype I] [DecidableEq I] :
    NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

theorem Stable.integrate {X : ℝ → Family S Ω} (a : Stable X)
    (cont : ∀ d, Continuous (fun t => X t d)) :
    Stable (fun t d => ∫ s in (0:ℝ)..t, X s d) := by
  intro x
  obtain ⟨k,h⟩ := a x
  refine ⟨k,fun d hd t y i j => ?_⟩
  have eq (e : Finset Ω) :
      entry (fun d => ∫ s in (0:ℝ)..t, X s d) e x y i j =
      ∫ s in (0:ℝ)..t, entry (X s) e x y i j := by
    by_cases hx : x ∈ e
    · by_cases hy : y ∈ e
      · simp only [entry_of_mem _ _ hx hy]
        let f : Mat (S × ↥e) →ₗ[ℝ] ℂ :=
          ⟨⟨fun M => M (i,⟨x,hx⟩) (j,⟨y,hy⟩),fun _ _ => rfl⟩,fun _ _ => rfl⟩
        exact (f.toContinuousLinearMap.intervalIntegral_comp_comm ((cont e).intervalIntegrable 0 t)).symm
      · simp [entry,hy]
    · simp [entry,hx]
  rw [eq,eq]
  exact intervalIntegral.integral_congr (fun s _ => h _ hd s y i j)

theorem Stable.iterate {X : ℝ → Family S Ω} (a : Stable X)
    (cont : ∀ d, Continuous (fun t => X t d)) (n : ℕ) :
    Stable (fun t d => iter (fun s => X s d) (fun _ => 1) n t) := by
  induction n with
  | zero => exact stable_one
  | succ n ih =>
    exact (a.mul ih).integrate
      (fun d => (cont d).mul (continuous_iter (cont d) continuous_const n))

/-- Uniform approximation by families with eventually fixed rows.
The operator norms are independent of the size of the energy box. -/
def Regular (X : Family S Ω) :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ d, ‖X d‖ ≤ C) ∧
  ∀ ε : ℝ, 0 < ε → ∃ A : Family S Ω, Stable (fun _ => A) ∧ ∀ d, ‖X d - A d‖ ≤ ε

theorem Regular.mul {X Y : Family S Ω} (a : Regular X) (b : Regular Y) :
    Regular (fun d => X d * Y d) := by
  obtain ⟨M,mp,mx⟩ := a.1
  obtain ⟨N,np,ny⟩ := b.1
  refine ⟨⟨M*N,by positivity,fun d => (Matrix.l2_opNorm_mul ..).trans
    (mul_le_mul (mx d) (ny d) (norm_nonneg _) mp)⟩,?_⟩
  intro ε he
  let δ := min 1 (ε/(M+N+1))
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨A,sa,ax⟩ := a.2 δ dp
  obtain ⟨B,sb,by'⟩ := b.2 δ dp
  refine ⟨_,sa.mul sb,fun d => ?_⟩
  have na : ‖A d‖ ≤ M+1 := by
    have u := norm_sub_le (X d) (X d-A d)
    rw [sub_sub_cancel] at u
    exact u.trans (add_le_add (mx d) ((ax d).trans (min_le_left ..)))
  have eps := (le_div_iff₀ (by positivity : 0 < M+N+1)).mp
    (show δ ≤ ε/(M+N+1) from min_le_right ..)
  dsimp only
  rw [show X d * Y d - A d * B d = (X d-A d)*Y d+A d*(Y d-B d) by noncomm_ring]
  refine (norm_add_le ..).trans ((add_le_add
    ((Matrix.l2_opNorm_mul ..).trans (mul_le_mul (ax d) (ny d) (norm_nonneg _) dp.le))
    ((Matrix.l2_opNorm_mul ..).trans (mul_le_mul na (by' d) (norm_nonneg _) (by positivity)))).trans ?_)
  linarith only [eps]

theorem entry_bound (X : Family S Ω) (d : Finset Ω) (x y : Ω) (i j : S) :
    ‖entry X d x y i j‖ ≤ ‖X d‖ := by
  unfold entry; split_ifs
  · exact OrderedVolume.entry_le_norm _ _ _
  all_goals simp

theorem Regular.limit {X : Family S Ω} (a : Regular X) (x y : Ω) (i j : S) :
    ∃ z : ℂ, Tendsto (fun d => entry X d x y i j) atTop (𝓝 z) := by
  apply cauchy_iff_exists_le_nhds.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,fun ε he => ?_⟩
  obtain ⟨A,sa,ax⟩ := a.2 (ε/3) (by positivity)
  obtain ⟨k,h⟩ := sa x
  refine ⟨(fun d => entry X d x y i j) '' Set.Ici k, Filter.image_mem_map (eventually_ge_atTop k),?_⟩
  have near (d : Finset Ω) (hd : k ⊆ d) :
      dist (entry X d x y i j) (entry A k x y i j) ≤ ε/3 := by
    rw [dist_eq_norm,← h d hd 0]
    have eq : entry X d x y i j - entry A d x y i j =
        entry (fun e => X e - A e) d x y i j := by unfold entry; split_ifs <;> simp
    rw [eq]
    exact (entry_bound _ _ _ _ _ _).trans (ax d)
  rintro _ ⟨d,hd,rfl⟩ _ ⟨e,he',rfl⟩
  exact (dist_triangle_right _ _ _).trans_lt ((add_le_add (near d hd) (near e he')).trans_lt (by linarith))

end
end MemoryProofs.BathRows

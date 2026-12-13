import MemoryProofs.NativeMaskReindex

namespace MemoryProofs.NativeContourWeight
open Finset MemoryProofs.NativeMaskReindex MemoryProofs.NativeOrderTotals
open MemoryProofs.NativeGaussianWork MemoryProofs.NativeWorkSum
open MemoryProofs.LabelledDyson MemoryProofs.MomentEstimates
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {A C J : Type*}

/-- Read all four branches in the physical contour order. -/
def paddedFieldWord {a b c d : Grade} (f : PaddedQuad A C J a b c d) : List J :=
  (List.ofFn f.1.1.1.val).filterMap heatLabel ++
    ((List.ofFn f.1.1.2.val).filterMap heatLabel).reverse ++
    (List.ofFn f.1.2.val).filterMap heatLabel ++
    (List.ofFn f.2.val).filterMap heatLabel

private theorem heat_fields {m : ℕ} (f : Fin m → A ⊕ J) :
    (List.ofFn (heatTag (C := C) f)).filterMap heatLabel = (List.ofFn f).filterMap heatLabel := by
  rw [show List.ofFn (heatTag (C := C) f) = (List.ofFn f).map heatEmbed by simp [List.ofFn_eq_map,heatTag,List.map_map]]
  rw [List.filterMap_map]
  congr 1
  funext l
  cases l <;> rfl

private theorem pulse_fields {m : ℕ} (f : Fin m → C ⊕ (A ⊕ J)) :
    (List.ofFn (realTag f)).filterMap heatLabel = (List.ofFn f).filterMap realLabel := by
  rw [show List.ofFn (realTag f) = (List.ofFn f).map realEmbed by simp [List.ofFn_eq_map,realTag,List.map_map]]
  rw [List.filterMap_map]
  congr 1
  funext l
  rcases l with q|(a|j) <;> rfl

theorem field_word {a b c d : Grade} (w : NativeAllocation A J C a b c d) :
    paddedFieldWord (paddedLabels (nativeQuad A J C a b c d w)) = fieldWord w.val := by
  let e := nativeQuad A J C a b c d
  obtain ⟨f,rfl⟩ := e.symm.surjective w
  rw [quad_preserved]
  change paddedFieldWord (paddedLabels (e (e.symm f))) = _
  rw [e.apply_symm_apply]
  simp only [paddedFieldWord,paddedLabels,realFixed,Equiv.coe_fn_mk,fieldWord,heat_fields,pulse_fields]

private theorem heat_rate (δ : A → ℝ) (g : ℝ) (l : A ⊕ J) :
    heatRate (C := C) δ g (heatEmbed l) = Sum.elim δ (fun _ => g) l := by
  cases l <;> rfl

private theorem pulse_rate (δ : A → ℝ) (q : C → ℝ) (g : ℝ) (l : C ⊕ (A ⊕ J)) :
    pulseRate δ q g (realEmbed l) = Sum.elim q (Sum.elim δ (fun _ => g)) l := by
  rcases l with c|(a|j) <;> rfl

theorem rate_weight {a b c d : Grade} (δ : A → ℝ) (q : C → ℝ) (g : ℝ)
    (w : NativeAllocation A J C a b c d) :
    paddedWeight δ q g (paddedLabels (nativeQuad A J C a b c d w)) =
      wordWeight (Sum.elim δ (fun _ => g)) (Sum.elim q (Sum.elim δ (fun _ => g))) w.val := by
  let e := nativeQuad A J C a b c d
  obtain ⟨f,rfl⟩ := e.symm.surjective w
  rw [quad_preserved]
  change paddedWeight δ q g (paddedLabels (e (e.symm f))) = _
  rw [e.apply_symm_apply]
  simp only [paddedWeight,paddedLabels,realFixed,Equiv.coe_fn_mk,wordWeight,weights,
    heatTag,realTag,Function.comp_apply,heat_rate,pulse_rate]

/-- The native four-branch majorant can be summed on the common alphabet
without changing a field label or the reversed real-time branch. -/
theorem physical_padding [Fintype A] [Fintype C] [Fintype J] [DecidableEq J]
    (a b c d : Grade) (δ : A → ℝ) (q : C → ℝ) (g v : ℝ) :
    (∑' w : NativeAllocation A J C a b c d,
      wordWeight (Sum.elim δ (fun _ => g)) (Sum.elim q (Sum.elim δ (fun _ => g))) w.val *
        wickWeight v w.val) =
    ∑ f : PaddedQuad A C J a b c d, paddedWeight δ q g f *
      Wick.word (Wick.equalLabel v) (paddedFieldWord f).length (paddedFieldWord f).get := by
  rw [← quad_padding_sum a b c d δ q g
      (fun f => Wick.word (Wick.equalLabel v) (paddedFieldWord f).length (paddedFieldWord f).get)]
  apply tsum_congr
  intro w
  dsimp only
  rw [rate_weight,field_word]
  rfl

section Order

variable (a b c d : Grade)

def gradeAt : Fin 4 → Grade := ![a,b,c,d]

abbrev scalarAt (i : Fin 4) := (gradeAt a b c d i).1
abbrev fieldAt (i : Fin 4) := (gradeAt a b c d i).2
abbrev lenAt (i : Fin 4) := scalarAt a b c d i + fieldAt a b c d i
abbrev RouteSlot := Σ i : Fin 4, Fin (lenAt a b c d i)

def quadWords : PaddedQuad A C J a b c d ≃
    DegreeWords (C ⊕ A) J (lenAt a b c d) (fieldAt a b c d) where
  toFun w := Fin.cases w.1.1.1 (Fin.cases w.1.1.2 (Fin.cases w.1.2 (Fin.cases w.2 (fun i => (i.elim0 : False).elim))))
  invFun w := (((w 0,w 1),w 2),w 3)
  left_inv := by intro w; rfl
  right_inv := by
    intro w
    funext i
    fin_cases i <;> rfl

def branchSlots (i : Fin 4) : List (RouteSlot a b c d) :=
  List.ofFn fun s : Fin (lenAt a b c d i) => ⟨i,s⟩

def contourRoute : List (RouteSlot a b c d) :=
  branchSlots a b c d 0 ++ (branchSlots a b c d 1).reverse ++
    branchSlots a b c d 2 ++ branchSlots a b c d 3

private theorem contour_all (i : RouteSlot a b c d) : i ∈ contourRoute a b c d := by
  obtain ⟨b',s⟩ := i
  fin_cases b' <;> simp [contourRoute,branchSlots,List.mem_ofFn]

private theorem contour_nodup : (contourRoute a b c d).Nodup := by
  simp [contourRoute,branchSlots,List.nodup_append,List.nodup_ofFn,List.disjoint_left,List.mem_ofFn,
    Function.Injective,Sigma.mk.inj_iff,Fin.reduceFinMk]

def contourOrder (m : Masks (lenAt a b c d) (fieldAt a b c d)) :
    Fin (∑ i, fieldAt a b c d i) ≃
      (↑(NativeWickCount.jointMask (lenAt a b c d) fun i => (m i).val) : Type _) := by
  classical
  let T := NativeWickCount.jointMask (lenAt a b c d) fun i => (m i).val
  let e := traceOrder (contourRoute a b c d) T (contour_nodup a b c d) (contour_all a b c d)
  have h := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_coe,NativeWickCount.field_card] at h
  simp only [Finset.mem_powersetCard.mp (m _).property |>.2] at h
  exact (finCongr h.symm).trans e

theorem contour_reads (f : PaddedQuad A C J a b c d) :
    (contourRoute a b c d).filterMap
       (fun i => heatLabel (((quadWords a b c d) f i.1).val i.2)) = paddedFieldWord f := by
  simp only [contourRoute,branchSlots,List.filterMap_append,List.filterMap_reverse,List.ofFn_eq_map,
    List.filterMap_map,Function.comp_def,paddedFieldWord]
  rfl

def scalarRates (δ : A → ℝ) (q : C → ℝ) : Fin 4 → (C ⊕ A) → ℝ :=
  ![Sum.elim (fun _ => 0) δ,Sum.elim q δ,Sum.elim (fun _ => 0) δ,Sum.elim q δ]

theorem padded_product (δ : A → ℝ) (q : C → ℝ) (g : ℝ) (f : PaddedQuad A C J a b c d) :
    paddedWeight δ q g f =
      ∏ i : RouteSlot a b c d,
        (((quadWords a b c d) f i.1).val i.2).elim (scalarRates δ q i.1) (fun _ => g) := by
  rw [Fintype.prod_sigma,Fin.prod_univ_four]
  rfl

private theorem wick_reindex {n m : ℕ} (h : n=m) (v : ℝ) (f : Fin m → J) [DecidableEq J] :
    Wick.word (Wick.equalLabel v) m f = Wick.word (Wick.equalLabel v) n (f ∘ finCongr h) := by
  subst m
  rfl

private theorem wick_ofFn (v : ℝ) {n : ℕ} (f : Fin n → J) [DecidableEq J] :
    Wick.word (Wick.equalLabel v) (List.ofFn f).length (List.ofFn f).get = Wick.word (Wick.equalLabel v) n f := by
  rw [wick_reindex List.length_ofFn.symm]
  congr 1
  funext i
  simp [List.get_eq_getElem]

theorem padded_wick [DecidableEq J] (v : ℝ) (f : PaddedQuad A C J a b c d) :
    let p := assignMasks (C ⊕ A) J (lenAt a b c d) (fieldAt a b c d) (quadWords a b c d f)
    Wick.word (Wick.equalLabel v) (paddedFieldWord f).length (paddedFieldWord f).get =
      Wick.word (Wick.equalLabel v) (∑ b', fieldAt a b c d b')
        (fun j => ((NativeWickCount.parts _).symm p.2).2 (contourOrder a b c d p.1 j)) := by
  dsimp only
  let p := assignMasks (C ⊕ A) J (lenAt a b c d) (fieldAt a b c d) (quadWords a b c d f)
  have h := read_fields (contourRoute a b c d) _ p.2 (contour_nodup a b c d) (contour_all a b c d)
  have htag : (fun i => heatLabel (p.2.val i)) =
      fun i => heatLabel (((quadWords a b c d) f i.1).val i.2) := by
    funext i
    exact congrArg heatLabel (slots_preserved (C ⊕ A) J (lenAt a b c d) (fieldAt a b c d) (quadWords a b c d f) i)
  rw [htag,contour_reads] at h
  rw [h,wick_ofFn]
  exact wick_reindex _ _ _

theorem padded_scalar_split (δ : A → ℝ) (q : C → ℝ) (g : ℝ) (f : PaddedQuad A C J a b c d) :
    let p := assignMasks (C ⊕ A) J (lenAt a b c d) (fieldAt a b c d) (quadWords a b c d f)
    let T := NativeWickCount.jointMask (lenAt a b c d) fun i => (p.1 i).val
    paddedWeight δ q g f =
      (∏ i : (↑(Tᶜ) : Type _), scalarRates δ q i.val.1 (((NativeWickCount.parts T).symm p.2).1 i)) *
       (∏ i, g^(fieldAt a b c d i)) := by
  classical
  dsimp only
  let p := assignMasks (C ⊕ A) J (lenAt a b c d) (fieldAt a b c d) (quadWords a b c d f)
  let T := NativeWickCount.jointMask (lenAt a b c d) fun i => (p.1 i).val
  let R (i : RouteSlot a b c d) := (p.2.val i).elim (scalarRates δ q i.1) (fun _ => g)
  have factor : (∏ i : RouteSlot a b c d, R i) =
      (∏ i ∈ Tᶜ, R i)*(∏ i ∈ T, R i) := by
    have h := prod_filter_not_mul_prod_filter (univ : Finset (RouteSlot a b c d)) (fun i => i ∈ T) R
    have h₀ : (univ : Finset (RouteSlot a b c d)).filter (fun i => i ∉ T) = Tᶜ := by ext i; simp
    have h₁ : (univ : Finset (RouteSlot a b c d)).filter (fun i => i ∈ T) = T := by ext i; simp
    rw [h₀,h₁] at h
    exact h.symm
  rw [padded_product]
  have point (i : RouteSlot a b c d) :
      (((quadWords a b c d) f i.1).val i.2).elim (scalarRates δ q i.1) (fun _ => g) = R i := by
    unfold R
    rw [slots_preserved]
  simp only [point,factor]
  rw [← prod_coe_sort (s := Tᶜ) (f := R),← prod_coe_sort (s := T) (f := R)]
  congr 1
  · apply prod_congr rfl
    intro i _
    change R i.val = scalarRates δ q i.val.1 (((NativeWickCount.parts T).symm p.2).1 i)
    simp only [R,NativeWickCount.scalar_at T p.2 i,Sum.elim_inl]
  · have h (i : T) : R i = g := by simp [R,NativeWickCount.field_at T p.2 i]
    simp only [h,prod_const,card_univ,Fintype.card_coe]
    rw [NativeWickCount.field_card,prod_pow_eq_pow_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    exact (mem_powersetCard.mp (p.1 i).property).2

/-- Sum the actual, unpadded, four-branch weight with a factorial for
each branch. The order is generated by the native contour itinerary. -/
theorem physical_wick_total [Fintype A] [Fintype C] [Fintype J] [DecidableEq J]
    (δ : A → ℝ) (q : C → ℝ) (g v : ℝ) :
    (∑' w : NativeAllocation A J C a b c d,
        (wordWeight (Sum.elim δ (fun _ => g)) (Sum.elim q (Sum.elim δ (fun _ => g))) w.val *
          wickWeight v w.val) *
            (∏ i, (1:ℝ)/((lenAt a b c d i).factorial:ℝ))) =
      (∏ i, coeff (∑ z, scalarRates δ q i z) (scalarAt a b c d i) *
         coeff g (fieldAt a b c d i)) *
         Wick.moment (Fintype.card J*v) (∑ i, fieldAt a b c d i) := by
  classical
  let n := fieldAt a b c d
  let len := lenAt a b c d
  let G (f : DegreeWords (C ⊕ A) J len n) :=
    let p := assignMasks (C ⊕ A) J len n f
    let T := NativeWickCount.jointMask len fun i => (p.1 i).val
    (∏ i : (↑(Tᶜ) : Type _), scalarRates δ q i.val.1 (((NativeWickCount.parts T).symm p.2).1 i)) *
      Wick.word (Wick.equalLabel v) (∑ i, n i)
        (fun j => ((NativeWickCount.parts T).symm p.2).2 (contourOrder a b c d p.1 j)) *
      (∏ i, g^(n i)/((len i).factorial:ℝ))
  rw [tsum_mul_right,physical_padding,sum_mul]
  calc
    _ = ∑ f : PaddedQuad A C J a b c d, G (quadWords a b c d f) := by
      apply sum_congr rfl
      intro f _
      rw [padded_scalar_split,padded_wick]
      dsimp only [G,n,len]
      have hprod : ((∏ i, g^(fieldAt a b c d i)) * (∏ i, (1:ℝ)/((lenAt a b c d i).factorial:ℝ))) =
          (∏ i, g^(fieldAt a b c d i)/((lenAt a b c d i).factorial:ℝ)) := by
        rw [← prod_mul_distrib]
        simp only [mul_one_div]
      rw [← hprod]
      ring
    _ = ∑ f, G f := (quadWords a b c d).sum_comp G
    _ = _ := fixed_order_sum (scalarAt a b c d) n (scalarRates δ q) (fun _ => g) v (contourOrder a b c d)

def durationAt (β t : ℝ) : Fin 4 → ℝ := ![2*β,t,β,t]

theorem allocation_volume [Fintype A] [Fintype C] [Fintype J] [DecidableEq J]
    (β t v : ℝ) (δ : A → ℝ) (q : C → ℝ) (g : ℝ) :
    (∑' w : NativeAllocation A J C a b c d, volumeWeight β t v δ q g w.val) =
      (∏ i, coeff (durationAt β t i*(∑ z, scalarRates δ q i z)) (scalarAt a b c d i) *
            coeff (durationAt β t i*g) (fieldAt a b c d i)) *
        Wick.moment (Fintype.card J*v) (∑ i, fieldAt a b c d i) := by
  let timeProd := ∏ i, (durationAt β t i)^(lenAt a b c d i)
  let facProd := ∏ i, (1:ℝ)/((lenAt a b c d i).factorial:ℝ)
  have vol (w : NativeAllocation A J C a b c d) : volumes β t w.val = timeProd*facProd := by
    let e := nativeQuad A J C a b c d
    obtain ⟨f,rfl⟩ := e.symm.surjective w
    rw [quad_preserved]
    dsimp only [timeProd,facProd]
    rw [←prod_mul_distrib,Fin.prod_univ_four]
    simp only [mul_one_div]
    rfl
  have point (w : NativeAllocation A J C a b c d) : volumeWeight β t v δ q g w.val =
      timeProd*((wordWeight (Sum.elim δ (fun _ => g)) (Sum.elim q (Sum.elim δ (fun _ => g))) w.val *
        wickWeight v w.val)*facProd) := by
    rw [volumeWeight,vol]
    ring
  simp_rw [point]
  rw [tsum_mul_left,physical_wick_total,←mul_assoc]
  congr 1
  dsimp only [timeProd]
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [coeff,mul_pow,lenAt,pow_add]
  ring

end Order

private def allocationEquiv (k n : ℕ) (a b c d : Grade)
    (z : Allocation k n) (hz : z.val = [a,b,c,d]) :
    {w : Native A J C k n // assigned w = z} ≃ NativeAllocation A J C a b c d where
  toFun w := ⟨w.val.val,(congrArg Subtype.val w.property).trans hz⟩
  invFun w := by
    have grade : (branchGrades w.val).sum = (k,n) := by
      rw [w.property,←hz]
      exact (mem_vectors.mp z.property).2
    exact ⟨⟨w.val,(branch_total w.val).symm.trans grade⟩,
      Subtype.ext (w.property.trans hz.symm)⟩
  left_inv := by intro w; rfl
  right_inv := by intro w; rfl

/-- The native grade fiber satisfies the fixed-allocation hypothesis of
the extensive pulse estimate, with its original simplex volumes. -/
theorem fixed_fiber [Fintype A] [Fintype C] [Fintype J] [DecidableEq J]
    (k n : ℕ) (β t v : ℝ) (δ : A → ℝ) (q : C → ℝ) (g : ℝ) (z : Allocation k n) :
    (∑' w : {w : Native A J C k n // assigned w = z}, volumeWeight β t v δ q g w.val.val) =
      branchFactors (physicalRates β t (∑ a, δ a) ((∑ c, q c)+∑ a, δ a) g) z.val *
        Wick.moment (Fintype.card J*v) n := by
  have h := mem_vectors.mp z.property
  obtain ⟨l,hl⟩ := z
  change l.length = 4 ∧ l.sum = (k,n) at h
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,l⟩⟩⟩⟩⟩
  all_goals try (simp at h; done)
  let z' : Allocation k n := ⟨[a,b,c,d],hl⟩
  change (∑' w : {w : Native A J C k n // assigned w = z'}, _) = _
  let e := allocationEquiv (A := A) (J := J) (C := C) k n a b c d z' rfl
  have reindex := e.tsum_eq (fun w => volumeWeight β t v δ q g w.val)
  change (∑' w : {w : Native A J C k n // assigned w = z'}, volumeWeight β t v δ q g w.val.val) = _ at reindex
  rw [reindex,allocation_volume]
  have fields : (∑ i, fieldAt a b c d i) = n := by
    have eq := congrArg Prod.snd h.2
    simpa [Fin.sum_univ_four,fieldAt,gradeAt,List.sum_cons,add_assoc] using eq
  rw [fields,Fin.prod_univ_four]
  simp [scalarAt,fieldAt,gradeAt,durationAt,scalarRates,Fintype.sum_sum_type,branchFactors,physicalRates,mul_assoc]


open Matrix MemoryProofs.Thermal MemoryProofs.DrivenContour
open scoped Matrix.L2OpNorm

/-- The sampled physical inequality suffices for the extensive Gaussian
order envelope. There is no separate input for enumerating branch fibers. -/
theorem extensive_from_samples [Fintype A] [Fintype C] [Fintype J] [DecidableEq J]
    {I : Type*} [Fintype I] [DecidableEq I] (P : Chip I (A ⊕ J) C) (u : PhysicalMoments.Params)
    (hd : P.driveFreeᴴ=P.driveFree) (phys : Bool) {t B : ℝ}
    (hb : 0 ≤ u.β) (ht : 0 ≤ t) (hB : 0 < B) (hτ : t ≤ u.τ)
    (δ : A → ℝ) (q : C → ℝ) (g : ℝ)
    (dpos : ∀ i, 0 ≤ δ i) (qpos : ∀ i, 0 ≤ q i) (gpos : 0 ≤ g) (hv : 0 ≤ u.v₂)
    (labels : Fintype.card J=3*u.M)
    (scalars : 3*u.β*(∑ a, δ a)+2*u.τ*((∑ c, q c)+∑ a, δ a) ≤
      u.M*u.A*(u.L*u.ε+2*u.q*u.τ))
    (field : (3*u.β+2*u.τ)*g ≤ u.g*u.A*u.L)
    (positive : ∀ w : Chip.Quad (A ⊕ J) C, 0 ≤ wordWeight (Sum.elim δ (fun _ => g))
      (Sum.elim q (Sum.elim δ (fun _ => g))) w * wickWeight u.v₂ w)
    (sampled : ∀ w a b c z, OrderedIntegrals.Ordered (2*u.β) a → OrderedIntegrals.Ordered t b →
      OrderedIntegrals.Ordered u.β c → OrderedIntegrals.Ordered t z →
      ‖sample P phys u.β t w a b c z‖ ≤ B*((2:ℝ)^u.M*(wordWeight (Sum.elim δ (fun _ => g))
        (Sum.elim q (Sum.elim δ (fun _ => g))) w * wickWeight u.v₂ w))) :
    ∀ k n, ‖(P.workExpansion hd phys u.β t hb ht).byOrder (Chip.workDegree ProtocolMoments.isField) B k n‖ ≤
      (2:ℝ)^u.M*envelope u.M u.v₂ (u.M*u.A*(u.L*u.ε+2*u.q*u.τ)) (u.g*u.A*u.L) 0 k n :=
  NativeOrderTotals.extensive P u hd phys hb ht hB hτ δ q g dpos qpos gpos hv labels scalars field positive sampled
    (fun k n z => (fixed_fiber k n u.β t u.v₂ δ q g z).le)

end
end MemoryProofs.NativeContourWeight

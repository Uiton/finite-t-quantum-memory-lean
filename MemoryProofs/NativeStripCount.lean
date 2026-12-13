import MemoryProofs.NativeStripSamples
import MemoryProofs.NativeMaskReindex

namespace MemoryProofs.NativeStripCount
open Finset MemoryProofs.NativeStripSamples MemoryProofs.ProtocolMoments
open MemoryProofs.MomentEstimates MemoryProofs.LabelledDyson
open MemoryProofs.NativeWickCount
open MemoryProofs.NativeGaussianWork (heatLabel traceOrder read_fields itinerary)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1700000

variable {A F : Type*} [Fintype A] [Fintype F] [DecidableEq F]

abbrev ShortWord (A F : Type*) (k n : ℕ) :=
  {w : Fin (k+n) → A ⊕ F // (univ.filter (fun i => isField (w i)=true)).card=n}

private def joinLabels {m n : ℕ} :
    ((Fin m → F) × (Fin n → F)) ≃ (Fin (m+n) → F) :=
  (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) F).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl F))

omit [Fintype F] [DecidableEq F] in
private theorem joined_list {m n : ℕ} (a : Fin m → F) (b : Fin n → F) :
    List.ofFn (joinLabels (a,b))=List.ofFn a++List.ofFn b := by
  rw [List.ofFn_add]
  congr 1 <;> apply congrArg List.ofFn <;> funext i
  · show Sum.elim a b (finSumFinEquiv.symm (Fin.castAdd n i))=_
    rw [finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl]
  · show Sum.elim a b (finSumFinEquiv.symm (Fin.natAdd m i))=_
    rw [finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr]

omit [Fintype F] in
private theorem pinned_list {n : ℕ} (v : ℝ) (j : F) (p : ℕ)
    (a : Fin n → F) :
    PinnedWick.pinned (Wick.equalLabel v) j p (List.ofFn a).length (List.ofFn a).get =
      PinnedWick.pinned (Wick.equalLabel v) j p n a := by
  have transport {m n : ℕ} (h : m=n) (x : Fin m → F) (y : Fin n → F)
      (eq : ∀ i, x i=y (Fin.cast h i)) :
      PinnedWick.pinned (Wick.equalLabel v) j p m x= PinnedWick.pinned (Wick.equalLabel v) j p n y := by
    subst n
    exact congrArg _ (funext eq)
  exact transport List.length_ofFn _ _ (by intro i; simp [List.get_eq_getElem]; rfl)

/-- Sum the actual pinned Wick word with the long labels first and short
field labels left in their original mask order, at one branch allocation. -/
theorem fixed_allocation_labels (k nLong nShort : ℕ) (v : ℝ) (j : F) (p : ℕ) :
    (∑ f : ShortWord A F k nShort, ∑ a : Fin nLong → F,
      pinnedWeight v j p (⟨nLong,a⟩,⟨k+nShort,f.val⟩)) =
      ((k+nShort).choose nShort : ℝ)*(Fintype.card A:ℝ)^k*
        PinnedWick.mixed v v (Fintype.card F*v) p (nLong+nShort) := by
  classical
  let S := Fin (k+nShort)
  let route : List S := List.ofFn id
  have nodup : route.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have all (i : S) : i ∈ route := List.mem_ofFn.mpr ⟨i,rfl⟩
  let e := degreeWords S A F nShort
  let body (f : ShortWord A F k nShort) := ∑ a : Fin nLong → F,
    pinnedWeight v j p (⟨nLong,a⟩,⟨k+nShort,f.val⟩)
  change (∑ f, body f) = _
  rw [← e.sum_comp body,Fintype.sum_sigma (fun z => body (e z))]
  have row (T : (univ : Finset S).powersetCard nShort) :
      (∑ f : Masked (A := A) (J := F) T.val, body (e ⟨T,f⟩)) =
        (Fintype.card A:ℝ)^k*PinnedWick.mixed v v (Fintype.card F*v) p (nLong+nShort) := by
    have ht : T.val.card=nShort := (mem_powersetCard.mp T.property).2
    have eqLen : (itinerary route T.val).length = nShort := by
      rw [← Fintype.card_fin (n := (itinerary route T.val).length),
        Fintype.card_congr (traceOrder route T.val nodup all),Fintype.card_coe,ht]
    let ord := (finCongr eqLen.symm).trans (traceOrder route T.val nodup all)
    let W (a : Fin nLong → F) (w : Fin nShort → F) :=
      PinnedWick.pinned (Wick.equalLabel v) j p (nLong+nShort) (joinLabels (a,w))
    have read (f : Masked (A := A) (J := F) T.val) (a : Fin nLong → F) :
        pinnedWeight v j p (⟨nLong,a⟩,⟨k+nShort,(e ⟨T,f⟩).val⟩) =
          W a (fun i => ((parts T.val).symm f).2 (ord i)) := by
      have listEq : (List.ofFn f.val).filterMap heatLabel =
          List.ofFn (fun i => ((parts T.val).symm f).2 (ord i)) := by
        have h := read_fields route T.val f nodup all
        have old : (route.filterMap (fun i => heatLabel (f.val i))) =
            (List.ofFn f.val).filterMap heatLabel := by
          simp [route,List.ofFn_eq_map,List.filterMap_map,Function.comp_def]; rfl
        rw [old] at h
        rw [h]
        let g (n : ℕ) (eq : (itinerary route T.val).length=n) :=
          List.ofFn (fun i : Fin n => ((parts T.val).symm f).2
            ((traceOrder route T.val nodup all) (Fin.cast eq.symm i)))
        have cast : ∀ n (hn : (itinerary route T.val).length=n),
            g (itinerary route T.val).length rfl=g n hn := by intro n hn; subst n; rfl
        exact cast nShort eqLen
      have raw : labels (⟨nLong,a⟩,⟨k+nShort,(e ⟨T,f⟩).val⟩) =
          List.ofFn (joinLabels (a,fun i => ((parts T.val).symm f).2 (ord i))) := by
        change List.ofFn a++(List.ofFn f.val).filterMap heatLabel=_
        rw [listEq,joined_list]
      unfold pinnedWeight W
      rw [raw,pinned_list]
    simp only [body,read]
    rw [Finset.sum_comm]
    have per (a : Fin nLong → F) :
        (∑ f : Masked (A := A) (J := F) T.val, W a (fun i => ((parts T.val).symm f).2 (ord i))) =
          (Fintype.card A:ℝ)^k * ∑ z, W a z := by
      have c : T.valᶜ.card=k := by simp [Finset.card_compl,ht,S]
      simpa only [one_mul,sum_const,prod_const,card_univ,Fintype.card_coe,Fintype.card_fin,nsmul_eq_mul,
        c,mul_one,one_pow] using weighted_mask T.val ord (fun _ (_ : A) => (1:ℝ)) (W a)
    simp_rw [per,← Finset.mul_sum]
    rw [← Fintype.sum_prod_type (fun q => W q.1 q.2)]
    exact congrArg ((Fintype.card A:ℝ)^k * ·)
      ((joinLabels.sum_comp _).trans (PinnedWick.label_sum F j v p (nLong+nShort)))
  simp only [row,sum_const,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_assoc,S]

/-- Include the actual two simplex volumes and the uniform scalar and
field rates. The first branch contains fields only. -/
theorem fixed_allocation_volumes (k nLong nShort : ℕ) (β T ε g v : ℝ) (j : F) (p : ℕ) :
    (∑ f : ShortWord A F k nShort, ∑ a : Fin nLong → F,
      stripVolume β T ((⟨nLong,a⟩,⟨k+nShort,f.val⟩) : Strip A F)*
        (ε^k*g^(nLong+nShort))*pinnedWeight v j p (⟨nLong,a⟩,⟨k+nShort,f.val⟩)) =
      coeff (T*Fintype.card A*ε) k*(coeff ((β-T)*g) nLong*coeff (T*g) nShort)*
        PinnedWick.mixed v v (Fintype.card F*v) p (nLong+nShort) := by
  simp only [stripVolume,← mul_sum,fixed_allocation_labels,pow_add g]
  have h := OrderedVolume.interleavings (T*g) (T*Fintype.card A*ε) (k+nShort) nShort (by omega)
  rw [Nat.add_sub_cancel] at h
  rw [show coeff (T*Fintype.card A*ε) k*(coeff ((β-T)*g) nLong*coeff (T*g) nShort) =
    coeff ((β-T)*g) nLong*(coeff (T*g) nShort*coeff (T*Fintype.card A*ε) k) by ring,← h]
  unfold coeff
  simp only [mul_pow,pow_add T]
  ring


abbrev TotalFiber (A F : Type*) (k n : ℕ) :=
  {w : Strip A F // stripDegree w=(k,n)}

private abbrev Allocated (A F : Type*) (k n : ℕ) :=
  Σ r : Fin (n+1), ShortWord A F k r.val × (Fin (n-r.val) → F)

private def allocate (k n : ℕ) : Allocated A F k n ≃ TotalFiber A F k n := by
  let e (r : ℕ) := NativeMaskReindex.fixedHistory (isField (A := A) (F := F)) k r
  let f (v : Allocated A F k n) : TotalFiber A F k n :=
    ⟨(⟨n-v.1.val,v.2.2⟩,((e v.1.val).symm v.2.1).val),by
      have h := ((e v.1.val).symm v.2.1).property
      unfold stripDegree
      simp only [h]
      congr 1
      omega⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨r,a,v⟩ ⟨s,b,w⟩ hab
    have e₀ := congrArg (fun u : TotalFiber A F k n => (DrivenContour.Chip.counts isField u.val.2).2) hab
    change (DrivenContour.Chip.counts isField ((e r.val).symm a).val).2 =
      (DrivenContour.Chip.counts isField ((e s.val).symm b).val).2 at e₀
    rw [((e r.val).symm a).property,((e s.val).symm b).property] at e₀
    have hrs : r=s := Fin.ext e₀
    subst s
    have hw := congrArg (fun x : TotalFiber A F k n => x.val.1) hab
    have hs := congrArg (fun x : TotalFiber A F k n => x.val.2) hab
    have ev : v=w := by
      change (⟨n-r.val,v⟩ : History F) = ⟨n-r.val,w⟩ at hw
      exact eq_of_heq (Sigma.mk.inj_iff.mp hw).2
    have ea : a=b := (e r.val).symm.injective (Subtype.ext hs)
    rw [ev,ea]
  · rintro ⟨⟨⟨len,v⟩,w⟩,hw⟩
    obtain ⟨hk,hn⟩ := Prod.mk.inj hw
    change (DrivenContour.Chip.counts isField w).1=k at hk
    change (DrivenContour.Chip.counts isField w).2+len=n at hn
    let r : Fin (n+1) := ⟨(DrivenContour.Chip.counts isField w).2,by omega⟩
    have long : n-r.val=len := by dsimp [r]; omega
    let nw : ShortWord A F k r.val := e r.val ⟨w,Prod.ext hk rfl⟩
    refine ⟨⟨r,nw,fun i => v (i.cast long)⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (⟨n-r.val,fun i => v (i.cast long)⟩ : History F)=⟨len,v⟩
      have cast {a b : ℕ} (h : a=b) (v : Fin b → F) :
          (⟨a,fun i => v (i.cast h)⟩ : History F)=⟨b,v⟩ := by subst b; rfl
      exact cast long v
    · change (((e r.val).symm nw).val)=w
      rw [show nw = e r.val ⟨w,Prod.ext hk rfl⟩ from rfl,(e r.val).symm_apply_apply]

noncomputable instance totalFiberFintype (k n : ℕ) : Fintype (TotalFiber A F k n) :=
  Fintype.ofEquiv _ (allocate k n)

def weight (β T ε g v : ℝ) (j : F) (p : ℕ) (w : Strip A F) :=
  stripVolume β T w*(ε^(stripDegree w).1*g^(stripDegree w).2)*pinnedWeight v j p w

/-- Full fixed-order identity, summing over all possible field allocations
between the two thermal windows, with one pinned Wick moment at total n. -/
theorem total_order (β T ε g v : ℝ) (j : F) (p k n : ℕ) :
    (∑' w : TotalFiber A F k n, weight β T ε g v j p w.val) =
      coeff (T*Fintype.card A*ε) k*coeff (β*g) n*
        PinnedWick.mixed v v (Fintype.card F*v) p n := by
  classical
  let e := allocate (A := A) (F := F) k n
  let R := PinnedWick.mixed v v (Fintype.card F*v) p n
  rw [tsum_fintype,← e.sum_comp (fun w => weight β T ε g v j p w.val),
    Fintype.sum_sigma (fun w => weight β T ε g v j p (e w).val)]
  have one (r : Fin (n+1)) :
      (∑ w : ShortWord A F k r.val × (Fin (n-r.val) → F), weight β T ε g v j p (e ⟨r,w⟩).val) =
        coeff (T*Fintype.card A*ε) k*(coeff ((β-T)*g) (n-r.val)*coeff (T*g) r.val)*R := by
    rw [Fintype.sum_prod_type]
    have hn : n-r.val+r.val=n := Nat.sub_add_cancel (Nat.le_of_lt_succ r.isLt)
    have h := fixed_allocation_volumes (A := A) k (n-r.val) r.val β T ε g v j p
    dsimp only [R]
    rw [hn] at h
    refine Eq.trans (sum_congr rfl (fun f _ => sum_congr rfl (fun a _ => ?_))) h
    have deg := (e ⟨r,(f,a)⟩).property
    unfold weight
    rw [deg]
    rfl
  simp only [one,← sum_mul,← mul_sum]
  have sum : (∑ r : Fin (n+1), coeff ((β-T)*g) (n-r.val)*coeff (T*g) r.val)=coeff (β*g) n := by
    rw [Fin.sum_univ_eq_sum_range (fun r => coeff ((β-T)*g) (n-r)*coeff (T*g) r)]
    simp_rw [mul_comm (coeff ((β-T)*g) _)]
    rw [OrderedVolume.join_branches]
    congr 2
    ring
  rw [sum]

end
end MemoryProofs.NativeStripCount

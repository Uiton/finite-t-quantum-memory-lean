import MemoryProofs.NativeOrderTotals

namespace MemoryProofs.NativeMaskReindex
open Finset MemoryProofs.MomentEstimates MemoryProofs.DrivenContour
open MemoryProofs.LabelledDyson MemoryProofs.NativeOrderTotals MemoryProofs.NativeGaussianWork
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {A C J : Type*}

/-- A native heat alphabet embeds in the common alphabet. The discarded
labels are precisely the bare checks, which have zero heat activity. -/
def heatEmbed : A ⊕ J → (C ⊕ A) ⊕ J :=
  Sum.elim (fun a => .inl (.inr a)) Sum.inr

def realEmbed : C ⊕ (A ⊕ J) ≃ (C ⊕ A) ⊕ J := (Equiv.sumAssoc C A J).symm

def heatAllowed : (C ⊕ A) ⊕ J → Prop
  | .inl (.inl _) => False
  | _ => True

def heatIso : (A ⊕ J) ≃ {l : (C ⊕ A) ⊕ J // heatAllowed l} where
  toFun l := ⟨heatEmbed l,by cases l <;> trivial⟩
  invFun l := match l with
    | ⟨.inl (.inl _),h⟩ => False.elim h
    | ⟨.inl (.inr a),_⟩ => .inl a
    | ⟨.inr b,_⟩ => .inr b
  left_inv := by intro l; cases l <;> rfl
  right_inv := by
    rintro ⟨l,h⟩
    rcases l with (c|a)|j
    · exact False.elim h
    · rfl
    · rfl

theorem realEmbed_apply (x : C ⊕ (A ⊕ J)) :
    realEmbed x = x.elim (fun c => .inl (.inl c)) heatEmbed := by
  rcases x with c|(a|j) <;> rfl

abbrev WordAt (L : Type*) (k n : ℕ) := Fin (k+n) → L

def degree {S D : Type*} [Fintype S] (f : S → D ⊕ J) :=
  (univ.filter (fun i => ProtocolMoments.isField (f i) = true)).card

def heatTag {S : Type*} (f : S → A ⊕ J) : S → (C ⊕ A) ⊕ J := heatEmbed ∘ f
def realTag {S : Type*} (f : S → C ⊕ (A ⊕ J)) : S → (C ⊕ A) ⊕ J := realEmbed ∘ f

theorem heat_degree {S : Type*} [Fintype S] (f : S → A ⊕ J) :
    degree (heatTag (C := C) f) = degree f := by
  unfold degree
  congr 1
  ext i
  cases h : f i <;> simp [heatTag,heatEmbed,h,ProtocolMoments.isField]

theorem real_degree {S : Type*} [Fintype S] (f : S → C ⊕ (A ⊕ J)) :
    degree (realTag f) = (univ.filter
      (fun i => Sum.elim (fun _ => false) ProtocolMoments.isField (f i) = true)).card := by
  unfold degree
  congr 1
  ext i
  rcases h : f i with c|(a|j) <;> simp [realTag,realEmbed_apply,heatEmbed,h,ProtocolMoments.isField]

/-- Exact equivalence for the padded heat histories at fixed field degree.
It preserves the field mask and rules out every added check label. -/
def heatFixed (S A C J : Type*) [Fintype S] (n : ℕ) :
    {f : S → A ⊕ J // degree f = n} ≃
      {f : S → (C ⊕ A) ⊕ J // degree f = n ∧ ∀ i, heatAllowed (f i)} where
  toFun f := ⟨heatTag f.val, (heat_degree f.val).trans f.property, fun i => by
    change heatAllowed (heatEmbed (f.val i))
    cases f.val i <;> trivial⟩
  invFun f := by
    let g := fun i => (heatIso (A := A) (C := C) (J := J)).symm ⟨f.val i,f.property.2 i⟩
    have h : heatTag g = f.val := by
      funext i
      exact congrArg Subtype.val (heatIso.apply_symm_apply ⟨f.val i,f.property.2 i⟩)
    exact ⟨g, (heat_degree g).symm.trans (h ▸ f.property.1)⟩
  left_inv := by intro f; ext i; exact heatIso.symm_apply_apply (f.val i)
  right_inv := by
    intro f
    apply Subtype.ext; funext i
    exact congrArg Subtype.val (heatIso.apply_symm_apply ⟨f.val i,f.property.2 i⟩)

/-- The padded heat entries can be summed freely: an added label makes
the product zero, even when the functional couples all four branches. -/
theorem heat_zero_extension {S : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Fintype C] [Fintype J]
    (n : ℕ) (d : A → ℝ) (g : ℝ) (test : {f : S → (C ⊕ A) ⊕ J // degree f=n} → ℝ) :
    (∑ f : {f : S → A ⊕ J // degree f=n},
        (∏ i, (heatTag (C := C) f.val i).elim (Sum.elim (fun _ => 0) d) (fun _ => g)) * test ⟨heatTag f.val,(heat_degree f.val).trans f.property⟩) =
    ∑ f : {f : S → (C ⊕ A) ⊕ J // degree f=n},
        (∏ i, (f.val i).elim (Sum.elim (fun _ => 0) d) (fun _ => g)) * test f := by
  classical
  let F := {f : S → (C ⊕ A) ⊕ J // degree f=n}
  let allowed : F → Prop := fun f => ∀ i, heatAllowed (f.val i)
  let fweight := fun f : F =>
    (∏ i, (f.val i).elim (Sum.elim (fun _ => 0) d) (fun _ => g)) * test f
  let e : {f : S → A ⊕ J // degree f=n} ≃ {f : F // allowed f} :=
    (heatFixed S A C J n).trans
      { toFun := fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩
        invFun := fun f => ⟨f.val.val,f.val.property,f.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have vanish (f : F) (h : ¬allowed f) : fweight f=0 := by
    have bad : ∃ i, ¬heatAllowed (f.val i) := not_forall.mp h
    obtain ⟨i,hi⟩ := bad
    have zero : (f.val i).elim (Sum.elim (fun _ => 0) d) (fun _ => g)=0 := by
      rcases h : f.val i with (c|a)|j
      · rfl
      · exact False.elim (hi (h ▸ (show heatAllowed (.inl (.inr a) : (C ⊕ A) ⊕ J) from trivial)))
      · exact False.elim (hi (h ▸ (show heatAllowed (.inr j : (C ⊕ A) ⊕ J) from trivial)))
    dsimp only [fweight]
    rw [prod_eq_zero (mem_univ i) zero,zero_mul]
  change (∑ f, fweight (e f).val) = ∑ f, fweight f
  rw [e.sum_comp (fun f : {f : F // allowed f} => fweight f.val)]
  have h := Fintype.sum_subtype_add_sum_subtype allowed fweight
  have zeroSum : (∑ f : {f : F // ¬ allowed f}, fweight f.val)=0 :=
    sum_eq_zero fun f _ => vanish f.val f.property
  rwa [zeroSum,add_zero] at h

/-- Every mixed word of fixed degree is the unique image of a mask and
label assignment. This is the reindexing of the finite native sum. -/
theorem sum_by_masks {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [Fintype J]
    (n : ℕ) (F : (S → D ⊕ J) → ℝ) :
    (∑ f : {f : S → D ⊕ J // degree f=n}, F f.val) =
      ∑ T : (univ : Finset S).powersetCard n, ∑ f : NativeWickCount.Masked (A := D) (J := J) T.val, F f.val := by
  classical
  let e := NativeWickCount.degreeWords S D J n
  rw [← Fintype.sum_sigma (fun p : Σ T : (univ : Finset S).powersetCard n,
    NativeWickCount.Masked (A := D) (J := J) T.val => F p.2.val)]
  exact (e.sum_comp fun x => F x.val).symm

/-- The length of a native history at fixed scalar and field orders is
forced by its two degree counts. Transporting to this length keeps every
letter and every slot. -/
def fixedHistory {L : Type*} (field : L → Bool) (k n : ℕ) :
    {w : History L // Chip.counts field w=(k,n)} ≃
      {f : WordAt L k n // (univ.filter (fun i => field (f i)=true)).card=n} where
  toFun := fun w => by
    rcases w with ⟨⟨m,f⟩,h⟩
    have e := NativeWorkSum.grade_length field ⟨m,f⟩
    rw [h] at e
    have hm : m=k+n := e.symm
    subst m
    exact ⟨f,congrArg Prod.snd h⟩
  invFun := fun w => by
    refine ⟨⟨k+n,w.val⟩,?_⟩
    have e := NativeWorkSum.grade_length field ⟨k+n,w.val⟩
    have hf : (Chip.counts field ⟨k+n,w.val⟩).2=n := w.property
    refine Prod.ext ?_ hf
    change (Chip.counts field ⟨k+n,w.val⟩).1 = k
    change (Chip.counts field ⟨k+n,w.val⟩).1 + (Chip.counts field ⟨k+n,w.val⟩).2 = k+n at e
    omega
  left_inv := by
    rintro ⟨⟨m,f⟩,h⟩
    have e := NativeWorkSum.grade_length field ⟨m,f⟩
    rw [h] at e
    have hm : m=k+n := e.symm
    subst m
    rfl
  right_inv := by intro w; rfl

theorem history_word {L : Type*} (field : L → Bool) (k n : ℕ)
    (w : {f : WordAt L k n // (univ.filter (fun i => field (f i)=true)).card=n}) :
    ((fixedHistory field k n).symm w).val = ⟨k+n,w.val⟩ := rfl

section Joined
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Masks (len n : ι → ℕ) := ∀ b, (univ : Finset (Fin (len b))).powersetCard (n b)
abbrev DegreeWords (D J : Type*) (len n : ι → ℕ) := ∀ b, {f : Fin (len b) → D ⊕ J // degree f = n b}

def joinMask (D J : Type*) (len n : ι → ℕ) (m : Masks len n) :
    (∀ b, NativeWickCount.Masked (A := D) (J := J) (m b).val) ≃
    NativeWickCount.Masked (A := D) (J := J) (NativeWickCount.jointMask len fun b => (m b).val) where
  toFun f := ⟨fun s => (f s.1).val s.2, fun s => (NativeWickCount.joint_mem _ s).trans ((f s.1).property s.2)⟩
  invFun f := fun b => ⟨fun i => f.val ⟨b,i⟩, fun i => (NativeWickCount.joint_mem _ ⟨b,i⟩).symm.trans (f.property ⟨b,i⟩)⟩
  left_inv := by intro f; funext b; rfl
  right_inv := by intro f; apply Subtype.ext; funext s; cases s; rfl

def assignMasks (D J : Type*) (len n : ι → ℕ) :
    DegreeWords D J len n ≃
      (Σ m : Masks len n, NativeWickCount.Masked (A := D) (J := J)
        (NativeWickCount.jointMask len fun b => (m b).val)) :=
  let e := Equiv.piCongrRight (fun b => (NativeWickCount.degreeWords (Fin (len b)) D J (n b)).symm)
  let distribute : (∀ b, Σ m : (univ : Finset (Fin (len b))).powersetCard (n b),
    NativeWickCount.Masked (A := D) (J := J) m.val) ≃
      Σ m : Masks len n, ∀ b, NativeWickCount.Masked (A := D) (J := J) (m b).val :=
    { toFun := fun f => ⟨fun b => (f b).1,fun b => (f b).2⟩
      invFun := fun m b => ⟨m.1 b,m.2 b⟩
      left_inv := by intro f; funext b; rfl
      right_inv := by intro f; cases f; rfl }
  e.trans (distribute.trans (Equiv.sigmaCongrRight (joinMask D J len n)))

omit [DecidableEq ι] in
theorem slots_preserved (D J : Type*) (len n : ι → ℕ) (f : DegreeWords D J len n)
    (i : Σ b, Fin (len b)) : (assignMasks D J len n f).2.val i = (f i.1).val i.2 := by
  have h := (NativeWickCount.degreeWords (Fin (len i.1)) D J (n i.1)).apply_symm_apply (f i.1)
  exact congrFun (congrArg Subtype.val h) i.2

/-- This fixed-allocation sum starts from the actual functions on the branch
slots rather than from a mask enumeration. The one contour order can be
chosen from the masks only, including when one branch is reversed. -/
theorem fixed_order_sum {D : Type*} [Fintype D] [Fintype J] [DecidableEq J]
    (k n : ι → ℕ) (rate : ι → D → ℝ) (x : ι → ℝ) (v : ℝ)
    (order : ∀ m : Masks (fun b => k b+n b) n,
      Fin (∑ b, n b) ≃ (↑(NativeWickCount.jointMask (fun b => k b+n b) (fun b => (m b).val)) : Type _)) :
    (∑ f : DegreeWords D J (fun b => k b+n b) n,
       let p := assignMasks D J (fun b => k b+n b) n f
       (∏ i : (↑((NativeWickCount.jointMask (fun b => k b+n b) (fun b => (p.1 b).val))ᶜ) : Type _),
         rate i.val.1 (((NativeWickCount.parts _).symm p.2).1 i)) *
         Wick.word (Wick.equalLabel v) (∑ b, n b) (fun j => ((NativeWickCount.parts _).symm p.2).2 (order p.1 j)) *
         (∏ b, x b^(n b) / ((k b+n b).factorial:ℝ))) =
      (∏ b, coeff (∑ a, rate b a) (k b)*coeff (x b) (n b)) *
        Wick.moment (Fintype.card J*v) (∑ b, n b) := by
  classical
  let e := assignMasks D J (fun b => k b+n b) n
  let F (p : Σ m : Masks (fun b => k b+n b) n, NativeWickCount.Masked (A := D) (J := J)
      (NativeWickCount.jointMask (fun b => k b+n b) (fun b => (m b).val))) :=
     (∏ i : (↑((NativeWickCount.jointMask (fun b => k b+n b) (fun b => (p.1 b).val))ᶜ) : Type _),
       rate i.val.1 (((NativeWickCount.parts _).symm p.2).1 i)) *
        Wick.word (Wick.equalLabel v) (∑ b, n b) (fun j => ((NativeWickCount.parts _).symm p.2).2 (order p.1 j)) *
        (∏ b, x b^(n b) / ((k b+n b).factorial:ℝ))
  change (∑ f, F (e f)) = _
  rw [e.sum_comp F,Fintype.sum_sigma F]
  dsimp only [F]
  simpa only [← sum_mul] using NativeWickCount.joint_branch_orders (J := J) (A := D) k n rate x v order

end Joined

def NativeAllocation (A J C : Type*) (a b c d : Grade) :=
  {w : Chip.Quad (A ⊕ J) C // branchGrades w = [a,b,c,d]}

abbrev HeatField (A J : Type*) := (ProtocolMoments.isField (A := A) (F := J))
abbrev PulseField (C A J : Type*) := Sum.elim (fun _ : C => false) (HeatField A J)

abbrev BranchWord {L : Type*} (tag : L → Bool) (k n : ℕ) :=
  {f : WordAt L k n // (univ.filter (fun i => tag (f i)=true)).card=n}

/-- Exact four-way splitting of the actual history quad at a fixed branch
allocation. Each branch uses its own scalar alphabet. -/
def nativeQuad (A J C : Type*) (a b c d : Grade) :
    NativeAllocation A J C a b c d ≃
      ((BranchWord (HeatField A J) a.1 a.2 × BranchWord (PulseField C A J) b.1 b.2) ×
          BranchWord (HeatField A J) c.1 c.2) × BranchWord (PulseField C A J) d.1 d.2 :=
  let split : NativeAllocation A J C a b c d ≃
      (({w : History (A ⊕ J) // Chip.counts (HeatField A J) w=a} ×
          {w : History (C ⊕ (A ⊕ J)) // Chip.counts (PulseField C A J) w=b}) ×
          {w : History (A ⊕ J) // Chip.counts (HeatField A J) w=c}) ×
          {w : History (C ⊕ (A ⊕ J)) // Chip.counts (PulseField C A J) w=d} :=
    { toFun := fun w => by
        have g : Chip.counts (HeatField A J) w.val.1.1.1=a ∧
            Chip.counts (PulseField C A J) w.val.1.1.2=b ∧
            Chip.counts (HeatField A J) w.val.1.2=c ∧ Chip.counts (PulseField C A J) w.val.2=d := by
          simpa only [branchGrades,List.cons.injEq,and_true] using w.property
        exact (((⟨_,g.1⟩,⟨_,g.2.1⟩),⟨_,g.2.2.1⟩),⟨_,g.2.2.2⟩)
      invFun := fun w => ⟨(((w.1.1.1.val,w.1.1.2.val),w.1.2.val),w.2.val), by
        simp only [branchGrades,w.1.1.1.property,w.1.1.2.property,w.1.2.property,w.2.property]⟩
      left_inv := by intro w; rfl
      right_inv := by intro w; rfl }
  split.trans ((((fixedHistory (HeatField A J) a.1 a.2).prodCongr (fixedHistory (PulseField C A J) b.1 b.2)).prodCongr
    (fixedHistory (HeatField A J) c.1 c.2)).prodCongr (fixedHistory (PulseField C A J) d.1 d.2))

theorem quad_preserved (A J C : Type*) (a b c d : Grade)
    (w : ((BranchWord (HeatField A J) a.1 a.2 × BranchWord (PulseField C A J) b.1 b.2) ×
          BranchWord (HeatField A J) c.1 c.2) × BranchWord (PulseField C A J) d.1 d.2) :
    ((nativeQuad A J C a b c d).symm w).val =
      (((⟨a.1+a.2,w.1.1.1.val⟩,⟨b.1+b.2,w.1.1.2.val⟩),⟨c.1+c.2,w.1.2.val⟩),⟨d.1+d.2,w.2.val⟩) := rfl

def realFixed {S : Type*} [Fintype S] (n : ℕ) :
    {f : S → C ⊕ (A ⊕ J) // (univ.filter (fun i => PulseField C A J (f i)=true)).card=n} ≃
    {f : S → (C ⊕ A) ⊕ J // degree f=n} where
  toFun f := ⟨realTag f.val,(real_degree f.val).trans f.property⟩
  invFun f := ⟨fun i => realEmbed.symm (f.val i),by
    have h := real_degree (fun i => realEmbed.symm (f.val i))
    have tag : realTag (fun i => realEmbed.symm (f.val i)) = f.val := by
      funext i
      exact realEmbed.apply_symm_apply _
    rw [tag] at h
    exact h.symm.trans f.property⟩
  left_inv := by intro f; apply Subtype.ext; funext i; exact realEmbed.symm_apply_apply (f.val i)
  right_inv := by intro f; apply Subtype.ext; funext i; exact realEmbed.apply_symm_apply (f.val i)

section Four
variable [Fintype A] [Fintype J] [Fintype C]

def heatRate (d : A → ℝ) (g : ℝ) : (C ⊕ A) ⊕ J → ℝ :=
  Sum.elim (Sum.elim (fun _ => 0) d) (fun _ => g)

def pulseRate (d : A → ℝ) (q : C → ℝ) (g : ℝ) : (C ⊕ A) ⊕ J → ℝ :=
  Sum.elim (Sum.elim q d) (fun _ => g)

abbrev PaddedQuad (A C J : Type*) (a b c d : Grade) :=
  ((BranchWord (HeatField (C ⊕ A) J) a.1 a.2 × BranchWord (HeatField (C ⊕ A) J) b.1 b.2) ×
    BranchWord (HeatField (C ⊕ A) J) c.1 c.2) × BranchWord (HeatField (C ⊕ A) J) d.1 d.2

def paddedLabels {a b c d : Grade}
    (f : ((BranchWord (HeatField A J) a.1 a.2 × BranchWord (PulseField C A J) b.1 b.2) ×
       BranchWord (HeatField A J) c.1 c.2) × BranchWord (PulseField C A J) d.1 d.2) :
    PaddedQuad A C J a b c d :=
  (((⟨heatTag f.1.1.1.val,(heat_degree f.1.1.1.val).trans f.1.1.1.property⟩,realFixed b.2 f.1.1.2),
      ⟨heatTag f.1.2.val,(heat_degree f.1.2.val).trans f.1.2.property⟩),realFixed d.2 f.2)

def paddedWeight {a b c d : Grade} (δ : A → ℝ) (q : C → ℝ) (x : ℝ) (f : PaddedQuad A C J a b c d) :=
  (∏ i, heatRate δ x (f.1.1.1.val i)) * (∏ i, pulseRate δ q x (f.1.1.2.val i)) *
  (∏ i, heatRate δ x (f.1.2.val i)) * (∏ i, pulseRate δ q x (f.2.val i))

/-- Independently pad the two heat branches and reindex the real
alphabets. The test may see all four words jointly. -/
theorem quad_padding_sum (a b c d : Grade) (δ : A → ℝ) (q : C → ℝ) (x : ℝ)
    (F : PaddedQuad A C J a b c d → ℝ) :
    (∑' w : NativeAllocation A J C a b c d,
      let f := paddedLabels (nativeQuad A J C a b c d w)
      paddedWeight δ q x f * F f) =
      ∑ f : PaddedQuad A C J a b c d, paddedWeight δ q x f * F f := by
  classical
  let e := nativeQuad A J C a b c d
  letI : Fintype (NativeAllocation A J C a b c d) := Fintype.ofEquiv _ e.symm
  rw [tsum_fintype]
  change (∑ w, (fun j => paddedWeight δ q x (paddedLabels j)*F (paddedLabels j)) (e w)) = _
  refine (e.sum_comp (fun j => paddedWeight δ q x (paddedLabels j)*F (paddedLabels j))).trans ?_
  simp only [Fintype.sum_prod_type]
  let eB := realFixed (A := A) (C := C) (J := J) (S := Fin (b.1+b.2)) b.2
  let eD := realFixed (A := A) (C := C) (J := J) (S := Fin (d.1+d.2)) d.2
  let hA := fun f : BranchWord (HeatField A J) a.1 a.2 =>
    (⟨heatTag f.val,(heat_degree f.val).trans f.property⟩ : BranchWord (HeatField (C ⊕ A) J) a.1 a.2)
  let hC := fun f : BranchWord (HeatField A J) c.1 c.2 =>
    (⟨heatTag f.val,(heat_degree f.val).trans f.property⟩ : BranchWord (HeatField (C ⊕ A) J) c.1 c.2)
  let W (a' : BranchWord (HeatField (C ⊕ A) J) a.1 a.2)
    (b' : BranchWord (HeatField (C ⊕ A) J) b.1 b.2)
    (c' : BranchWord (HeatField (C ⊕ A) J) c.1 c.2)
    (d' : BranchWord (HeatField (C ⊕ A) J) d.1 d.2) := paddedWeight δ q x (((a',b'),c'),d')*F (((a',b'),c'),d')
  change (∑ aa, ∑ bb, ∑ cc, ∑ dd, W (hA aa) (eB bb) (hC cc) (eD dd)) = ∑ aa, ∑ bb, ∑ cc, ∑ dd, W aa bb cc dd
  have peelC aa bb dd : (∑ cc, W aa bb (hC cc) dd) = ∑ cc, W aa bb cc dd := by
    have h := heat_zero_extension (S := Fin (c.1+c.2)) c.2 δ x
      (fun cc => (∏ i, heatRate δ x (aa.val i))*(∏ i, pulseRate δ q x (bb.val i))*
        (∏ i, pulseRate δ q x (dd.val i))*F (((aa,bb),cc),dd))
    refine Eq.trans ?_ (h.trans ?_) <;> apply sum_congr rfl <;> intro f _ <;>
      dsimp only [W,paddedWeight,hC,heatRate] <;> ring
  have groupC aa bb : (∑ cc, ∑ dd, W aa bb (hC cc) dd) = ∑ cc, ∑ dd, W aa bb cc dd := by
    calc
      _ = ∑ dd, ∑ cc, W aa bb (hC cc) dd := sum_comm
      _ = ∑ dd, ∑ cc, W aa bb cc dd := sum_congr rfl (fun dd _ => peelC aa bb dd)
      _ = _ := sum_comm
  have peelA bb cc dd : (∑ aa, W (hA aa) bb cc dd) = ∑ aa, W aa bb cc dd := by
    have h := heat_zero_extension (S := Fin (a.1+a.2)) a.2 δ x
      (fun aa => (∏ i, pulseRate δ q x (bb.val i))*(∏ i, heatRate δ x (cc.val i))*
        (∏ i, pulseRate δ q x (dd.val i))*F (((aa,bb),cc),dd))
    refine Eq.trans ?_ (h.trans ?_) <;> apply sum_congr rfl <;> intro f _ <;>
      dsimp only [W,paddedWeight,hA,heatRate] <;> ring
  calc
    _ = ∑ aa, ∑ bb, ∑ cc, ∑ dd, W (hA aa) (eB bb) (hC cc) dd :=
      sum_congr rfl (fun aa _ => sum_congr rfl (fun bb _ =>
        sum_congr rfl (fun cc _ => eD.sum_comp (W (hA aa) (eB bb) (hC cc)))))
    _ = ∑ aa, ∑ bb, ∑ cc, ∑ dd, W (hA aa) (eB bb) cc dd :=
      sum_congr rfl (fun aa _ => sum_congr rfl (fun bb _ => groupC (hA aa) (eB bb)))
    _ = ∑ aa, ∑ bb, ∑ cc, ∑ dd, W (hA aa) bb cc dd :=
      sum_congr rfl (fun aa _ => eB.sum_comp (fun bb => ∑ cc, ∑ dd, W (hA aa) bb cc dd))
    _ = ∑ bb, ∑ aa, ∑ cc, ∑ dd, W (hA aa) bb cc dd := sum_comm
    _ = ∑ bb, ∑ cc, ∑ aa, ∑ dd, W (hA aa) bb cc dd :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ bb, ∑ cc, ∑ dd, ∑ aa, W (hA aa) bb cc dd :=
      sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))
    _ = ∑ bb, ∑ cc, ∑ dd, ∑ aa, W aa bb cc dd :=
      sum_congr rfl (fun bb _ => sum_congr rfl (fun cc _ => sum_congr rfl (fun dd _ => peelA bb cc dd)))
    _ = ∑ bb, ∑ cc, ∑ aa, ∑ dd, W aa bb cc dd :=
      sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))
    _ = ∑ bb, ∑ aa, ∑ cc, ∑ dd, W aa bb cc dd :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := sum_comm

end Four
end
end MemoryProofs.NativeMaskReindex

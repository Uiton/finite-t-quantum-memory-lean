import MemoryProofs.NativeWorkSum
import MemoryProofs.ContourActivities

namespace MemoryProofs.NativeWickCount
open Finset MemoryProofs.MomentEstimates
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

variable {S A J : Type*} [Fintype S] [DecidableEq S]

/-- A field mask on the actual slots, which can be a disjoint union of
branches. The two parts use the slot indices themselves. -/
def Masked (T : Finset S) := {f : S → A ⊕ J // ∀ i, i ∈ T ↔ ∃ j, f i = .inr j}

def fromParts (T : Finset S) (a : (↑(Tᶜ) : Type _) → A) (w : T → J) : Masked (A := A) (J := J) T :=
  ⟨fun i => if h : i ∈ T then .inr (w ⟨i,h⟩) else .inl (a ⟨i,mem_compl.mpr h⟩), by
    intro i
    by_cases h : i ∈ T
    · exact iff_of_true h ⟨_,dif_pos h⟩
    · simp [h]⟩

/-- All native histories at a fixed mask are exactly the independent
assignments of scalar labels and field labels. -/
def parts (T : Finset S) : (((↑(Tᶜ) : Type _) → A) × (T → J)) ≃ Masked (A := A) (J := J) T :=
  Equiv.ofBijective (fun p => fromParts T p.1 p.2) (by
    constructor
    · intro a b eq
      have h := congrArg Subtype.val eq
      apply Prod.ext
      · funext i
        simpa [fromParts,mem_compl.mp i.property] using congrFun h i.val
      · funext i
        simpa [fromParts,i.property] using congrFun h i.val
    · intro f
      have scalar (i : (↑(Tᶜ) : Type _)) : ∃ a, f.val i.val = .inl a := by
        cases eq : f.val i.val with
        | inl a => exact ⟨a,rfl⟩
        | inr j => exact False.elim (mem_compl.mp i.property ((f.property _).mpr ⟨j,eq⟩))
      choose a ha using scalar
      choose w hw using fun i : T => (f.property i.val).mp i.property
      refine ⟨(a,w), Subtype.ext (funext fun i => ?_)⟩
      by_cases h : i ∈ T
      · exact (dif_pos h).trans (hw ⟨i,h⟩).symm
      · exact (dif_neg h).trans (ha ⟨i,mem_compl.mpr h⟩).symm)

instance (T : Finset S) [Fintype A] [Fintype J] : Fintype (Masked (A := A) (J := J) T) :=
  Fintype.ofEquiv _ (parts T)

theorem scalar_at (T : Finset S) (f : Masked (A := A) (J := J) T) (i : (↑(Tᶜ) : Type _)) :
    f.val i.val = .inl (((parts T).symm f).1 i) := by
  rw [← (parts T).apply_symm_apply f] at ⊢
  simp only [Equiv.symm_apply_apply]
  change (if h : i.val ∈ T then _ else _) = _
  rw [dif_neg (mem_compl.mp i.property)]

theorem field_at (T : Finset S) (f : Masked (A := A) (J := J) T) (i : T) :
    f.val i.val = .inr (((parts T).symm f).2 i) := by
  rw [← (parts T).apply_symm_apply f] at ⊢
  simp only [Equiv.symm_apply_apply]
  change (if h : i.val ∈ T then _ else _) = _
  rw [dif_pos i.property]

/-- Each scalar slot can have a different rate table. The order equivalence
can reverse the adjoint branch or mix slots from multiple branches. -/
theorem weighted_mask [Fintype A] [Fintype J] (T : Finset S) {n : ℕ}
    (order : Fin n ≃ T) (rate : (↑(Tᶜ) : Type _) → A → ℝ) (fieldWeight : (Fin n → J) → ℝ) :
    (∑ f : Masked (A := A) (J := J) T,
       (∏ i : (↑(Tᶜ) : Type _), rate i (((parts T).symm f).1 i)) *
          fieldWeight (fun k => ((parts T).symm f).2 (order k))) =
       (∏ i : (↑(Tᶜ) : Type _), ∑ a, rate i a) * ∑ w, fieldWeight w := by
  let e : (T → J) ≃ (Fin n → J) :=
    { toFun := fun w k => w (order k)
      invFun := fun w i => w (order.symm i)
      left_inv := fun w => funext fun i => by simp
      right_inv := fun w => funext fun i => by simp }
  rw [← (parts (A := A) (J := J) T).sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
  have sumField : (∑ w : T → J, fieldWeight (fun k => w (order k))) = ∑ w, fieldWeight w :=
    e.sum_comp fieldWeight
  simp only [← mul_sum,sumField,← sum_mul]
  rw [Fintype.prod_sum]

theorem gaussian_mask [Fintype A] [Fintype J] [DecidableEq J] (T : Finset S) {n : ℕ}
    (order : Fin n ≃ T) (rate : (↑(Tᶜ) : Type _) → A → ℝ) (v : ℝ) :
    (∑ f : Masked (A := A) (J := J) T,
       (∏ i : (↑(Tᶜ) : Type _), rate i (((parts T).symm f).1 i)) *
          Wick.word (Wick.equalLabel v) n (fun k => ((parts T).symm f).2 (order k))) =
       (∏ i : (↑(Tᶜ) : Type _), ∑ a, rate i a) * Wick.moment (Fintype.card J*v) n := by
  rw [weighted_mask,Wick.label_sum]

/-- Sum all mask choices at one length and field count, with a common scalar
rate table and a common field rate. The denominator is the actual simplex. -/
theorem branch_masks [Fintype A] [Fintype J] {k n : ℕ}
    (rate : A → ℝ) (x : ℝ) (F : (Fin n → J) → ℝ)
    (order : ∀ T : (univ : Finset (Fin (k+n))).powersetCard n, Fin n ≃ T.val) :
    (∑ T : (univ : Finset (Fin (k+n))).powersetCard n,
      (∑ f : Masked (A := A) (J := J) T.val,
        (∏ i : (↑(T.valᶜ) : Type _), rate (((parts T.val).symm f).1 i)) *
          F (fun j => ((parts T.val).symm f).2 (order T j))) * x^n) / ((k+n).factorial:ℝ) =
        coeff (∑ a, rate a) k*coeff x n * ∑ w, F w := by
  have row (T : (univ : Finset (Fin (k+n))).powersetCard n) :=
    weighted_mask T.val (order T) (fun _ => rate) F
  have hc (T : (univ : Finset (Fin (k+n))).powersetCard n) : T.valᶜ.card = k := by
    have ht := (mem_powersetCard.mp T.property).2
    simp [card_compl,ht]
  have oneMask (T : (univ : Finset (Fin (k+n))).powersetCard n) :
      (∑ f : Masked (A := A) (J := J) T.val,
        (∏ i : (↑(T.valᶜ) : Type _), rate (((parts T.val).symm f).1 i)) *
          F (fun j => ((parts T.val).symm f).2 (order T j))) =
        (∑ a, rate a)^k * ∑ w, F w := by
    simpa only [prod_const,card_univ,Fintype.card_coe,hc] using row T
  simp only [oneMask,sum_const,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have vol := OrderedVolume.interleavings x (∑ a, rate a) (k+n) n (by omega)
  rw [Nat.add_sub_cancel] at vol
  rw [mul_comm (coeff (∑ a, rate a) k) (coeff x n),← vol]
  ring

omit [Fintype S] [DecidableEq S] in
private theorem mask_unique {T U : Finset S} (f : Masked (A := A) (J := J) T)
    (g : Masked (A := A) (J := J) U) (eq : f.val = g.val) : T = U := by
  ext i
  rw [f.property,g.property,eq]

omit [Fintype S] [DecidableEq S] in
private theorem forget_inj :
    Function.Injective (fun (p : Σ T : Finset S, Masked (A := A) (J := J) T) => p.2.val) := by
  rintro ⟨T,f⟩ ⟨U,g⟩ eq
  change f.val = g.val at eq
  have ht := mask_unique f g eq
  subst U
  exact congrArg (Sigma.mk T) (Subtype.ext eq)

/-- The mask is read from the native word and is unique. This also applies
when the slot type is the disjoint union of the four native branches. -/
def splitWords (S A J : Type*) [Fintype S] [DecidableEq S] :
    (Σ T : Finset S, Masked (A := A) (J := J) T) ≃ (S → A ⊕ J) where
  toFun := fun p => p.2.val
  invFun := fun f => by
    classical
    exact ⟨univ.filter (fun i => ∃ j, f i = .inr j), ⟨f, by simp⟩⟩
  left_inv := fun _ => forget_inj rfl
  right_inv := fun _ => rfl

/-- Restrict the mask equivalence to the native field degree. -/
def degreeWords (S A J : Type*) [Fintype S] [DecidableEq S] (n : ℕ) :
    (Σ T : (univ : Finset S).powersetCard n, Masked (A := A) (J := J) T.val) ≃
      {f : S → A ⊕ J // ((univ : Finset S).filter
        (fun i => MemoryProofs.ProtocolMoments.isField (f i) = true)).card = n} :=
  Equiv.ofBijective (fun p => ⟨p.2.val, by
    have eq : ((univ : Finset S).filter
        (fun i => MemoryProofs.ProtocolMoments.isField (p.2.val i) = true)) = p.1.val := by
      ext i
      simp only [mem_filter,mem_univ,true_and,p.2.property]
      cases p.2.val i <;> simp [MemoryProofs.ProtocolMoments.isField]
    rw [eq]; exact (mem_powersetCard.mp p.1.property).2⟩) (by
      constructor
      · rintro ⟨⟨T,hT⟩,f⟩ ⟨⟨U,hU⟩,g⟩ eq
        have hf : f.val = g.val := congrArg Subtype.val eq
        have hu : T = U := mask_unique f g hf
        subst U
        exact congrArg (fun w : Masked (A := A) (J := J) T =>
          (⟨⟨T,hT⟩,w⟩ : Σ U : (univ : Finset S).powersetCard n, Masked (A := A) (J := J) U.val))
          (Subtype.ext hf)
      · intro f
        let T := univ.filter (fun i => MemoryProofs.ProtocolMoments.isField (f.val i) = true)
        refine ⟨⟨⟨T,mem_powersetCard.mpr ⟨subset_univ _,f.property⟩⟩,⟨f.val,?_⟩⟩,Subtype.ext rfl⟩
        intro i
        simp only [T,mem_filter,mem_univ,true_and]
        cases f.val i <;> simp [MemoryProofs.ProtocolMoments.isField])

section Branches
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def jointMask (len : ι → ℕ) (T : ∀ b, Finset (Fin (len b))) : Finset (Σ b, Fin (len b)) :=
  univ.filter fun i => i.2 ∈ T i.1

omit [DecidableEq ι] in
theorem joint_mem {len : ι → ℕ} (T : ∀ b, Finset (Fin (len b))) (i : Σ b, Fin (len b)) :
    i ∈ jointMask len T ↔ i.2 ∈ T i.1 := by simp [jointMask]

private def fieldSlots {len : ι → ℕ} (T : ∀ b, Finset (Fin (len b))) :
    (Σ b, (↑(T b) : Type _)) ≃ (↑(jointMask len T) : Type _) where
  toFun := fun i => ⟨⟨i.1,i.2.val⟩,(joint_mem T _).mpr i.2.property⟩
  invFun := fun i => ⟨i.val.1,⟨i.val.2,(joint_mem T _).mp i.property⟩⟩
  left_inv := by rintro ⟨b,⟨i,hi⟩⟩; rfl
  right_inv := by rintro ⟨⟨b,i⟩,hi⟩; rfl

omit [DecidableEq ι] in
theorem field_card {len : ι → ℕ} (T : ∀ b, Finset (Fin (len b))) :
    (jointMask len T).card = ∑ b, (T b).card := by
  rw [← Fintype.card_coe,(Fintype.card_congr (fieldSlots T)).symm,Fintype.card_sigma]
  simp only [Fintype.card_coe]

private def scalarSlots {len : ι → ℕ} (T : ∀ b, Finset (Fin (len b))) :
    (Σ b, (↑((T b)ᶜ) : Type _)) ≃ (↑((jointMask len T)ᶜ) : Type _) where
  toFun := fun i => ⟨⟨i.1,i.2.val⟩,mem_compl.mpr (fun h => mem_compl.mp i.2.property ((joint_mem T _).mp h))⟩
  invFun := fun i => ⟨i.val.1,⟨i.val.2,mem_compl.mpr (fun h => mem_compl.mp i.property ((joint_mem T _).mpr h))⟩⟩
  left_inv := by rintro ⟨b,⟨i,hi⟩⟩; rfl
  right_inv := by rintro ⟨⟨b,i⟩,hi⟩; rfl

/-- Joint field order is independent of the scalar-rate weights. Specify a
single order for the whole contour, so contractions include all branches. -/
theorem joint_label_sum [Fintype A] [Fintype J] [DecidableEq J]
    {len : ι → ℕ} (T : ∀ b, Finset (Fin (len b))) {n : ℕ}
    (order : Fin n ≃ (↑(jointMask len T) : Type _)) (rate : ι → A → ℝ) (v : ℝ) :
    (∑ f : Masked (A := A) (J := J) (jointMask len T),
       (∏ i : (↑((jointMask len T)ᶜ) : Type _), rate i.val.1 (((parts (jointMask len T)).symm f).1 i)) *
         Wick.word (Wick.equalLabel v) n (fun k => ((parts (jointMask len T)).symm f).2 (order k))) =
       (∏ b, (∑ a, rate b a)^((T b)ᶜ.card)) * Wick.moment (Fintype.card J*v) n := by
  rw [gaussian_mask]
  congr 1
  rw [← (scalarSlots T).prod_comp, Fintype.prod_sigma]
  simp only [scalarSlots,Equiv.coe_fn_mk,prod_const,card_univ,Fintype.card_coe]

/-- Sum the actual slot masks and the label assignments at a fixed vector
of branch degrees. The common Wick factor occurs once for the whole contour. -/
theorem joint_branch_orders [Fintype A] [Fintype J] [DecidableEq J]
    (k n : ι → ℕ) (rate : ι → A → ℝ) (x : ι → ℝ) (v : ℝ)
    (order : ∀ m : (∀ b, (univ : Finset (Fin (k b+n b))).powersetCard (n b)),
      Fin (∑ b, n b) ≃ (↑(jointMask (fun b => k b+n b) (fun b => (m b).val)) : Type _)) :
    (∑ m : (∀ b, (univ : Finset (Fin (k b+n b))).powersetCard (n b)),
        (∑ f : Masked (A := A) (J := J) (jointMask (fun b => k b+n b) (fun b => (m b).val)),
          (∏ i : (↑((jointMask (fun b => k b+n b) (fun b => (m b).val))ᶜ) : Type _),
            rate i.val.1 (((parts _).symm f).1 i)) *
              Wick.word (Wick.equalLabel v) (∑ b, n b) (fun j => ((parts _).symm f).2 (order m j))) *
        (∏ b, x b^(n b) / ((k b+n b).factorial:ℝ))) =
      (∏ b, coeff (∑ a, rate b a) (k b)*coeff (x b) (n b)) *
        Wick.moment (Fintype.card J*v) (∑ b, n b) := by
  have hc (b : ι) (T : (univ : Finset (Fin (k b+n b))).powersetCard (n b)) : T.valᶜ.card = k b := by
    have ht := (mem_powersetCard.mp T.property).2
    simp [card_compl,ht]
  simp_rw [joint_label_sum,hc]
  simp only [sum_const,Fintype.card_pi,nsmul_eq_mul,Nat.cast_prod,Fintype.card_coe,
    card_powersetCard,card_univ,Fintype.card_fin]
  rw [mul_right_comm (∏ b, (∑ a, rate b a) ^ k b), ← mul_assoc,
    ← prod_mul_distrib,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl; intro b _
  have eq := OrderedVolume.interleavings (x b) (∑ a, rate b a) (k b+n b) (n b) (by omega)
  rw [Nat.add_sub_cancel] at eq
  calc _ = ((k b+n b).choose (n b):ℝ) * x b^(n b) * (∑ a, rate b a)^(k b) /
              ((k b+n b).factorial:ℝ) := by ring
       _ = _ := eq.trans (mul_comm ..)

end Branches
end
end MemoryProofs.NativeWickCount

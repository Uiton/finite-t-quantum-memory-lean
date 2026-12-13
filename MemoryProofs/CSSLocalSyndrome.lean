import MemoryProofs.CSSCharacterDescent

namespace MemoryProofs.CSSLocalSyndrome
open Matrix Finset Barrier BinarySection
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

local notation "𝔹" => ZMod 2

variable {P Q C R U V : Type*} [Fintype P]

def syndrome (M : Matrix U P 𝔹) : (P → 𝔹) →+ (U → 𝔹) :=
  M.mulVecLin.toAddMonoidHom

/-- Smallness is measured on the input error. The output cost is the
minimum weight in the entire syndrome fiber. -/
def LocalSound [Fintype U] (M : Matrix U P 𝔹) (radius : ℕ) (κ : ℝ) : Prop :=
  ∀ x, weight x≤radius → κ*(kernelDist (syndrome M) x : ℝ)≤weight (M *ᵥ x)

theorem LocalSound.lower [Fintype U] {M : Matrix U P 𝔹} {ρ : ℕ} {κ η : ℝ}
    (h : LocalSound M ρ κ) (le : η≤κ) : LocalSound M ρ η :=
  fun x hx => (mul_le_mul_of_nonneg_right le (by positivity)).trans (h x hx)

theorem weight_pull [Fintype U] [Fintype V] (f : U ↪ V) (x : V → 𝔹) :
    weight (x ∘ f)≤weight x := by
  unfold weight
  apply Finset.card_le_card_of_injOn f
  · simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
    exact fun _ h => h
  · exact f.injective.injOn

theorem weight_equiv [Fintype U] [Fintype V] (f : U ≃ V) (x : V → 𝔹) :
    weight (x ∘ f)=weight x := by
  apply le_antisymm (weight_pull f.toEmbedding x)
  have h : (x ∘ f) ∘ f.symm=x := funext fun i => congrArg x (f.apply_symm_apply i)
  have aux := weight_pull f.symm.toEmbedding (x ∘ f)
  change weight ((x ∘ f) ∘ f.symm)≤_ at aux
  rwa [h] at aux

theorem weight_add (x y : P → 𝔹) : weight (x+y)≤weight x+weight y := by
  unfold weight
  refine (Finset.card_le_card (t:=(univ.filter (fun i => x i≠0)) ∪ univ.filter (fun i => y i≠0)) ?_).trans
    (Finset.card_union_le _ _)
  intro i h
  simp only [mem_filter,mem_union,mem_univ,true_and,Pi.add_apply] at h ⊢
  by_contra! z
  exact h (by rw [z.1,z.2,add_zero])

theorem weight_sum [Fintype U] (v : U → 𝔹) :
    weight v=∑ i, if v i≠0 then 1 else 0 := by
  rw [← sum_filter]
  simp [weight]

section Character
variable {T : Type*} [Fintype T] (Idx : T → Type*) [∀ t, Fintype (Idx t)]

def occupied (v : (Σ t, Idx t) → 𝔹) : ℕ :=
  (univ.filter (fun t => (fun j => v ⟨t,j⟩)≠0)).card

theorem coordinate_weight (b : ℕ) (size : ∀ t, Fintype.card (Idx t)≤b)
    (v : (Σ t, Idx t) → 𝔹) : weight v≤b*occupied Idx v := by
  rw [weight_sum,Fintype.sum_sigma]
  have part (t : T) :
      (∑ j : Idx t, if v ⟨t,j⟩≠0 then 1 else 0) ≤ if (fun j => v ⟨t,j⟩)≠0 then b else 0 := by
    by_cases h : (fun j => v ⟨t,j⟩)=0
    · have hz (j : Idx t) : v ⟨t,j⟩=0 := congrFun h j
      simp [h,hz]
    · rw [if_pos h]
      calc
        _ ≤ ∑ _ : Idx t, 1 := sum_le_sum fun j _ => by split <;> omega
        _ ≤ b := by simpa using size t
  calc
    _ ≤ ∑ t, if (fun j => v ⟨t,j⟩)≠0 then b else 0 := sum_le_sum fun t _ => part t
    _ = _ := by rw [← sum_filter]; simp [occupied,mul_comm]

theorem listed_energy (b : ℕ) (size : ∀ t, Fintype.card (Idx t)≤b)
    (M : Matrix (Σ t, Idx t) P 𝔹) (x : P → 𝔹) :
    2*weight (CSSCharacterRows.rows Idx b M *ᵥ x)=2^b*occupied Idx (M *ᵥ x) := by
  have eq (z : 𝔹) : (z=1) ↔ z≠0 := by
    fin_cases z
    · change (0:𝔹)=1 ↔ 0≠0
      simp
    · change (1:𝔹)=1 ↔ 1≠0
      simp
  unfold weight occupied
  simp only [← eq]
  exact (CSSCharacterRows.count_actual_rows Idx b M x).trans
    (CSSCharacterRows.exact_energy Idx b size M x)

theorem coordinate_from_listed (b : ℕ) (size : ∀ t, Fintype.card (Idx t)≤b)
    (M : Matrix (Σ t, Idx t) P 𝔹) (x : P → 𝔹) :
    (2:ℕ)^b * weight (M *ᵥ x)≤2*b*weight (CSSCharacterRows.rows Idx b M *ᵥ x) := by
  calc
    _ ≤ 2^b * (b*occupied Idx (M *ᵥ x)) :=
      Nat.mul_le_mul_left _ (coordinate_weight Idx b size _)
    _ = b * (2^b*occupied Idx (M *ᵥ x)) := by ring
    _ = _ := by rw [← listed_energy Idx b size]; ring

theorem syndrome_weight_from_rows [Fintype U] (pack : (Σ t, Idx t) ≃ U)
    (b : ℕ) (size : ∀ t, Fintype.card (Idx t)≤b)
    (M : Matrix U P 𝔹) (x : P → 𝔹) :
    (weight (M *ᵥ x) : ℝ)≤((2:ℝ)*b/(2:ℝ)^b) *
      weight (CSSCharacterRows.rows Idx b (M.submatrix pack id) *ᵥ x) := by
  have h := coordinate_from_listed Idx b size (M.submatrix pack id) x
  change 2^b*weight ((M *ᵥ x) ∘ pack)≤_ at h
  rw [weight_equiv] at h
  have h' : (2:ℝ)^b * weight (M *ᵥ x)≤2*b*weight (CSSCharacterRows.rows Idx b (M.submatrix pack id) *ᵥ x) := by
    exact_mod_cast h
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using h')

omit [Fintype T] in
theorem same_listed_syndrome [Fintype U] (pack : (Σ t, Idx t) ≃ U)
    (b : ℕ) (M : Matrix U P 𝔹) {x y : P → 𝔹} (h : M *ᵥ y=M *ᵥ x) :
    CSSCharacterRows.rows Idx b (M.submatrix pack id) *ᵥ y=
      CSSCharacterRows.rows Idx b (M.submatrix pack id) *ᵥ x := by
  funext r
  rw [CSSCharacterRows.evaluation,CSSCharacterRows.evaluation]
  apply sum_congr rfl
  intro j _
  change r.2.1.val j * (M *ᵥ y) (pack ⟨r.1,j⟩)=r.2.1.val j * (M *ᵥ x) (pack ⟨r.1,j⟩)
  rw [h]

end Character

section Lift
variable [Fintype Q] [Fintype C] [Fintype R] [Fintype U]

/-- A matrix on the core can replace an error of the same core syndrome.
The two readout summands are reconstructed by sparse matrices. The
core lift has exactly zero readout in the residual summand. -/
theorem assembled_representative (split : C ⊕ R ≃ U)
    (M : Matrix U P 𝔹) (A : Matrix C Q 𝔹) (E : Matrix Q P 𝔹)
    (L : Matrix P Q 𝔹) (J : Matrix P R 𝔹) (capE capL capJ ρ₀ ρ : ℕ)
    (eSup : CSSMatrixSupport.RowBound Eᵀ capE) (lSup : CSSMatrixSupport.RowBound Lᵀ capL)
    (jSup : CSSMatrixSupport.RowBound Jᵀ capJ)
    (coreProjection : ∀ v, (M *ᵥ v) ∘ split ∘ Sum.inl=A *ᵥ (E *ᵥ v))
    (coreLift : ∀ v, (M *ᵥ (L *ᵥ v)) ∘ split=Sum.elim (A *ᵥ v) (0 : R → 𝔹))
    (residualLift : ∀ v, (M *ᵥ (J *ᵥ v)) ∘ split=Sum.elim (0 : C → 𝔹) v)
    {κ : ℝ} (hκ : 0<κ) (core : LocalSound A ρ₀ κ) (radii : ρ*capE≤ρ₀)
    (x : P → 𝔹) (short : weight x≤ρ) :
    ∃ y : P → 𝔹, M *ᵥ y=M *ᵥ x ∧ κ*(weight y : ℝ)≤
      (capL+κ*capJ)*(weight (M *ᵥ x) : ℝ) := by
  let p := E *ᵥ x
  let r : R → 𝔹 := (M *ᵥ x) ∘ split ∘ Sum.inr
  have hp : weight p≤ρ₀ :=
    (CSSPhysicalTransfer.weight_support E eSup x).trans ((Nat.mul_le_mul_right _ short).trans radii)
  obtain ⟨u,hu,hmin⟩ := attained (syndrome A) p
  have hs : A *ᵥ u=A *ᵥ p := hu
  have hc := core p hp
  rw [← hmin] at hc
  let y := L *ᵥ u+J *ᵥ r
  have same : M *ᵥ y=M *ᵥ x := by
    funext i
    obtain ⟨i,rfl⟩ := split.surjective i
    have el := congrFun (coreLift u) i
    have er := congrFun (residualLift r) i
    change (M *ᵥ (L *ᵥ u+J *ᵥ r)) (split i)=(M *ᵥ x) (split i)
    rw [Matrix.mulVec_add,Pi.add_apply]
    change ((M *ᵥ (L *ᵥ u)) ∘ split) i+((M *ᵥ (J *ᵥ r)) ∘ split) i=_
    rw [el,er]
    cases i with
    | inl i =>
      simp only [Sum.elim_inl,Pi.zero_apply,add_zero]
      exact (congrFun hs i).trans (congrFun (coreProjection x) i).symm
    | inr i =>
      simp only [Sum.elim_inr,Pi.zero_apply,zero_add]
      rfl
  refine ⟨y,same,?_⟩
  have cwt : (weight (A *ᵥ p) : ℝ)≤weight (M *ᵥ x) := by
    have H := weight_pull ((Function.Embedding.inl : C ↪ C ⊕ R).trans split.toEmbedding) (M *ᵥ x)
    change weight ((M *ᵥ x) ∘ split ∘ Sum.inl)≤_ at H
    rw [coreProjection] at H
    exact_mod_cast H
  have rwt : (weight r : ℝ)≤weight (M *ᵥ x) := by
    exact_mod_cast weight_pull ((Function.Embedding.inr : R ↪ C ⊕ R).trans split.toEmbedding) (M *ᵥ x)
  have ywt : (weight y : ℝ)≤weight u*capL+weight r*capJ := by
    exact_mod_cast (weight_add (L *ᵥ u) (J *ᵥ r)).trans
      (Nat.add_le_add (CSSPhysicalTransfer.weight_support L lSup u) (CSSPhysicalTransfer.weight_support J jSup r))
  calc
    _ ≤ κ*((weight u : ℝ)*capL+weight r*capJ) := mul_le_mul_of_nonneg_left ywt hκ.le
    _ = capL*(κ*weight u)+(κ*capJ)*weight r := by ring
    _ ≤ capL*weight (M *ᵥ x)+(κ*capJ)*weight (M *ᵥ x) :=
      add_le_add (mul_le_mul_of_nonneg_left (hc.trans cwt) (by positivity))
        (mul_le_mul_of_nonneg_left rwt (by positivity))
    _ = _ := by ring

end Lift

theorem local_sound_of_representatives [Fintype U] (M : Matrix U P 𝔹) (ρ : ℕ)
    {κ : ℝ} (hκ : 0≤κ)
    (rep : ∀ x : P → 𝔹, weight x≤ρ → ∃ y, M *ᵥ y=M *ᵥ x ∧ κ*(weight y : ℝ)≤weight (M *ᵥ x)) :
    LocalSound M ρ κ := by
  intro x short
  obtain ⟨y,hy,h⟩ := rep x short
  have min : kernelDist (syndrome M) x≤weight y := by
    rw [min_syndrome_weight]
    exact Nat.sInf_le ⟨y,hy,rfl⟩
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast min) hκ).trans h

def readoutLoss (b capL capJ : ℕ) (κ : ℝ) : ℝ :=
  (capL+κ*capJ)*((2:ℝ)*b/(2:ℝ)^b)

theorem readoutLoss_pos (b capL capJ : ℕ) {κ : ℝ}
    (hk : 0<κ) (hb : 0<b) (hl : 0<capL) : 0<readoutLoss b capL capJ κ := by
  unfold readoutLoss
  positivity

theorem character_transfer {T : Type*} [Fintype T] (Idx : T → Type*) [∀ t, Fintype (Idx t)]
    [Fintype Q] [Fintype C] [Fintype R] [Fintype U]
    (pack : (Σ t, Idx t) ≃ U) (split : C ⊕ R ≃ U)
    (M : Matrix U P 𝔹) (A : Matrix C Q 𝔹) (E : Matrix Q P 𝔹)
    (L : Matrix P Q 𝔹) (J : Matrix P R 𝔹) (b capE capL capJ ρ₀ ρ : ℕ)
    (size : ∀ t, Fintype.card (Idx t)≤b)
    (eSup : CSSMatrixSupport.RowBound Eᵀ capE) (lSup : CSSMatrixSupport.RowBound Lᵀ capL)
    (jSup : CSSMatrixSupport.RowBound Jᵀ capJ)
    (projection : ∀ v, (M *ᵥ v) ∘ split ∘ Sum.inl=A *ᵥ (E *ᵥ v))
    (coreLift : ∀ v, (M *ᵥ (L *ᵥ v)) ∘ split=Sum.elim (A *ᵥ v) (0 : R → 𝔹))
    (residualLift : ∀ v, (M *ᵥ (J *ᵥ v)) ∘ split=Sum.elim (0 : C → 𝔹) v)
    {κ : ℝ} (hk : 0<κ) (hb : 0<b) (hl : 0<capL)
    (core : LocalSound A ρ₀ κ) (radii : ρ*capE≤ρ₀) :
    LocalSound (CSSCharacterRows.rows Idx b (M.submatrix pack id)) ρ (κ/readoutLoss b capL capJ κ) := by
  have pos := readoutLoss_pos b capL capJ hk hb hl
  apply local_sound_of_representatives _ _ (div_nonneg hk.le pos.le)
  intro x short
  obtain ⟨y,hy,hw⟩ := assembled_representative split M A E L J capE capL capJ ρ₀ ρ eSup lSup jSup
    projection coreLift residualLift hk core radii x short
  refine ⟨y,same_listed_syndrome Idx pack b M hy,?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ pos).mpr
  calc
    _ ≤ ((capL:ℝ)+κ*capJ) * (((2:ℝ)*b/(2:ℝ)^b) *
        weight (CSSCharacterRows.rows Idx b (M.submatrix pack id) *ᵥ x)) :=
      hw.trans (mul_le_mul_of_nonneg_left (syndrome_weight_from_rows Idx pack b size M x) (by positivity))
    _ = _ := by unfold readoutLoss; ring

/-- The radius-limited form of the representative argument in CSSSoundBand.
A realizable syndrome in this statement has given small initial representatives. -/
theorem local_energy_safe [Fintype U] [Fintype V]
    (H : Matrix U P 𝔹) (K : Matrix V P 𝔹) (ρ σ : ℕ) {κ cut : ℝ}
    (hk : 0<κ) (hx : LocalSound H ρ κ) (hz : LocalSound K σ κ)
    (x z : P → 𝔹) (shortX : weight x≤ρ) (shortZ : weight z≤σ)
    (low : (weight (H *ᵥ x) : ℝ)+weight (K *ᵥ z)≤cut) :
    SafeSwap.Safe (BinarySection.column (syndrome H)) (BinarySection.column (syndrome K))
      (cut/κ) (syndrome H x,syndrome K z) := by
  have x0 : (0:ℝ)≤weight (H *ᵥ x) := by positivity
  have z0 : (0:ℝ)≤weight (K *ᵥ z) := by positivity
  apply BinarySection.safe_of_kernel_dist
  · apply (le_div_iff₀ hk).mpr
    rw [mul_comm]
    exact (hx x shortX).trans (le_trans (le_add_of_nonneg_right z0) low)
  · apply (le_div_iff₀ hk).mpr
    rw [mul_comm]
    exact (hz z shortZ).trans (le_trans (le_add_of_nonneg_left x0) low)

end
end MemoryProofs.CSSLocalSyndrome

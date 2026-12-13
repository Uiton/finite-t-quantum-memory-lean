import MemoryProofs.CSSPairedEnergy
import MemoryProofs.PacketNativeFields
import MemoryProofs.NativeOrbitCollar

namespace MemoryProofs.CSSStaticHardware
open Matrix Finset MemoryProofs.Thermal MemoryProofs.SafeSwap MemoryProofs.PhysicalCNOT
open MemoryProofs.CSSPauliChecks MemoryProofs.NativeCNOTSupport MemoryProofs.NativeCNOTWork
open MemoryProofs.CSSPulseChart MemoryProofs.CSSPairedEnergy MemoryProofs.CSSSyndromeBasis
open MemoryProofs.PacketCheckReadout MemoryProofs.ModeTensor MemoryProofs.LogisticLocal
open MemoryProofs.CSSPhysicalReadout (bit)
open scoped Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {I X Z : Type*} [Fintype I] [DecidableEq I]
local notation "Sites" => Bool × I
local notation "Fields" => Sites × Axis
local notation "Checks" => (X × Bool) ⊕ (Z × Bool)

private theorem lift_chart (A : Mat (Sites → Bool)) :
    chart I (pulseLift A)=chartFromBool Sites A := by
  ext u v
  change A (nativeToBool I ((qubitChart I).symm u)) (nativeToBool I ((qubitChart I).symm v))=_
  simp only [nativeToBool,Equiv.trans_apply,Equiv.apply_symm_apply,
    Matrix.reindexAlgEquiv_apply,Matrix.reindex_apply,Matrix.submatrix_apply]

private theorem adjoint (A : Mat (Sites → Bool)) : (pulseLift A)ᴴ=pulseLift Aᴴ := by
  ext; rfl

def insertSite (i : Sites) (A : Mat Bool) := pulseLift (localOp i A)

theorem insertion_norm (i : Sites) (A : Mat Bool) : ‖insertSite i A‖ ≤ ‖A‖ :=
  (DecodedMovingPath.reindex_norm_le (nativeToBool I).symm _).trans
    (PacketNativeFields.local_norm i A)

theorem insertion_support (i : Sites) (A : Mat Bool) :
    chart I (insertSite i A) ∈ PacketSupport.algebra CNOT.Bit {i} := by
  rw [insertSite,lift_chart]
  have eq : chartFromBool Sites (localOp i A)=
      localOp i (Matrix.reindexAlgEquiv ℂ ℂ bitEquiv A) := by
    have tensor (f : Sites → Mat Bool) : chartFromBool Sites (ModeTensor.tensor f)=
        ModeTensor.tensor (fun j => Matrix.reindexAlgEquiv ℂ ℂ bitEquiv (f j)) := by
      ext; rfl
    rw [localOp,tensor,localOp]
    apply congrArg ModeTensor.tensor
    funext j
    split <;> simp
  rw [eq]
  exact PacketSupport.site _ (mem_singleton_self _) _

def location : Sites ⊕ Fields → Sites := Sum.elim id Prod.fst

variable (rx : X → CNOT.Bits I) (rz : Z → CNOT.Bits I)
local notation "R₁" => fun a : X × Bool => bankRow (Prod.snd a) (rx (Prod.fst a))
local notation "R₂" => fun a : Z × Bool => bankRow (Prod.snd a) (rz (Prod.fst a))

def support (c : Checks) := patch (Function.Embedding.refl Sites) (CSSPauliChecks.row R₁ R₂ c)

private def origin : Checks → X ⊕ Z := Sum.elim (Sum.inl ∘ Prod.fst) (Sum.inr ∘ Prod.fst)
private def bank : Checks → Bool := Sum.elim Prod.snd Prod.snd

omit [DecidableEq I] in
theorem support_iff (c : Checks) (i : Sites) :
    i ∈ support rx rz c ↔ i.1 = bank c ∧ CSSPauliChecks.row rx rz (origin c) i.2 ≠ 0 := by
  rw [support,← Function.Embedding.refl_apply Sites i,chip_mem_patch]
  cases c <;> simp [bank,origin,CSSPauliChecks.row,bankRow]

variable [Fintype X] [Fintype Z]
structure Geometry (width q : ℕ) : Prop where
  nonzero : ∀ c, ∃ i, CSSPauliChecks.row rx rz c i ≠ 0
  positive : 1 ≤ width
  weight : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ width
  incidence : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ q

variable {width q : ℕ} (G : Geometry rx rz width q)
include G in
omit [DecidableEq I] in
theorem support_count (c : Checks) : (support rx rz c).card ≤ width := by
  refine le_trans ?_ (G.weight (origin c))
  apply card_le_card_of_injOn Prod.snd
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,((support_iff _ _ _ _).mp hi).2⟩
  · intro i hi j hj eq
    exact Prod.ext (((support_iff _ _ _ _).mp hi).1.trans
      ((support_iff _ _ _ _).mp hj).1.symm) eq


include G in
theorem degree_count (i : Sites) : (NativeSpinRates.siteChecks (support rx rz) i).card ≤ q := by
  refine le_trans ?_ (G.incidence i.2)
  apply card_le_card_of_injOn origin
  · intro c hc
    exact mem_filter.mpr ⟨mem_univ _,((support_iff _ _ _ _).mp (mem_filter.mp hc).2).2⟩
  · intro c hc d hd eq
    have same := ((support_iff _ _ _ _).mp (mem_filter.mp hc).2).1.symm.trans
      ((support_iff _ _ _ _).mp (mem_filter.mp hd).2).1
    rcases c with ⟨x,b⟩|⟨z,b⟩ <;> rcases d with ⟨y,a⟩|⟨w,a⟩ <;>
      simp [origin,bank] at same eq ⊢ <;> exact ⟨eq,same⟩

variable (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
local notation "C" => labeledBasis R₁ R₂ (paired_orth rx rz orth)

def energyBit (c : Checks) (i : Space I) : ℝ :=
  if checkBit (rowMap R₁) (rowMap R₂) ((C).label (nativeToBool I i)) c ≠ 0 then 1 else 0

def op (c : Checks) := pulseLift (penalty (CSSDecodedPauli.chipCheck R₁ R₂ c))

theorem diagonalize (c : Checks) :
    (pulseLift (C).U)ᴴ * op rx rz c * pulseLift (C).U =
      Diagonal.realDiag (energyBit rx rz orth c) := by
  let f (i : Sites → Bool) : ℝ :=
    if checkBit (rowMap R₁) (rowMap R₂) ((C).label i) c ≠ 0 then 1 else 0
  have sign : penalty (CSSDecodedPauli.chipCheck R₁ R₂ c)*(C).U=(C).U*Diagonal.realDiag f := by
    simpa only [checkProjector,if_true,f,bit,decide_eq_true_iff] using
      projector_action (CSSDecodedPauli.chipCheck R₁ R₂ c) (C).U
        (fun x => bit (rowMap R₁) (rowMap R₂) ((C).label x) c) ((C).checkAction c) true
  have eq : (C).Uᴴ * penalty (CSSDecodedPauli.chipCheck R₁ R₂ c) * (C).U=Diagonal.realDiag f := by
    rw [Matrix.mul_assoc,sign,← Matrix.mul_assoc,(C).iso,Matrix.one_mul]
  rw [adjoint,op]
  unfold pulseLift
  rw [← map_mul,← map_mul,eq]
  ext i j
  simp [Matrix.reindexAlgEquiv_apply,Matrix.reindex_apply,Matrix.submatrix_apply,
    Diagonal.realDiag,Matrix.diagonal_apply,f,energyBit]

theorem lifted_unit : (pulseLift (C).U)ᴴ * pulseLift (C).U = 1 := by
  rw [adjoint]
  unfold pulseLift
  rw [← map_mul,(C).iso,map_one]

theorem total_energy :
    pullAlg (pulseLift (C).U) (lifted_unit rx rz orth) (energyMatrix (seedRows rx rz)) =
      Diagonal.realDiag (∑ c, energyBit rx rz orth c) := by
  have sum : energyMatrix (seedRows rx rz) = ∑ c, op rx rz c := by
    rw [← paired_energy]
    simp only [CSSPacketSchedule.chipEnergy,pulseLift,map_sum,op]
  rw [sum,map_sum]
  have each (c : Checks) : pullAlg (pulseLift (C).U) (lifted_unit rx rz orth) (op rx rz c) =
      Diagonal.realDiag (energyBit rx rz orth c) := diagonalize rx rz orth c
  simp only [each]
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.sum_apply,Diagonal.realDiag,Finset.sum_apply]
  · simp [Matrix.sum_apply,Diagonal.realDiag,Matrix.diagonal_apply,h]

omit [Fintype X] [Fintype Z] in
theorem check_local (c : Checks) :
    chart I (op rx rz c) ∈ PacketSupport.algebra CNOT.Bit (support rx rz c) := by
  rw [op,lift_chart,penalty,map_smul,map_sub,map_one]
  exact (PacketSupport.algebra CNOT.Bit (support rx rz c)).smul_mem ((PacketSupport.algebra CNOT.Bit (support rx rz c)).sub_mem
    (PacketSupport.algebra CNOT.Bit (support rx rz c)).one_mem (check_support (CSSPauliChecks.row R₁ R₂ c) (axis c))) _

/-- The one-bank CSS incidence and the physical two-by-two spin matrices
determine every field of the static CNOT hardware. -/
def hardware (G : Geometry rx rz width q) (A : Sites ⊕ Fields → Mat Bool)
    (herm : ∀ l, (A l)ᴴ=A l) :
    Hardware I Sites Fields Checks (X ⊕ Z) where
  rows := seedRows rx rz
  css := seeds_orth rx rz orth
  V := pulseLift (C).U
  unit := lifted_unit rx rz orth
  ops := op rx rz
  e := energyBit rx rz orth
  basis := diagonalize rx rz orth
  total := total_energy rx rz orth
  checkLow := by intros; unfold energyBit; split <;> simp
  checkHigh := by intros; unfold energyBit; split <;> simp
  site := fun l => insertSite (location l) (A l)
  siteHerm := by intro l; rw [insertSite,adjoint,local_adjoint,herm]
  checkPatch := support rx rz
  sitePatch := fun l => {location l}
  checkSupport := check_local rx rz
  siteSupport := fun l => insertion_support _ _
  checkNonempty := by
    intro c
    obtain ⟨i,hi⟩ := G.nonzero (origin c)
    exact ⟨(bank c,i),(support_iff _ _ _ _).mpr ⟨rfl,hi⟩⟩
  q := q
  width := width
  incidence := degree_count rx rz G
  checkWidth := support_count rx rz G
  siteWidth := fun _ => by simpa using G.positive

theorem zero_column : ∃ a, ∑ c, energyBit rx rz orth c a = 0 := by
  obtain ⟨i,hi⟩ := CSSSyndromeCount.label_onto R₁ R₂ C 0
  refine ⟨(nativeToBool I).symm i, sum_eq_zero ?_⟩
  intro c _
  cases c <;> simp [energyBit,hi,checkBit]

end
end MemoryProofs.CSSStaticHardware

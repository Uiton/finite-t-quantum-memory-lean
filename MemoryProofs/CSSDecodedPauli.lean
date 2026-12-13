import MemoryProofs.CSSJointBasis

namespace MemoryProofs.CSSDecodedPauli
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPauliChecks MemoryProofs.LogisticLocal MemoryProofs.PacketContactNorm
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {I X Z N : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
  [Fintype N] [DecidableEq N]
variable (rx : X → Bits I) (rz : Z → Bits I)

abbrev syndromeType := (rowMap rx).range × (rowMap rz).range

local notation "Syn" => syndromeType rx rz

def chipCheck (c : X ⊕ Z) : Mat (I → Bool) :=
  check (Function.Embedding.refl I) (CSSPauliChecks.row rx rz c) (axis c)

def raw (p : I × Axis) : Mat (I → Bool) := ModeTensor.localOp p.1 (spin p.2)

theorem raw_herm (p : I × Axis) : (raw p)ᴴ=raw p := by
  simp only [raw,ModeTensor.local_adjoint,spin_herm]

theorem raw_square (p : I × Axis) : raw p*raw p=1 := by
  simp only [raw,ModeTensor.localOp,ModeTensor.mul,← ModeTensor.one]
  apply congrArg ModeTensor.tensor
  funext i
  by_cases h : p.1=i <;> simp [h,spin_square]

omit [Fintype N] [DecidableEq N] in
/-- The bare check transports each Pauli with exactly the character of
that check's proposed syndrome shift. -/
theorem check_pauli_sign (p : I × Axis) (c : X ⊕ Z) :
    chipCheck rx rz c*raw p =
      PhysicalCNOT.sign (checkBit (rowMap rx) (rowMap rz) (shift rx rz p) c) • (raw p*chipCheck rx rz c) := by
  let H := rowMap rx
  let K := rowMap rz
  let site := Function.Embedding.refl I
  let f := factor site (CSSPauliChecks.row rx rz c) (axis c)
  by_cases zero : checkBit H K (shift rx rz p) c=0
  · have no : ¬(CSSPauliChecks.row rx rz c p.1 ≠ 0 ∧ p.2 ≠ axis c) := by
      intro both
      have h := (changed_iff rx rz p c).mpr both
      exact (mem_filter.mp h).2 zero
    have commute : f p.1*spin p.2=spin p.2*f p.1 := by
      by_cases h : p.1 ∈ patch site (CSSPauliChecks.row rx rz c)
      · have ne := (chip_mem_patch site _ p.1).mp h
        have same : p.2=axis c := not_ne_iff.mp (fun other => no ⟨ne,other⟩)
        simp [f,factor,h,same]
      · simp [f,factor,h]
    change ModeTensor.tensor f*ModeTensor.localOp p.1 (spin p.2) =
      PhysicalCNOT.sign (checkBit H K (shift rx rz p) c) •
        (ModeTensor.localOp p.1 (spin p.2)*ModeTensor.tensor f)
    rw [zero,PhysicalCNOT.sign_zero,one_smul]
    simp only [ModeTensor.localOp,ModeTensor.mul]
    apply congrArg ModeTensor.tensor
    funext i
    by_cases eq : p.1=i
    · subst i
      simpa only [if_pos rfl] using commute
    · simp [eq]
  · have changed : c ∈ changedChecks H K (shift rx rz p) := mem_filter.mpr ⟨mem_univ _,zero⟩
    have anti := tensor_anticommute_at f p.1 (spin p.2) (flipped_factor_anticommute site rx rz p c changed)
    have eq := (congrArg Neg.neg anti).symm
    change ModeTensor.tensor f*ModeTensor.localOp p.1 (spin p.2) =
      PhysicalCNOT.sign (checkBit H K (shift rx rz p) c) •
        (ModeTensor.localOp p.1 (spin p.2)*ModeTensor.tensor f)
    simpa only [PhysicalCNOT.sign,if_neg zero,neg_one_smul,neg_neg] using eq

/-- The physical Pauli expressed on the complete chip eigenbasis. -/
def decoded (U : Matrix (I → Bool) N ℂ) (p : I × Axis) : Mat N := Uᴴ*raw p*U

omit [Fintype N] [DecidableEq N] in
theorem decoded_herm (U : Matrix (I → Bool) N ℂ) (p : I × Axis) :
    (decoded U p)ᴴ=decoded U p := by
  simp only [decoded,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,raw_herm,
    Matrix.mul_assoc]

theorem decoded_unitary (U : Matrix (I → Bool) N ℂ) (iso : Uᴴ*U=1) (onto : U*Uᴴ=1) (p : I × Axis) :
    (decoded U p)ᴴ*decoded U p=1 := by
  rw [decoded_herm]
  unfold decoded
  calc
    _ = Uᴴ*raw p*(U*Uᴴ)*raw p*U := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [onto,Matrix.mul_one,Matrix.mul_assoc (Uᴴ : Matrix N _ ℂ),raw_square,
      Matrix.mul_one,iso]

omit [DecidableEq N] in
theorem decoded_action (U : Matrix (I → Bool) N ℂ) (onto : U*Uᴴ=1) (p : I × Axis) :
    raw p*U=U*decoded U p := by
  unfold decoded
  rw [← Matrix.mul_assoc U,← Matrix.mul_assoc U,onto,Matrix.one_mul]

private theorem sign_injective : Function.Injective PhysicalCNOT.sign := by
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num [PhysicalCNOT.sign] at h ⊢

private theorem sign_cast (a : ZMod 2) :
    (PacketCheckReadout.sign (decide (a ≠ 0)):ℂ)=PhysicalCNOT.sign a := by
  by_cases zero : a=0 <;> simp [PacketCheckReadout.sign,PhysicalCNOT.sign,zero]

/-- All nonzero matrix elements follow the actual CSS shift, with no
restriction on the action between the two logical multiplicity spaces. -/
theorem decoded_shift (U : Matrix (I → Bool) N ℂ) (label : N → Syn)
    (checks : ∀ c, chipCheck rx rz c*U=U*Diagonal.realDiag
      (fun x => PacketCheckReadout.sign (CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (label x) c)))
    (p : I × Axis) (y x : N) (nz : decoded U p y x ≠ 0) :
    label y=label x+shift rx rz p := by
  have bits (c : X ⊕ Z) : checkBit (rowMap rx) (rowMap rz) (label y) c =
      checkBit (rowMap rx) (rowMap rz) (label x+shift rx rz p) c := by
    let v (n : N) := PacketCheckReadout.sign (CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (label n) c)
    let D := Diagonal.realDiag v
    let C := chipCheck rx rz c
    let s := PhysicalCNOT.sign (checkBit (rowMap rx) (rowMap rz) (shift rx rz p) c)
    have move : C*U=U*D := checks c
    have hC : Cᴴ=C := check_herm _ _ _
    have hD : Dᴴ=D := by simp [D,Diagonal.realDiag,Matrix.diagonal_conjTranspose,Complex.star_def]
    have adj : Uᴴ*C=D*Uᴴ := by
      simpa only [Matrix.conjTranspose_mul,hC,hD] using congrArg Matrix.conjTranspose move
    have signRel : C*raw p=s • (raw p*C) := check_pauli_sign rx rz p c
    have rel : D*decoded U p=s • (decoded U p*D) := calc
      _ = (Uᴴ*C*raw p)*U := by simp only [decoded,Matrix.mul_assoc,adj]
      _ = s • (Uᴴ*raw p*(C*U)) := by
        rw [Matrix.mul_assoc Uᴴ,signRel,Matrix.mul_smul,Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [move]; simp only [decoded,Matrix.mul_assoc]
    have entry := congrFun (congrFun rel y) x
    simp only [D,Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul] at entry
    have cancel : (v y:ℂ)=s*(v x:ℂ) := by
      apply mul_right_cancel₀ nz
      linear_combination (norm := ring) entry
    apply sign_injective
    rw [checkBit_add,PhysicalCNOT.sign_add]
    simpa only [v,s,CSSPhysicalReadout.bit,sign_cast,mul_comm] using cancel
  apply Prod.ext
  · apply Subtype.ext
    funext i
    exact bits (.inl i)
  · apply Subtype.ext
    funext i
    exact bits (.inr i)

end
end MemoryProofs.CSSDecodedPauli

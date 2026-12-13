import MemoryProofs.CSSContactBounds

namespace MemoryProofs.CSSPauliChecks
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.LogisticLocal MemoryProofs.PacketSupport
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

abbrev Bit := ZMod 2

def zSpin : Mat Bool := Matrix.diagonal (fun b => if b then -1 else 1)

def spin : Axis → Mat Bool
  | .X => PrivatePacket.flip
  | .Y => Complex.I • (PrivatePacket.flip*zSpin)
  | .Z => zSpin

theorem spin_herm (a : Axis) : (spin a)ᴴ=spin a := by
  ext i j
  cases a <;> cases i <;> cases j <;>
    norm_num [spin,zSpin,PrivatePacket.flip,Matrix.conjTranspose_apply,Matrix.smul_apply,
      Matrix.mul_apply,Fintype.univ_bool,Matrix.diagonal_apply,Complex.star_def]

theorem spin_square (a : Axis) : spin a*spin a=1 := by
  ext i j
  cases a <;> cases i <;> cases j <;>
    norm_num [spin,zSpin,PrivatePacket.flip,Matrix.smul_apply,Matrix.mul_apply,
      Fintype.univ_bool,Matrix.diagonal_apply,Matrix.one_apply,Complex.I_mul_I]

theorem spin_anticommute (a b : Axis) (different : a ≠ b) : spin a*spin b= -(spin b*spin a) := by
  ext i j
  cases a <;> cases b <;> cases i <;> cases j <;>
    norm_num [spin,zSpin,PrivatePacket.flip,Matrix.neg_apply,Matrix.smul_apply,Matrix.mul_apply,
      Fintype.univ_bool,Matrix.diagonal_apply,Complex.I_mul_I] at different ⊢

variable {I X Z Y : Type*}

def rowMap [Fintype I] (rows : X → Bits I) : Bits I →+ Bits X where
  toFun v x := ∑ i, rows x i*v i
  map_zero' := by funext x; simp
  map_add' := by intro a b; funext x; simp [mul_add,sum_add_distrib]

@[simp] theorem rowMap_apply [Fintype I] (rows : X → Bits I) (v : Bits I) (x : X) :
    rowMap rows v x=∑ i, rows x i*v i := rfl

theorem row_column [Fintype I] [DecidableEq I] (rows : X → Bits I) (i : I) (x : X) :
    rowMap rows (Pi.single i 1) x=rows x i := by
  simp [Pi.single_apply,mul_ite]

def row (rx : X → Bits I) (rz : Z → Bits I) : X ⊕ Z → Bits I := Sum.elim rx rz

def axis (c : X ⊕ Z) : Axis := c.elim (fun _ => .X) (fun _ => .Z)

/-- A Pauli's syndrome increment is the appropriate pair of binary
columns, with both columns used for a Y proposal. -/
def shift [Fintype I] [DecidableEq I] (rx : X → Bits I) (rz : Z → Bits I) (p : I × Axis) :
    (rowMap rx).range × (rowMap rz).range :=
  (⟨rowMap rx (Pi.single p.1 (SafeSwap.zbit p.2 : Bit)), ⟨_,rfl⟩⟩,
   ⟨rowMap rz (Pi.single p.1 (SafeSwap.xbit p.2 : Bit)), ⟨_,rfl⟩⟩)

theorem changed_iff [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
    (rx : X → Bits I) (rz : Z → Bits I) (p : I × Axis) (c : X ⊕ Z) :
    c ∈ changedChecks (rowMap rx) (rowMap rz) (shift rx rz p) ↔
      row rx rz c p.1 ≠ 0 ∧ p.2 ≠ axis c := by
  obtain ⟨i,a⟩ := p
  cases c <;> cases a <;>
    simp [changedChecks,checkBit,shift,row,axis,SafeSwap.xbit,SafeSwap.zbit,Pi.single_apply,mul_ite]

variable [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]

def patch (chip : I ↪ Y) (r : Bits I) : Finset Y :=
  (univ.filter (fun i => r i ≠ 0)).map chip

def factor (chip : I ↪ Y) (r : Bits I) (a : Axis) (y : Y) : Mat Bool :=
  if y ∈ patch chip r then spin a else 1

def check (chip : I ↪ Y) (r : Bits I) (a : Axis) : Op Y Bool :=
  ModeTensor.tensor (factor chip r a)

omit [DecidableEq I] [Fintype Y] [DecidableEq Y] in
theorem chip_mem_patch (chip : I ↪ Y) (r : Bits I) (i : I) :
    chip i ∈ patch chip r ↔ r i ≠ 0 := by simp [patch]

omit [DecidableEq I] in
theorem check_herm (chip : I ↪ Y) (r : Bits I) (a : Axis) : (check chip r a)ᴴ=check chip r a := by
  rw [check,ModeTensor.adjoint]
  apply congrArg ModeTensor.tensor
  funext y
  by_cases h : y ∈ patch chip r <;> simp [factor,h,spin_herm]

omit [DecidableEq I] in
theorem check_square (chip : I ↪ Y) (r : Bits I) (a : Axis) : check chip r a*check chip r a=1 := by
  rw [check,ModeTensor.mul,← ModeTensor.one]
  apply congrArg ModeTensor.tensor
  funext y
  by_cases h : y ∈ patch chip r <;> simp [factor,h,spin_square]

omit [DecidableEq I] in
private theorem tensor_patch (s : Finset Y) (a : Axis) :
    ModeTensor.tensor (fun y => if y ∈ s then spin a else 1) ∈ algebra Bool s := by
  induction s using Finset.induction_on with
  | empty => simpa [ModeTensor.one] using (algebra Bool (∅ : Finset Y)).one_mem
  | insert y s hy ih =>
    have eq : ModeTensor.tensor (fun z => if z ∈ insert y s then spin a else 1) =
        ModeTensor.localOp y (spin a)*ModeTensor.tensor (fun z => if z ∈ s then spin a else 1) := by
      rw [ModeTensor.localOp,ModeTensor.mul]
      apply congrArg ModeTensor.tensor
      funext z
      by_cases hv : y=z
      · subst z
        simp [hy]
      · simp [hv,Ne.symm hv]
    rw [eq]
    exact (algebra Bool _).mul_mem (PacketSupport.site y (mem_insert_self ..) _)
      (PacketSupport.mono (subset_insert _ _) ih)

omit [DecidableEq I] in
theorem check_local (chip : I ↪ Y) (r : Bits I) (a : Axis) :
    check chip r a ∈ algebra Bool (patch chip r) :=
  tensor_patch _ _

omit [Fintype Y] in
/-- The Pauli at the anchor anticommutes with the tensor factor
exactly when its CSS syndrome bit changes. -/
theorem flipped_factor_anticommute [Fintype X] [Fintype Z]
    (chip : I ↪ Y) (rx : X → Bits I) (rz : Z → Bits I) (p : I × Axis) (c : X ⊕ Z)
    (changed : c ∈ changedChecks (rowMap rx) (rowMap rz) (shift rx rz p)) :
    spin p.2*factor chip (row rx rz c) (axis c) (chip p.1)=
      -(factor chip (row rx rz c) (axis c) (chip p.1)*spin p.2) := by
  obtain ⟨nz,ne⟩ := (changed_iff rx rz p c).mp changed
  rw [factor,if_pos ((chip_mem_patch chip _ _).mpr nz)]
  exact spin_anticommute _ _ ne

omit [DecidableEq I] in
private theorem same_axis_comm (chip : I ↪ Y) (a : Axis) (r s : Bits I) :
    Commute (check chip r a) (check chip s a) := by
  show _*_ = _*_
  simp only [check,ModeTensor.mul]
  apply congrArg ModeTensor.tensor
  funext y
  by_cases hr : y ∈ patch chip r <;> by_cases hs : y ∈ patch chip s <;> simp [factor,hr,hs]

omit [DecidableEq I] in
/-- Opposite CSS rows commute when their binary dot product vanishes. -/
theorem opposite_axis_comm (chip : I ↪ Y) (r s : Bits I)
    (orth : (∑ i, r i*s i)=0) : Commute (check chip r .X) (check chip s .Z) := by
  classical
  let d (y : Y) : Bit := if y ∈ patch chip r ∧ y ∈ patch chip s then 1 else 0
  have bits (b : Bit) : b=0 ∨ b=1 := by
    fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  have coord (i : I) : d (chip i)=r i*s i := by
    rcases bits (r i) with hr|hr <;> rcases bits (s i) with hs|hs <;>
      simp [d,chip_mem_patch,hr,hs]
  have total : (∑ y, d y)=0 := by
    calc
      _ = ∑ y ∈ (univ : Finset I).map chip, d y := by
        symm
        apply sum_subset (subset_univ _)
        intro y _ out
        have absent : y ∉ patch chip r := by
          intro hy
          obtain ⟨i,_,rfl⟩ := mem_map.mp hy
          exact out (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
        simp [d,absent]
      _ = ∑ i, r i*s i := by rw [Finset.sum_map]; simp only [Function.Embedding.coeFn_mk,coord]
      _ = 0 := orth
  show _*_ = _*_
  simp only [check,ModeTensor.mul]
  ext x y
  simp only [ModeTensor.tensor]
  have entry (i : Y) :
      (factor chip r .X i * factor chip s .Z i) (x i) (y i) =
        PhysicalCNOT.sign (d i) * (factor chip s .Z i * factor chip r .X i) (x i) (y i) := by
    by_cases hr : i ∈ patch chip r <;> by_cases hs : i ∈ patch chip s
    · have eq := congrFun (congrFun (spin_anticommute .X .Z (by decide)) (x i)) (y i)
      simpa [factor,d,hr,hs,PhysicalCNOT.sign,Matrix.neg_apply] using eq
    · simp [factor,d,hr,hs]
    · simp [factor,d,hr,hs]
    · simp [factor,d,hr,hs]
  have signs (S : Finset Y) : (∏ i ∈ S, PhysicalCNOT.sign (d i))=
      PhysicalCNOT.sign (∑ i ∈ S, d i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [prod_insert hi,sum_insert hi,ih,PhysicalCNOT.sign_add]
  simp_rw [entry]
  rw [Finset.prod_mul_distrib,signs,total,PhysicalCNOT.sign_zero,one_mul]

omit [DecidableEq I] in
theorem checks_comm (chip : I ↪ Y) (rx : X → Bits I) (rz : Z → Bits I)
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0) (a b : X ⊕ Z) :
    Commute (check chip (row rx rz a) (axis a)) (check chip (row rx rz b) (axis b)) := by
  cases a with
  | inl x =>
    cases b with
    | inl y => exact same_axis_comm chip .X _ _
    | inr z => exact opposite_axis_comm chip _ _ (orth x z)
  | inr z =>
    cases b with
    | inl x => exact (opposite_axis_comm chip _ _ (orth x z)).symm
    | inr w => exact same_axis_comm chip .Z _ _

end
end MemoryProofs.CSSPauliChecks

import MemoryProofs.CSSPulseChart

namespace MemoryProofs.CSSPairedEnergy

open Matrix Finset MemoryProofs.Thermal MemoryProofs.SafeSwap MemoryProofs.PhysicalCNOT
open MemoryProofs.CSSPauliChecks MemoryProofs.NativeCNOTSupport MemoryProofs.LocalPauliExpansion
open MemoryProofs.CSSPulseChart
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Sites" => Bool × I
local notation "Bit" => CNOT.Bit

/-- Put the same binary mask on either physical bank. -/
def bankRow (b : Bool) (w : CNOT.Bits I) : CNOT.Bits Sites :=
  fun x => if x.1=b then w x.2 else 0

def parity (w : CNOT.Bits I) : CNOT.Bits I →+ Bit :=
  (Pi.evalAddMonoidHom (fun _ : Unit => Bit) ()).comp (rowMap (fun _ : Unit => w))

private theorem chart_lift (A : Mat (Sites → Bool)) :
    chart I (pulseLift A)=chartFromBool Sites A := by
  ext u v
  change A (nativeToBool I ((qubitChart I).symm u)) (nativeToBool I ((qubitChart I).symm v))=_
  simp only [nativeToBool,Equiv.trans_apply,Equiv.apply_symm_apply,
    Matrix.reindexAlgEquiv_apply,Matrix.reindex_apply,Matrix.submatrix_apply]

private theorem tensor_index (f : Sites → Mat Bool) :
    chartFromBool Sites (ModeTensor.tensor f)=
      ModeTensor.tensor (fun i => Matrix.reindexAlgEquiv ℂ ℂ bitEquiv (f i)) := by
  ext u v
  rfl

private theorem site_x :
    Matrix.reindexAlgEquiv ℂ ℂ bitEquiv (spin .X)=
      mono (fun c : Bit => c+1) (fun _ => 1) := by
  ext u v
  fin_cases u <;> fin_cases v <;> norm_num [bitEquiv,Matrix.reindexAlgEquiv_apply,
    Matrix.reindex_apply,Matrix.submatrix_apply,spin,PrivatePacket.flip,mono,
    ZMod.val_zero,ZMod.val_one,show (1:Bit)+1=0 by decide]

private theorem site_z :
    Matrix.reindexAlgEquiv ℂ ℂ bitEquiv (spin .Z)=zMat := by
  ext u v
  fin_cases u <;> fin_cases v <;> norm_num [bitEquiv,Matrix.reindexAlgEquiv_apply,
    Matrix.reindex_apply,Matrix.submatrix_apply,spin,zSpin,zMat,mono,sign,
    ZMod.val_zero,ZMod.val_one,Matrix.diagonal_apply]

omit [DecidableEq I] in
private theorem tensor_monomial (f : Sites → Bit → Bit) (a : Sites → Bit → ℂ) :
    ModeTensor.tensor (fun x => mono (f x) (a x))=
      mono (fun u x => f x (u x)) (fun u => ∏ x, a x (u x)) := by
  ext u v
  by_cases h : v=fun x => f x (u x)
  · subst v
    simp [ModeTensor.tensor,mono]
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    rw [mono,if_neg h,ModeTensor.tensor]
    exact prod_eq_zero (mem_univ x) (by simp [mono,hx])

private theorem nonzero_one (v : Bit) (h : v≠0) : v=1 := by
  fin_cases v <;> first | contradiction | rfl

/-- The original X-check tensor equals the native row of the rectangular
CNOT Hamiltonian on the same bank. -/
theorem actual_x_check (b : Bool) (w : CNOT.Bits I) :
    pulseLift (check (Function.Embedding.refl Sites) (bankRow b w) .X)=stabilizer b (.X w) := by
  apply (chart I).injective
  rw [chart_lift,check,tensor_index,stabilizer,chart_mono]
  have localEq (i : Sites) :
      Matrix.reindexAlgEquiv ℂ ℂ bitEquiv (factor (Function.Embedding.refl Sites) (bankRow b w) .X i)=
        mono (fun c => c+bankRow b w i) (fun _ => 1) := by
    rw [factor]
    have member : i ∈ patch (Function.Embedding.refl Sites) (bankRow b w) ↔
        bankRow b w i≠0 := chip_mem_patch (Function.Embedding.refl Sites) _ _
    simp only [member]
    by_cases zero : bankRow b w i=0
    · simp only [zero,ne_eq,not_true_eq_false,if_false,map_one,add_zero]
      exact (mono_id (D := Bit)).symm
    · rw [if_pos zero,site_x,nonzero_one _ zero]
  simp only [localEq,tensor_monomial,prod_const_one,Function.comp_apply,amp]
  apply congrArg₂ mono _ rfl
  funext u i
  obtain ⟨bank,j⟩ := i
  cases b <;> cases bank <;>
    simp [bankRow,qubitChart,action,Pi.add_apply]

private theorem parity_sign (w v : CNOT.Bits I) :
    sign (parity w v)=∏ i, sign (w i*v i) := by
  change sign (∑ i, w i*v i)=_
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih => rw [sum_insert hi,prod_insert hi,sign_add,ih]

/-- The original Z-check tensor equals the native parity character of
the rectangular CNOT Hamiltonian on the same bank. -/
theorem actual_z_check (b : Bool) (w : CNOT.Bits I) :
    pulseLift (check (Function.Embedding.refl Sites) (bankRow b w) .Z)=stabilizer b (.Z (parity w)) := by
  apply (chart I).injective
  rw [chart_lift,check,tensor_index,stabilizer,chart_mono]
  have localEq (i : Sites) :
      Matrix.reindexAlgEquiv ℂ ℂ bitEquiv (factor (Function.Embedding.refl Sites) (bankRow b w) .Z i)=
        mono id (fun c => sign (bankRow b w i*c)) := by
    rw [factor]
    have member : i ∈ patch (Function.Embedding.refl Sites) (bankRow b w) ↔
        bankRow b w i≠0 := chip_mem_patch (Function.Embedding.refl Sites) _ _
    simp only [member]
    by_cases zero : bankRow b w i=0
    · simp only [zero,ne_eq,not_true_eq_false,if_false,map_one,zero_mul,sign_zero]
      exact (mono_id (D := Bit)).symm
    · rw [if_pos zero,site_z,nonzero_one _ zero]
      simp [zMat]
  simp only [localEq,tensor_monomial,id_eq,Function.comp_apply,action,Equiv.apply_symm_apply,amp]
  apply congrArg₂ mono
  · funext u
    exact ((qubitChart I).apply_symm_apply u).symm
  · funext u
    simp only [Function.comp_apply,amp]
    rw [parity_sign,Fintype.prod_prod_type]
    cases b <;> simp [bankRow,qubitChart,Fintype.univ_bool]

variable {X Z : Type*} [Fintype X] [Fintype Z]

def seedRows (rx : X → CNOT.Bits I) (rz : Z → CNOT.Bits I) : X ⊕ Z → Seed I :=
  Sum.elim (fun x => .X (rx x)) (fun z => .Z (parity (rz z)))

omit [DecidableEq I] [Fintype X] [Fintype Z] in
theorem paired_orth (rx : X → CNOT.Bits I) (rz : Z → CNOT.Bits I)
    (ortho : ∀ x z, ∑ i, rx x i*rz z i=0) :
    ∀ a : X × Bool, ∀ b : Z × Bool,
      ∑ i : Sites, bankRow a.2 (rx a.1) i*bankRow b.2 (rz b.1) i=0 := by
  rintro ⟨x,c⟩ ⟨z,b⟩
  rw [Fintype.sum_prod_type]
  cases c <;> cases b <;> simp [bankRow,Fintype.univ_bool,ortho]

omit [DecidableEq I] [Fintype X] [Fintype Z] in
theorem seeds_orth (rx : X → CNOT.Bits I) (rz : Z → CNOT.Bits I)
    (ortho : ∀ x z, ∑ i, rx x i*rz z i=0) :
    ∀ a b, Orth (seedRows rx rz a) (seedRows rx rz b) := by
  intro a b
  cases a <;> cases b <;> simp [seedRows,Orth,parity,ortho,mul_comm]

private theorem lift_penalty (U : Mat (Sites → Bool)) :
    pulseLift (penalty U)=penalty (pulseLift U) := by
  simp only [pulseLift,penalty,map_smul,map_sub,map_one]

/-- The two-bank occupied-check sum in the collision representation
is exactly the stationary part of the physical rotating CNOT generator. -/
theorem paired_energy (rx : X → CNOT.Bits I) (rz : Z → CNOT.Bits I) :
    pulseLift (CSSPacketSchedule.chipEnergy
      (fun a : X × Bool => bankRow a.2 (rx a.1))
      (fun b : Z × Bool => bankRow b.2 (rz b.1))) =
      energyMatrix (seedRows rx rz) := by
  have lifted (f : ((X × Bool) ⊕ (Z × Bool)) → Mat (Sites → Bool)) :
      pulseLift (∑ c, f c)=∑ c, pulseLift (f c) :=
    map_sum (Matrix.reindexAlgEquiv ℂ ℂ (nativeToBool I).symm) _ _
  rw [CSSPacketSchedule.chipEnergy,lifted]
  simp [lift_penalty,energyMatrix,CheckGate.H,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.univ_bool,sum_insert,
    sum_singleton,mem_singleton,Bool.false_eq_true,not_false_eq_true,PhysicalCNOT.P,
    PhysicalCNOT.Q,seedRows,Sum.elim_inl,Sum.elim_inr,copied,Bool.not_true,Bool.not_false,
    CSSDecodedPauli.chipCheck,CSSPauliChecks.row,CSSPauliChecks.axis,Sum.elim_inl,Sum.elim_inr,
    actual_x_check,actual_z_check,add_comm]

end
end MemoryProofs.CSSPairedEnergy

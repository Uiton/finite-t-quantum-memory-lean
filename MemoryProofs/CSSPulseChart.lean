import MemoryProofs.LocalPauliExpansion
import MemoryProofs.CSSDecoderOrbit

namespace MemoryProofs.CSSPulseChart

open Matrix MemoryProofs.Thermal MemoryProofs.SafeSwap MemoryProofs.NativeCNOTSupport
open MemoryProofs.LocalPauliExpansion MemoryProofs.PhysicalCNOT MemoryProofs.CSSPauliChecks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The collision tensor uses Bool qubits and the transversal generator uses
binary field coordinates. Both use computational zero for false. -/
def bitEquiv : Bool ≃ CNOT.Bit where
  toFun b := if b then 1 else 0
  invFun b := decide (b≠0)
  left_inv := by intro b; cases b <;> decide
  right_inv := by intro b; fin_cases b <;> decide

def siteChart (X : Type*) : (X → Bool) ≃ (X → CNOT.Bit) :=
  Equiv.piCongrRight (fun _ => bitEquiv)

abbrev chartFromBool (X : Type*) [Fintype X] [DecidableEq X] :=
  Matrix.reindexAlgEquiv ℂ ℂ (siteChart X)

private def bitSpin : Axis → Mat CNOT.Bit
  | .X => xMat
  | .Y => Complex.I • (xMat*zMat)
  | .Z => zMat

private theorem bit_spin (a : Axis) :
    Matrix.reindexAlgEquiv ℂ ℂ bitEquiv (spin a)=bitSpin a := by
  have hx : Matrix.reindexAlgEquiv ℂ ℂ bitEquiv PrivatePacket.flip=xMat := by
    ext u v
    fin_cases u <;> fin_cases v <;> norm_num [bitEquiv,Matrix.reindexAlgEquiv_apply,
      Matrix.reindex_apply,Matrix.submatrix_apply,PrivatePacket.flip,xMat,mono,
      ZMod.val_zero,ZMod.val_one]
  have hz : Matrix.reindexAlgEquiv ℂ ℂ bitEquiv zSpin=zMat := by
    ext u v
    fin_cases u <;> fin_cases v <;> norm_num [bitEquiv,Matrix.reindexAlgEquiv_apply,
      Matrix.reindex_apply,Matrix.submatrix_apply,zSpin,zMat,mono,sign,
      ZMod.val_zero,ZMod.val_one,Matrix.diagonal_apply]
  cases a <;> simp only [spin,bitSpin,map_smul,map_mul,hx,hz]

private theorem chart_tensor {X : Type*} [Fintype X] [DecidableEq X] (f : X → Mat Bool) :
    chartFromBool X (ModeTensor.tensor f)=
      ModeTensor.tensor (fun i => Matrix.reindexAlgEquiv ℂ ℂ bitEquiv (f i)) := by
  ext u v
  simp only [Matrix.reindexAlgEquiv_apply,Matrix.reindex_apply,Matrix.submatrix_apply,ModeTensor.tensor]
  apply Finset.prod_congr rfl
  intro i _
  rfl

private theorem chart_local {X : Type*} [Fintype X] [DecidableEq X] (i : X) (a : Axis) :
    chartFromBool X (ModeTensor.localOp i (spin a))=ModeTensor.localOp i (bitSpin a) := by
  unfold ModeTensor.localOp
  rw [chart_tensor]
  apply congrArg ModeTensor.tensor
  funext j
  by_cases h : i=j
  · simp only [if_pos h]
    exact bit_spin a
  · simpa only [if_neg h] using (Matrix.reindexAlgEquiv ℂ ℂ bitEquiv).map_one

private theorem local_mul {X : Type*} [Fintype X] [DecidableEq X] (i : X)
    (A B : Mat CNOT.Bit) :
    ModeTensor.localOp i A*ModeTensor.localOp i B=ModeTensor.localOp i (A*B) := by
  unfold ModeTensor.localOp
  rw [ModeTensor.mul]
  apply congrArg ModeTensor.tensor
  funext j
  by_cases h : i=j <;> simp [h]

private theorem local_smul {X : Type*} [Fintype X] [DecidableEq X] (i : X)
    (c : ℂ) (A : Mat CNOT.Bit) :
    c • ModeTensor.localOp i A=ModeTensor.localOp i (c • A) := by
  ext u v
  have peel (B : Mat CNOT.Bit) :
      ModeTensor.localOp i B u v =
        B (u i) (v i) * ∏ j ∈ (Finset.univ.erase i), (1 : Mat CNOT.Bit) (u j) (v j) := by
    unfold ModeTensor.localOp ModeTensor.tensor
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1.symm]
  simp only [Matrix.smul_apply,smul_eq_mul,peel,mul_assoc]

/-- Each of the three actual physical Pauli fields has the same operator
in the CSS decoder's Bool frame and the native CNOT frame. This includes
the Pauli Y phase, which is used for arbitrary three-axis disorder. -/
theorem actual_pauli {I : Type*} [Fintype I] [DecidableEq I]
    (p : (Bool × I) × Axis) :
    chart I (DecodedCNOT.pauli p)=chartFromBool (Bool × I) (CSSDecodedPauli.raw p) := by
  obtain ⟨i,a⟩ := p
  rw [CSSDecodedPauli.raw,chart_local]
  cases a
  · exact chart_x i
  · obtain ⟨b,j⟩ := i
    change chart I (Complex.I • (DecodedCNOT.pauli ((b,j),.X)*DecodedCNOT.pauli ((b,j),.Z)))=
      ModeTensor.localOp (b,j) (Complex.I • (xMat*zMat))
    rw [map_smul,map_mul,chart_x,chart_z,local_mul,local_smul]
  · exact chart_z i

/-- A bare CSS check has exactly its row support after the coordinate
change to the native pulse tensor algebra. -/
theorem check_support {X : Type*} [Fintype X] [DecidableEq X]
    (r : CNOT.Bits X) (a : Axis) :
    chartFromBool X (check (Function.Embedding.refl X) r a) ∈
      PacketSupport.algebra CNOT.Bit (patch (Function.Embedding.refl X) r) := by
  rw [check,chart_tensor]
  apply tensor_supported
  intro i hi
  simp only [factor,if_neg hi,map_one]

def nativeToBool (I : Type*) : Space I ≃ (Bool × I → Bool) :=
  (qubitChart I).trans (siteChart (Bool × I)).symm

def pulseLift {I : Type*} [Fintype I] [DecidableEq I] (W : Mat (Bool × I → Bool)) :
    Mat (Space I) :=
  Matrix.reindexAlgEquiv ℂ ℂ (nativeToBool I).symm W

/-- The physical coordinates of a rectangular decoder may be changed
while keeping its logical and syndrome coordinates fixed. -/
def decoderLift {I N : Type*} (U : Matrix (Bool × I → Bool) N ℂ) :
    Matrix (Space I) N ℂ := U.submatrix (nativeToBool I) id

theorem actual_pauli_lift {I : Type*} [Fintype I] [DecidableEq I]
    (p : (Bool × I) × Axis) :
    DecodedCNOT.pauli p=pulseLift (CSSDecodedPauli.raw p) := by
  apply (chart I).injective
  rw [actual_pauli]
  ext u v
  change CSSDecodedPauli.raw p ((siteChart (Bool × I)).symm u) ((siteChart (Bool × I)).symm v) =
    CSSDecodedPauli.raw p (nativeToBool I ((qubitChart I).symm u))
      (nativeToBool I ((qubitChart I).symm v))
  simp [nativeToBool]

/-- Reindexing the physical rows of a decoder preserves every entry of
a decoded operator, hence also the actual energy collar. -/
theorem decoder_lift_coordinates {I N : Type*} [Fintype I] [DecidableEq I] [Fintype N]
    (U : Matrix (Bool × I → Bool) N ℂ) (W : Mat (Bool × I → Bool)) :
    (decoderLift U)ᴴ*pulseLift W*decoderLift U=Uᴴ*W*U := by
  let e := nativeToBool I
  change (U.submatrix e (Equiv.refl N))ᴴ * W.submatrix e e *
    U.submatrix e (Equiv.refl N)=_
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv Uᴴ W (Equiv.refl N) e e,
    Matrix.submatrix_mul_equiv (Uᴴ*W) U (Equiv.refl N) e (Equiv.refl N)]
  rfl

/-- The decoder is unitary in the native CNOT coordinates whenever it
is unitary in the exact collision coordinates. -/
theorem decoder_lift_unitary {I N : Type*} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    (U : Matrix (Bool × I → Bool) N ℂ) (hleft : Uᴴ*U=1) (hright : U*Uᴴ=1) :
    (decoderLift U)ᴴ*decoderLift U=1 ∧ decoderLift U*(decoderLift U)ᴴ=1 := by
  let e := nativeToBool I
  change (U.submatrix e (Equiv.refl N))ᴴ*U.submatrix e (Equiv.refl N)=1 ∧
    U.submatrix e (Equiv.refl N)*(U.submatrix e (Equiv.refl N))ᴴ=1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv Uᴴ U (Equiv.refl N) e (Equiv.refl N),hleft,
    Matrix.submatrix_mul_equiv U Uᴴ e (Equiv.refl N) e,hright,
    Matrix.submatrix_one_equiv]
  exact ⟨rfl,Matrix.submatrix_one_equiv e⟩

/-- Operational correction and subsequent Pauli expansions can use
exactly the same decoder on the two physical descriptions. -/
theorem decoded_pauli {I N : Type*} [Fintype I] [DecidableEq I] [Fintype N]
    (U : Matrix (Bool × I → Bool) N ℂ) (p : (Bool × I) × Axis) :
    (decoderLift U)ᴴ*DecodedCNOT.pauli p*decoderLift U=
      Uᴴ*CSSDecodedPauli.raw p*U := by
  rw [actual_pauli_lift,decoder_lift_coordinates]

end
end MemoryProofs.CSSPulseChart

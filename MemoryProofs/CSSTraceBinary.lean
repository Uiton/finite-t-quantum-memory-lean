import MemoryProofs.CSSQuotientChecks
import MemoryProofs.CSSWindowCoordinates
import MemoryProofs.GJBinaryHomology
import Mathlib.RingTheory.Trace.Basic

namespace MemoryProofs.CSSTraceBinary
open Matrix CSSQuotientChecks CSSDegreeHomology
open GJBinaryHomology (binaryWindow)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

local notation "𝔹" => ZMod 2
variable {F S I J L : Type*} [Field F] [Algebra 𝔹 F] [Fintype S] [DecidableEq S]
  (b : Basis S 𝔹 F)

def encode (I : Type*) : (I → F) ≃ₗ[𝔹] (I × S → 𝔹) where
  toFun v p := b.equivFun (v p.1) p.2
  invFun v i := b.equivFun.symm (fun s => v (i,s))
  left_inv v := by
    funext i
    exact b.equivFun.symm_apply_apply (v i)
  right_inv v := by
    funext p
    rcases p with ⟨i,s⟩
    exact congrFun (b.equivFun.apply_symm_apply (fun t => v (i,t))) s
  map_add' v w := by funext p; simp
  map_smul' a v := by funext p; simp

theorem encode_mulVec [Fintype I] (M : Matrix J I F) (v : I → F) :
    binary b M *ᵥ encode b I v = encode b J (M *ᵥ v) := by
  funext p
  rcases p with ⟨j,r⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,encode,LinearEquiv.coe_mk,
    AddEquiv.coe_mk,binary,Basis.equivFun_apply,map_sum,Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (Algebra.leftMulMatrix_mulVec_repr b (M j i) (v i)) r

section Dual
variable [FiniteDimensional 𝔹 F] [Algebra.IsSeparable 𝔹 F]

def dual : Basis S 𝔹 F :=
  (Algebra.traceForm 𝔹 F).dualBasis (traceForm_nondegenerate 𝔹 F) b

theorem dual_pair (i j : S) :
    Algebra.trace 𝔹 F (dual b i * b j) = if j=i then 1 else 0 :=
  LinearMap.BilinForm.apply_dualBasis_left (Algebra.traceForm 𝔹 F)
    (traceForm_nondegenerate 𝔹 F) b i j

theorem dual_repr (x : F) (i : S) :
    (dual b).repr x i=Algebra.trace 𝔹 F (x*b i) :=
  LinearMap.BilinForm.dualBasis_repr_apply (Algebra.traceForm 𝔹 F)
    (traceForm_nondegenerate 𝔹 F) b x i

theorem dual_involution : dual (dual b)=b :=
  LinearMap.BilinForm.dualBasis_dualBasis (Algebra.traceForm 𝔹 F)
    (traceForm_nondegenerate 𝔹 F)
    (fun x y => by simp only [RingHom.id_apply,Algebra.traceForm_apply,mul_comm x y]) b

theorem primal_repr (x : F) (i : S) :
    b.repr x i=Algebra.trace 𝔹 F (x*dual b i) := by
  simpa only [dual_involution] using dual_repr (dual b) x i

/-- The multiplication blocks of the field transpose use the trace-dual
basis. This is the bitwise transpose on physical qubit coordinates. -/
theorem dual_transpose (M : Matrix J I F) :
    binary (dual b) Mᵀ=(binary b M)ᵀ := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp only [binary,Matrix.transpose_apply,Algebra.leftMulMatrix_eq_repr_mul]
  rw [dual_repr,primal_repr,mul_right_comm]

theorem scalar_dot (x z : F) :
    (∑ i, (dual b).repr z i*b.repr x i)=Algebra.trace 𝔹 F (z*x) := by
  conv_rhs => rw [← b.sum_repr x]
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.mul_smul_comm,map_smul,dual_repr,smul_eq_mul,mul_comm]

theorem trace_dot [Fintype I] (x z : I → F) :
    dotProduct (encode (dual b) I z) (encode b I x)=Algebra.trace 𝔹 F (dotProduct z x) := by
  simp only [dotProduct,Fintype.sum_prod_type,encode,LinearEquiv.coe_mk,AddEquiv.coe_mk,
    Basis.equivFun_apply,scalar_dot,map_sum]

end Dual

section Window
variable [Fintype I] [Fintype J] [Fintype L] [CharP F 2]
  (a : Matrix J I F) (d : Matrix L J F) (sq : d*a=0)

def fieldWindow : Window F (I → F) (J → F) (L → F) :=
  ⟨Matrix.toLin' a,Matrix.toLin' d,by
    rw [← Matrix.toLin'_mul,sq,map_zero]⟩

def checkWindow : Window 𝔹 (I × S → 𝔹) (J × S → 𝔹) (L × S → 𝔹) :=
  ⟨Matrix.toLin' (binary b a),Matrix.toLin' (binary b d),by
    rw [← Matrix.toLin'_mul,binary_mul,sq]
    have z : binary b (0 : Matrix L I F) = 0 := by
      ext i j
      simp [binary]
    rw [z,map_zero]⟩

def binaryHomology :
    Homology (checkWindow b a d sq) ≃ₗ[𝔹] Homology (binaryWindow (fieldWindow a d sq)) :=
  (CSSWindowCoordinates.homologyIn _ _ (encode b I) (encode b J) (encode b L)
    (encode_mulVec b a) (encode_mulVec b d)).symm

end Window
end
end MemoryProofs.CSSTraceBinary

import MemoryProofs.CSSBinaryDistance
import MemoryProofs.CSSSoundBand
import MemoryProofs.CSSBlockSupport
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace MemoryProofs.CSSPhysicalTransfer
open Matrix Finset CSSBinaryDistance CSSPauliChecks Barrier
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000

local notation "𝔹" => ZMod 2

variable {I J R S T : Type*} [Fintype I] [Fintype J]

private theorem vecWeight_eq {X : Type*} [Fintype X] (v : X → 𝔹) :
    CSSBlockSupport.vectorWeight v=Barrier.weight v := by
  unfold CSSBlockSupport.vectorWeight Barrier.weight
  congr 1
  ext i
  simp

theorem weight_support [Fintype R] (M : Matrix R I 𝔹) {m : ℕ}
    (h : CSSMatrixSupport.RowBound Mᵀ m) (v : I → 𝔹) :
    Barrier.weight (M *ᵥ v)≤Barrier.weight v*m := by
  simpa only [vecWeight_eq] using
    CSSBlockSupport.vector_support M h v (le_rfl : CSSBlockSupport.vectorWeight v≤_)

theorem rowMap_matrix (M : Matrix R I 𝔹) (v : I → 𝔹) :
    rowMap M v=M *ᵥ v := rfl

omit [Fintype I] in
/-- In binary coordinates an image of the transposed check matrix
is a list sum of actual rows, with repetitions allowed. -/
theorem image_iff_rows [Fintype R] (M : Matrix R I 𝔹) (x : I → 𝔹) :
    (∃ v : R → 𝔹, Mᵀ *ᵥ v=x) ↔ ∃ rows : List R, (rows.map M).sum=x := by
  constructor
  · rintro ⟨v,rfl⟩
    let s := univ.filter (fun r => v r=1)
    refine ⟨s.toList,?_⟩
    rw [Finset.sum_map_toList]
    funext i
    simp only [mulVec,dotProduct,transpose_apply]
    rw [sum_filter,Finset.sum_apply]
    apply sum_congr rfl
    intro r _
    generalize v r=z
    fin_cases z <;> simp
  · rintro ⟨rows,rfl⟩
    induction rows with
    | nil => exact ⟨0,mulVec_zero _⟩
    | cons r rows ih =>
      obtain ⟨v,h⟩ := ih
      refine ⟨Pi.single r 1+v,?_⟩
      rw [Matrix.mulVec_add,h,List.map_cons,List.sum_cons,Matrix.mulVec_single_one]
      rfl

/-- Transport a binary stabilizer image along an equality of check
kernels. The proof applies to row lists with arbitrary redundancy. -/
theorem transpose_image_of_kernel_le [Fintype R] [Fintype S]
    (M : Matrix R I 𝔹) (N : Matrix S I 𝔹)
    (same : ∀ x, N *ᵥ x=0 → M *ᵥ x=0) (v : R → 𝔹) :
    ∃ t : S → 𝔹, Nᵀ *ᵥ t=Mᵀ *ᵥ v := by
  let L (s : S) : (I → 𝔹) →ₗ[𝔹] 𝔹 := (LinearMap.proj s).comp N.mulVecLin
  let x := Mᵀ *ᵥ v
  let Mx : Matrix Unit I 𝔹 := fun _ => x
  let K : (I → 𝔹) →ₗ[𝔹] 𝔹 := (LinearMap.proj ()).comp Mx.mulVecLin
  have incl : (⨅ s, LinearMap.ker (L s))≤LinearMap.ker K := by
    intro y hy
    have H := (Submodule.mem_iInf _).mp hy
    have ny : N *ᵥ y=0 := by
      funext s
      exact H s
    change dotProduct (Mᵀ *ᵥ v) y=0
    rw [← Matrix.vecMul_transpose Mᵀ v,Matrix.transpose_transpose,← Matrix.dotProduct_mulVec,
      same y ny,dotProduct_zero]
  obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun 𝔹).mp (mem_span_of_iInf_ker_le_ker incl)
  refine ⟨c,?_⟩
  funext i
  have e := congrArg (fun f : (I → 𝔹) →ₗ[𝔹] 𝔹 => f (Pi.single i 1)) h
  change (∑ s, c s • L s) (Pi.single i 1)=K (Pi.single i 1) at e
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,L,K,Mx,LinearMap.comp_apply,LinearMap.proj_apply,
    Matrix.mulVecLin_apply,Matrix.mulVec_single_one,smul_eq_mul] at e
  simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm (N _ _)] using e

/-- The transfer has to detect triviality modulo the physical
stabilizers on cycles. Its support bound alone supplies no such test. -/
theorem distance_of_projection [Fintype R] [Fintype S] [Fintype T]
    (check : Matrix R I 𝔹) (stab : Matrix S I 𝔹)
    (coreCheck : Matrix T J 𝔹) {V : Type*} [Fintype V] (coreStab : Matrix V J 𝔹)
    (project : Matrix J I 𝔹) (s h₀ h₁ : ℕ)
    (bounded : CSSMatrixSupport.RowBound projectᵀ s)
    (pos : 0<s) (limit : h₁*s≤h₀)
    (closed : ∀ x, check *ᵥ x=0 → coreCheck *ᵥ (project *ᵥ x)=0)
    (reflects : ∀ x, check *ᵥ x=0 → (∃ y, coreStabᵀ *ᵥ y=project *ᵥ x) →
      ∃ w, stabᵀ *ᵥ w=x)
    (core : Distance coreCheck coreStab h₀) :
    Distance check stab h₁ := by
  intro x zero short
  rw [rowMap_matrix] at zero
  have wt := weight_support project bounded x
  have small : Barrier.weight (project *ᵥ x)<h₀ :=
    lt_of_le_of_lt wt ((Nat.mul_lt_mul_of_pos_right short pos).trans_le limit)
  obtain ⟨rows,h⟩ := core _ (by rw [rowMap_matrix]; exact closed x zero) small
  exact (image_iff_rows stab x).mp (reflects x zero ((image_iff_rows coreStab _).mpr ⟨rows,h⟩))

end
end MemoryProofs.CSSPhysicalTransfer

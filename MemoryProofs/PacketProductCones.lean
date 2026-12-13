import MemoryProofs.LocalPauliExpansion
import MemoryProofs.CSSJointBasis
import MemoryProofs.PacketStreamCharge

namespace MemoryProofs.PacketProductCones
open Matrix Finset MemoryProofs.Thermal MemoryProofs.ResonantPackets
open MemoryProofs.PacketThermalReturn MemoryProofs.PacketSupport MemoryProofs.PacketOperatorClock
open MemoryProofs.LocalPauliExpansion (tensorsOn patch_tensor_span)
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def siteSum (e : J → Bool → ℝ) (x : J → Bool) : ℝ := ∑ j, e j (x j)

/-- Boltzmann weights of independent qubit energies factor over sites. -/
theorem probability_siteSum (e : J → Bool → ℝ) (β : ℝ) (x : J → Bool) :
    probability (siteSum e) β x = ∏ j, probability (e j) β (x j) := by
  have prod (y : J → Bool) : Real.exp (-β*siteSum e y)=∏ j, Real.exp (-β*e j (y j)) := by
    rw [siteSum,mul_sum,Real.exp_sum]
  simp only [probability,prod,Fintype.prod_sum,Finset.prod_div_distrib]

def compress (e : J → Bool → ℝ) (β : ℝ) : Op (I ⊕ J) Bool →ₗ[ℂ] Mat (I → Bool) :=
  (compressLinear (siteSum e) β).comp
    (Matrix.reindexAlgEquiv ℂ ℂ (CSSJointBasis.split I J)).toAlgHom.toLinearMap

def siteAverage (e : Bool → ℝ) (β : ℝ) (D : Mat Bool) : ℂ :=
  ∑ x, (probability e β x:ℂ)*D x x

private theorem avg_one (e : Bool → ℝ) (β : ℝ) : siteAverage e β 1=1 := by
  unfold siteAverage
  simp only [Matrix.one_apply_eq,mul_one,← Complex.ofReal_sum,probabilities_sum,Complex.ofReal_one]

/-- Compress a physical product matrix by averaging its packet
factors individually and keeping its chip factors. -/
theorem compress_tensor (e : J → Bool → ℝ) (β : ℝ) (A : I ⊕ J → Mat Bool) :
    compress (I := I) e β (ModeTensor.tensor A) =
      (∏ j, siteAverage (e j) β (A (.inr j))) • ModeTensor.tensor (fun i => A (.inl i)) := by
  change thermalCompress (siteSum e) β
    ((ModeTensor.tensor A).submatrix (CSSJointBasis.split I J).symm (CSSJointBasis.split I J).symm)=_
  rw [CSSJointBasis.tensor_split]
  ext x y
  simp only [thermalCompress,Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,
    probability_siteSum,Complex.ofReal_prod,ModeTensor.tensor,siteAverage]
  rw [Fintype.prod_sum,sum_mul]
  apply sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib]
  ring

/-- Averaging the bath removes its support and leaves only the sites
in the chip part of the original backward cone. -/
theorem compress_supported (e : J → Bool → ℝ) (β : ℝ) (s : Finset (I ⊕ J))
    (A : Op (I ⊕ J) Bool) (localA : A ∈ algebra Bool s) :
    compress e β A ∈ algebra Bool (univ.filter fun i => Sum.inl i ∈ s) := by
  let t := univ.filter fun i : I => Sum.inl i ∈ s
  refine Submodule.span_induction (p := fun U _ => compress e β U ∈ algebra Bool t)
    ?_ ?_ ?_ ?_ (patch_tensor_span s localA)
  · rintro U ⟨f,off,rfl⟩
    rw [compress_tensor]
    apply (algebra Bool t).smul_mem
    apply LocalPauliExpansion.tensor_supported
    intro i hi
    exact off _ (fun hit => hi (mem_filter.mpr ⟨mem_univ i,hit⟩))
  · change compress e β 0 ∈ algebra Bool t
    rw [map_zero]
    exact (algebra Bool t).zero_mem
  · intro U V _ _ hU hV
    rw [map_add]
    exact (algebra Bool t).add_mem hU hV
  · intro z U _ hU
    rw [map_smul]
    exact (algebra Bool t).smul_mem hU z

private theorem compress_tensor_mul (e : J → Bool → ℝ) (β : ℝ) (s t : Finset (I ⊕ J))
    (separate : ∀ j : J, Sum.inr j ∈ s → Sum.inr j ∉ t)
    (A B : I ⊕ J → Mat Bool) (ha : ∀ x, x ∉ s → A x=1) (hb : ∀ x, x ∉ t → B x=1) :
    compress e β (ModeTensor.tensor A*ModeTensor.tensor B) =
      compress e β (ModeTensor.tensor A)*compress e β (ModeTensor.tensor B) := by
  rw [ModeTensor.mul,compress_tensor,compress_tensor,compress_tensor,
    Matrix.smul_mul,Matrix.mul_smul,ModeTensor.mul,smul_smul,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  by_cases hs : Sum.inr j ∈ s
  · simp only [hb _ (separate _ hs),avg_one,Matrix.mul_one,mul_one]
  · simp only [ha _ hs,avg_one,Matrix.one_mul,one_mul]

/-- A product Gibbs packet compression is multiplicative across
operators with disjoint bath supports, even on a common chip. -/
theorem compress_product (e : J → Bool → ℝ) (β : ℝ) (s t : Finset (I ⊕ J))
    (separate : ∀ j : J, Sum.inr j ∈ s → Sum.inr j ∉ t)
    (A B : Op (I ⊕ J) Bool) (ha : A ∈ algebra Bool s) (hb : B ∈ algebra Bool t) :
    compress e β (A*B)=compress e β A*compress e β B := by
  refine Submodule.span_induction₂ (p := fun U V _ _ =>
    compress e β (U*V)=compress e β U*compress e β V) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (patch_tensor_span s ha) (patch_tensor_span t hb)
  · rintro _ _ ⟨A,ha,rfl⟩ ⟨B,hb,rfl⟩
    exact compress_tensor_mul e β s t separate A B ha hb
  · intro V _
    simp
  · intro U _
    simp
  · intro a b c _ _ _ h k
    rw [Matrix.add_mul,map_add,h,k,map_add,Matrix.add_mul]
  · intro a b c _ _ _ h k
    rw [Matrix.mul_add,map_add,h,k,map_add,Matrix.mul_add]
  · intro a U V _ _ h
    rw [Matrix.smul_mul,map_smul,h,map_smul,Matrix.smul_mul]
  · intro a U V _ _ h
    rw [Matrix.mul_smul,map_smul,h,map_smul,Matrix.mul_smul]

theorem compress_one (e : J → Bool → ℝ) (β : ℝ) :
    compress (I := I) e β 1=1 := by
  rw [← ModeTensor.one (J := I ⊕ J), compress_tensor]
  simp only [avg_one,prod_const_one,one_smul,ModeTensor.one]

/-- The product Gibbs bath trace factors for a list of pulled-back test
effects whose bath portions are pairwise disjoint. -/
theorem compress_word {K : Type*} (e : J → Bool → ℝ) (β : ℝ)
    (A : K → Op (I ⊕ J) Bool) (patch : K → Finset (I ⊕ J)) (xs : List K)
    (localA : ∀ k, A k ∈ algebra Bool (patch k))
    (separate : xs.Pairwise (fun k l => ∀ j : J, Sum.inr j ∈ patch k → Sum.inr j ∉ patch l)) :
    compress e β (xs.map A).prod=(xs.map fun k => compress e β (A k)).prod := by
  classical
  induction xs with
  | nil => exact compress_one e β
  | cons k xs ih =>
    let s := xs.toFinset.biUnion patch
    have localTail : (xs.map A).prod ∈ algebra Bool s := by
      apply (algebra Bool s).list_prod_mem
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact PacketSupport.mono (fun j hj => mem_biUnion.mpr ⟨i,List.mem_toFinset.mpr hi,hj⟩) (localA i)
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp separate
    have sep (j : J) (hj : Sum.inr j ∈ patch k) : Sum.inr j ∉ s := by
      intro h
      obtain ⟨i,hi,hmem⟩ := mem_biUnion.mp h
      exact first i (List.mem_toFinset.mp hi) j hj hmem
    simp only [List.map_cons,List.prod_cons,
      compress_product e β (patch k) s sep _ _ (localA k) localTail, ih rest]

/-- On a fixed syndrome, the product outcome weight is the product of
the scalar one-cone outcome weights. The chip density may be coherent
within the entire syndrome subspace. -/
theorem sharp_word {K : Type*} (e : J → Bool → ℝ) (β : ℝ)
    (A : K → Op (I ⊕ J) Bool) (patch : K → Finset (I ⊕ J)) (xs : List K)
    (localA : ∀ k, A k ∈ algebra Bool (patch k))
    (separate : xs.Pairwise (fun k l => ∀ j : J, Sum.inr j ∈ patch k → Sum.inr j ∉ patch l))
    (P ρ : Mat (I → Bool)) (supported : P*ρ=ρ) (traceOne : ρ.trace=1)
    (p : K → ℝ) (scalar : ∀ k, compress e β (A k)*P=(p k:ℂ) • P) :
    Thermal.expect ρ (compress e β (xs.map A).prod)=(xs.map p).prod := by
  rw [compress_word e β A patch xs localA separate, Thermal.expect,Matrix.trace_mul_comm]
  have h (ys : List K) :
      (ys.map fun k => compress e β (A k)).prod * P = ((ys.map p).prod:ℂ) • P := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.prod_cons,Matrix.mul_assoc,ih,Matrix.mul_smul,scalar,
        smul_smul,Complex.ofReal_mul,mul_comm]
  have unroll :
      (xs.map fun k => compress e β (A k)).prod * ρ = ((xs.map p).prod:ℂ) • ρ := by
    rw [← supported,← Matrix.mul_assoc,h,Matrix.smul_mul,supported]
  rw [unroll,Matrix.trace_smul,smul_eq_mul,traceOne,mul_one,Complex.ofReal_re]

end
end MemoryProofs.PacketProductCones

import MemoryProofs.GJDualStalk

namespace MemoryProofs.GJDualAxis
open NumberField Matrix
open GJBase GJFaces GJFaceGeometry GJAnchoredFaces GJAnchoredFibers
open GJAnchoredBlocks GJAnchorFrames GJAnchorTensor GJAnchorLocalRetraction
open GJCoefficients GJRows GJStalk GJTensor GJVerticalMatrix
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type*} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (a : Table A ev n) (tw : Fin 4 → ℕ)
local notation "R" => At A ev a tw
local notation "F" => Coeff d
local notation "g" => localGrade A ev a tw

def top (v : (∀ i, R i) → F) : Prop :=
  ∀ x, (∃ i, g i (x i) ≠ 0) → v x=0

theorem output_grade (i : Fin 4) (x y : R i) (nz : axisDiff A ev a tw i x y≠0) :
    g i x=1 ∧ g i y=0 := by
  have h : FactorStep A ev a x.1 y.1 := by
    by_contra ne
    exact nz ((axis_value A ev a tw x y).trans (if_neg ne))
  exact ⟨if_neg h.1,if_pos h.2⟩

/-- On top input, the (i)th differential can only reach the layer
having a vertex in exactly direction (i). -/
theorem axis_output (v : (∀ i, R i) → F) (hv : top A ev a tw v)
    (i : Fin 4) (x : ∀ i, R i)
    (nz : (oneAxis (axisDiff A ev a tw) i *ᵥ v) x≠0) :
    g i (x i)=1 ∧ ∀ j, j≠i → g j (x j)=0 := by
  rw [axis_apply] at nz
  have term : ∃ y : R i, axisDiff A ev a tw i (x i) y * v (Function.update x i y)≠0 := by
    by_contra H
    push_neg at H
    exact nz (Finset.sum_eq_zero fun y _ => H y)
  obtain ⟨y,hy⟩ := term
  obtain ⟨hd,hv'⟩ := mul_ne_zero_iff.mp hy
  refine ⟨(output_grade A ev a tw i _ _ hd).1,?_⟩
  intro j hj
  by_contra ht
  exact hv' (hv _ ⟨j,by rwa [Function.update_of_ne hj]⟩)

/-- The local top kernel is the simultaneous kernel of the separate
weighted axis tests. Their one-vertex output layers are disjoint. -/
theorem top_tests (v : (∀ i, R i) → F) (hv : top A ev a tw v) :
    axesSum A ev a tw *ᵥ v=0 ↔
      ∀ i, oneAxis (axisDiff A ev a tw) i *ᵥ v=0 := by
  have entry (x : ∀ i, R i) : (axesSum A ev a tw *ᵥ v) x =
      ∑ i, (oneAxis (axisDiff A ev a tw) i *ᵥ v) x := by
    simp only [axesSum,Matrix.mulVec,dotProduct,Matrix.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  constructor
  · intro h i
    funext x
    by_contra ne
    have hi := axis_output A ev a tw v hv i x ne
    have hz := congrFun h x
    rw [entry,Finset.sum_eq_single i] at hz
    · exact ne hz
    · intro j _ hj
      by_contra nz
      have hj' := (axis_output A ev a tw v hv j x nz).2 i hj.symm
      rw [hi.1] at hj'
      exact Nat.one_ne_zero hj'
    · simp
  · intro h
    funext x
    rw [entry]
    simp only [h,Pi.zero_apply,Finset.sum_const_zero]

section Factor
variable (i : Fin 4) (b : Bool) (hb : shape A ev a i=some b)

attribute [local instance] GJAnchoredBlocks.neighborFinite

local notation "N" => Edges A ev a i b
local notation "M" => GJStalk.Index (fieldAt A i) (tw i) b
local notation "P" => Option (fieldAt A i)

def projectiveEncoder : Matrix P M F :=
  CSSProjectiveStalk.encoder (residueEmbedding A i) (GJStalk.twist (tw i) b)
    (degree (Fintype.card (fieldAt A i)) (tw i) b)

/-- The dual coordinate uses the same row weight as the encoder, on
the edge value before reindexing to the projective label. -/
def weightedCoordinates {X Y k : Type*} [Field k]
    (e : X ≃ Y) (w : X → k) (nz : ∀ x, w x≠0) : (X → k) ≃ₗ[k] (Y → k) where
  toFun v y := w (e.symm y)*v (e.symm y)
  invFun v x := (w x)⁻¹*v (e x)
  left_inv := by intro v; funext x; simp [← mul_assoc,nz x]
  right_inv := by intro v; funext y; simp [← mul_assoc,nz (e.symm y)]
  map_add' := by intro u v; funext y; exact mul_add _ _ _
  map_smul' := by intro c v; funext y; exact mul_left_comm _ _ _

theorem edge_weighted_test (w : N → F) (nz : ∀ x, w x≠0)
    (rows : ∀ x j, encoderAt A ev a i b (tw i) x j =
      w x * projectiveEncoder A tw i b (edgeChart A ev a i b x) j) (v : N → F) :
    (encoderAt A ev a i b (tw i))ᵀ *ᵥ v =
      (projectiveEncoder A tw i b)ᵀ *ᵥ weightedCoordinates (edgeChart A ev a i b) w nz v := by
  funext j
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,rows]
  rw [← (edgeChart A ev a i b).sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  simp only [weightedCoordinates,LinearEquiv.coe_mk,LinearMap.coe_mk,
    AddHom.coe_mk,Equiv.symm_apply_apply]
  ring

theorem edge_projective_dual :
    ∃ T : (N → F) ≃ₗ[F] (P → F), ∀ v,
      ((encoderAt A ev a i b (tw i))ᵀ *ᵥ v=0 ↔ (projectiveEncoder A tw i b)ᵀ *ᵥ T v=0) := by
  obtain ⟨w,nz,rows⟩ := encoderAt_factor A ev a i b (tw i)
  refine ⟨weightedCoordinates (edgeChart A ev a i b) w nz,fun v => ?_⟩
  rw [edge_weighted_test A ev a tw i b w nz rows]

/-- In a pinned direction the top-to-message test is the transpose
of the actual weighted encoder. -/
theorem message_test (v : R i → F) (j : M) :
    (axisDiff A ev a tw i *ᵥ v) (fromVertex A ev a tw i b hb j) =
      ((encoderAt A ev a i b (tw i))ᵀ *ᵥ
        fun w => v (fromEdge A ev a tw i b hb w)) j := by
  let e := fromStandard A ev a tw i b hb
  change ∑ t, axisDiff A ev a tw i (e (.inl j)) t * v t = _
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have he (t : M ⊕ N) : axisDiff A ev a tw i (e (.inl j)) (e t) =
      (contractionAt A ev a i b (tw i)).d (.inl j) t :=
    congrFun (congrFun (axis_matrix A ev a tw i b hb) (.inl j)) t
  simp only [Function.comp_apply,he,contractionAt_d,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]
  rfl


/-- A pinned-direction output of the whole tensor differential is
the projective dual test on that fiber, after weighting its edge values. -/
theorem pinned_axis_projective :
    ∃ T : (N → F) ≃ₗ[F] (P → F), ∀ (v : (∀ i, R i) → F) (x : ∀ i, R i) (j : M),
      (oneAxis (axisDiff A ev a tw) i *ᵥ v)
          (Function.update x i (fromVertex A ev a tw i b hb j)) =
        ((projectiveEncoder A tw i b)ᵀ *ᵥ T
          (fun w => v (Function.update x i (fromEdge A ev a tw i b hb w)))) j := by
  obtain ⟨w,nz,rows⟩ := encoderAt_factor A ev a i b (tw i)
  refine ⟨weightedCoordinates (edgeChart A ev a i b) w nz,fun v x j => ?_⟩
  rw [axis_apply]
  simp only [Function.update_self,Function.update_idem]
  change (axisDiff A ev a tw i *ᵥ (fun t => v (Function.update x i t)))
    (fromVertex A ev a tw i b hb j) = _
  rw [message_test A ev a tw i b hb,edge_weighted_test A ev a tw i b w nz rows]

end Factor

theorem fixed_direction (i : Fin 4) (h : shape A ev a i=none) :
    axisDiff A ev a tw i=0 := by
  ext x y
  rw [axis_value]
  have e := fixed_edge A ev a i h x.1
  have hs : factorShape A ev i x.1.val=none :=
    (congrArg (factorShape A ev i) e).trans (factorShape_frame A ev i _ _)
  rw [if_neg (fun step => step.1 hs),Matrix.zero_apply]


section ActualChart
variable (hn : 1 ≤ n) [Fintype (Table A ev n)]
local notation "S" => StalkIndex A ev (n:=n) tw
local notation "X" => Fiber A ev S a
attribute [local instance] GJAnchorTensor.upperFT GJAnchorTensor.tensorFiberFT

def normalizedCoordinates (v : X → F) : (∀ i, R i) → F :=
  (matrixOf A ev a hn tw true *ᵥ v) ∘ (chart A ev a hn tw).symm

theorem normalized_top (v : X → F) (hv : ∀ x : X, GJDualStalk.topGrade A ev tw x ≠ 0 → v x=0) :
    top A ev a tw (normalizedCoordinates A ev a tw hn v) := by
  intro x hx
  change (matrixOf A ev a hn tw true *ᵥ v) ((chart A ev a hn tw).symm x) = 0
  apply CSSTopKernel.mulVec_support
  intro y
  by_cases h : matrixOf A ev a hn tw true ((chart A ev a hn tw).symm x) y=0
  · exact Or.inl h
  · have eq := GJAnchorRetraction.matrix_support A ev a hn tw true _ y h
    refine Or.inr (hv y (fun z => ?_))
    have G := GJAnchorRetraction.grade_eq_of_upper A ev a hn tw _ y eq
    rw [GJAnchorRetraction.grade_formula A ev a hn tw y] at G
    change (∑ i, g i (chart A ev a hn tw ((chart A ev a hn tw).symm x) i)) =
      GJDualStalk.topGrade A ev tw y at G
    rw [Equiv.apply_symm_apply,z,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at G
    obtain ⟨i,hi⟩ := hx
    exact hi (G i (Finset.mem_univ i))

/-- The actual quotient boundary and the weighted projective tests
use the same top-cycle condition. -/
theorem actual_dual_tests (v : X → F) (hv : ∀ x : X, GJDualStalk.topGrade A ev tw x ≠ 0 → v x=0) :
    GJDualStalk.star A ev tw a *ᵥ v = 0 ↔
      ∀ i, oneAxis (axisDiff A ev a tw) i *ᵥ normalizedCoordinates A ev a tw hn v = 0 := by
  let U := matrixOf A ev a hn tw true
  let V := matrixOf A ev a hn tw false
  let D := GJDualStalk.star A ev tw a
  let e := chart A ev a hn tw
  let N := (axesSum A ev a tw).submatrix e e
  have h : U*D=N*U := GJAnchorTensor.conjugation A ev a hn tw
  have inv : V*U=1 := (matrix_inverse A ev a hn tw).2
  have vec : U *ᵥ (D *ᵥ v) = (axesSum A ev a tw *ᵥ normalizedCoordinates A ev a tw hn v) ∘ e := by
    rw [mulVec_mulVec,h,← mulVec_mulVec,submatrix_mulVec_equiv]
    rfl
  rw [← top_tests A ev a tw _ (normalized_top A ev a tw hn v hv)]
  constructor
  · intro eq
    have z : D *ᵥ v=0 := eq
    rw [z,mulVec_zero] at vec
    funext x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact (congrFun vec y).symm
  · intro z
    rw [z] at vec
    have tmp : U *ᵥ (D *ᵥ v)=0 := vec
    have r := congrArg (fun v => V *ᵥ v) tmp
    change V *ᵥ (U *ᵥ (D *ᵥ v)) = V *ᵥ 0 at r
    rw [mulVec_mulVec,inv,one_mulVec,mulVec_zero] at r
    exact r

end ActualChart

end
end MemoryProofs.GJDualAxis

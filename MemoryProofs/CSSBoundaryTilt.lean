import MemoryProofs.CSSConePauli
import MemoryProofs.PacketEnergyClosure
import MemoryProofs.CompressionReference

namespace MemoryProofs.CSSBoundaryTilt
open Matrix Finset Thermal Barrier SyndromeEnergy LogisticLocal CSSPauliChecks
open CSSDecodedPauli CSSSyndromeBasis CSSConePauli PacketCheckReadout CSSPhysicalReadout
open scoped Classical Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I X Z : Type*} [Fintype I] [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
variable [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "K" => I → Bool
local notation "rows" => CSSPauliChecks.row rx rz

def rowPatch (c : X ⊕ Z) : Finset I :=
  CSSPauliChecks.patch (Function.Embedding.refl I) (rows c)

omit [Fintype X] [Fintype Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem row_patch_mem (c : X ⊕ Z) (i : I) : i∈rowPatch rx rz c ↔ rows c i≠0 :=
  chip_mem_patch (Function.Embedding.refl I) (rows c) i

def violation (C : LabeledBasis rx rz) (c : X ⊕ Z) (i : K) : ℝ :=
  if checkBit (rowMap rx) (rowMap rz) (C.label i) c ≠ 0 then 1 else 0

omit [Fintype X] [Fintype Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem read_penalty (C : LabeledBasis rx rz) (c : X ⊕ Z) :
    C.U*Diagonal.realDiag (violation rx rz C c)*C.Uᴴ=PhysicalCNOT.penalty (chipCheck rx rz c) := by
  have sign : PhysicalCNOT.penalty (chipCheck rx rz c)*C.U =
      C.U*Diagonal.realDiag (violation rx rz C c) := by
    simpa only [checkProjector,if_true,violation,bit,decide_eq_true_iff] using
      projector_action (chipCheck rx rz c) C.U
        (fun x => bit (rowMap rx) (rowMap rz) (C.label x) c) (C.checkAction c) true
  rw [← sign,Matrix.mul_assoc,C.onto,Matrix.mul_one]

omit [Fintype X] [Fintype Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem chip_penalty_local (C : LabeledBasis rx rz) (c : X ⊕ Z) :
    C.U*Diagonal.realDiag (violation rx rz C c)*C.Uᴴ ∈ PacketSupport.algebra Bool (rowPatch rx rz c) := by
  rw [read_penalty rx rz C c]
  let alg := PacketSupport.algebra Bool (rowPatch rx rz c)
  change (2:ℂ)⁻¹ • (1-chipCheck rx rz c) ∈ alg
  exact alg.smul_mem (alg.sub_mem alg.one_mem
    (check_local (Function.Embedding.refl I) (rows c) (axis c))) _

omit [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem energy_eq (C : LabeledBasis rx rz) :
    (∑ c,violation rx rz C c)=fun i => penaltyEnergy (rowMap rx) (rowMap rz) (C.label i) := by
  funext i
  simp only [Finset.sum_apply,violation]
  exact (penalty_sum _ _ (C.label i)).symm

omit [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem patch_local (C : LabeledBasis rx rz) (b : ℕ)
    (degree : ∀ i, (NativeSpinRates.siteChecks (rowPatch rx rz) i).card≤b)
    (s : Finset I) (D : Mat K) (supported : D∈PacketSupport.algebra Bool s) :
    ContourSpinCost.Local (fun i => penaltyEnergy (rowMap rx) (rowMap rz) (C.label i))
      (b*(s.card:ℝ)) (readFrame rx rz C D) := by
  rw [← energy_eq rx rz C]
  change ContourSpinCost.Local _ _ (C.Uᴴ*D*(C.Uᴴ)ᴴ)
  rw [Matrix.conjTranspose_conjTranspose]
  exact PacketEnergyClosure.basis_local C.U C.iso (violation rx rz C) (rowPatch rx rz) b
    (chip_penalty_local rx rz C) (fun c i => by unfold violation; split <;> norm_num)
    (fun c i => by unfold violation; split <;> norm_num) degree s D supported

end
end MemoryProofs.CSSBoundaryTilt

namespace MemoryProofs.ContourSpinCost
open Matrix Thermal
open scoped Classical Kronecker
noncomputable section
set_option autoImplicit false

variable {J L : Type*} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq (J×L)]

/-- A register carried by an interaction adds no check energy. The
remote diagonal still commutes on the actual joint tensor. -/
theorem Local.tensor {e : J → ℝ} {b : ℝ} {D : Mat J}
    (h : Local e b D) (V : Mat L) :
    Local (e ∘ (Prod.fst : J×L → J)) b (D ⊗ₖ V) := by
  obtain ⟨near,far,split,pos,cap,remote⟩ := h
  refine ⟨near ∘ Prod.fst,far ∘ Prod.fst,?_,fun x => pos x.1,fun x => cap x.1,?_⟩
  · funext x
    exact congrFun split x.1
  have diag : Diagonal.realDiag (far ∘ (Prod.fst : J×L → J))=
      Diagonal.realDiag far ⊗ₖ (1:Mat L) := by
    ext ⟨i,a⟩ ⟨j,c⟩
    by_cases h : i=j
    · subst j
      by_cases e : a=c
      · subst c; simp [Diagonal.realDiag,Matrix.kronecker_apply]
      · have ne : (i,a)≠(i,c) := fun q => e (congrArg Prod.snd q)
        simp [Diagonal.realDiag,Matrix.kronecker_apply,Matrix.diagonal_apply,Matrix.one_apply,ne,e]
    · have ne : (i,a)≠(j,c) := fun q => h (congrArg Prod.fst q)
      simp [Diagonal.realDiag,Matrix.kronecker_apply,Matrix.diagonal_apply,h,ne]
  change Diagonal.realDiag (far ∘ Prod.fst)*(D ⊗ₖ V)=(D ⊗ₖ V)*Diagonal.realDiag (far ∘ Prod.fst)
  rw [diag,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,remote.eq]

end
end MemoryProofs.ContourSpinCost

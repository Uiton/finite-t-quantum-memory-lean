import MemoryProofs.PacketRestartBand
import MemoryProofs.PacketSwapExtraction
namespace MemoryProofs.PacketRestartClose
open Matrix Finset MemoryProofs.Thermal MemoryProofs.CarrierSwap
open MemoryProofs.PacketSwapExtraction MemoryProofs.PacketRestartBand
open scoped Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

/-- The swap displacement and the actual entrance-band leakage give a
normalized safe comparison carrier for the next layer. This construction
happens on comparison columns while the physical evolution is unchanged. -/
theorem restart_from_swap (base : L) (W : Mat (L × B)) (G : Mat L)
    (χ : B → ℂ) (massχ : mass χ=1) (unitW : Wᴴ*W=1) (unitG : Gᴴ*G=1)
    (safe : B → Bool) (ε η : ℝ) (margin : ε+η<1)
    (swapDefect : ‖(lift L W*swap-twist G*lift L W)*prep L (fixedColumn base χ)‖≤ε)
    (bandLeak : ‖(1-Diagonal.realDiag (fun i : L × B => if safe i.2 then 1 else 0))*(W*prep L χ)‖≤η) :
    ∃ ψ : B → ℂ, mass ψ=1 ∧ (∀ b, safe b=false → ψ b=0) ∧
      ‖W*prep L χ-prep L ψ*G‖≤2*(ε+η) := by
  letI : Nonempty L := ⟨base⟩
  let D := W*prep L χ
  let ξ := (Gᴴ ⊗ₖ (1:Mat B)) *ᵥ (W *ᵥ fixedColumn base χ)
  let Q := Diagonal.realDiag (fun i : L × B => if safe i.2 then 1 else 0)
  let raw := fun b => ξ (base,b)
  let B₀ := prep L raw*G
  let x : EuclideanSpace ℂ B := (WithLp.equiv 2 _).symm (fun b => if safe b then raw b else 0)
  have qNorm : ‖Q‖≤1 := by
    apply Diagonal.diag_norm_le _ zero_le_one
    intro i
    cases h : safe i.2 <;> simp [h]
  have iPrep : (prep L χ)ᴴ*prep L χ=1 := by rw [gram_prep,massχ,Complex.ofReal_one,one_smul]
  have iso : Dᴴ*D=1 := by
    unfold D
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ W,
      unitW,Matrix.one_mul,iPrep]
  have extracted : ‖D-B₀‖≤ε := (column_from_swap base W G χ).trans swapDefect
  have proj : Q*B₀=prep L (fun i => x i)*G := by
    unfold B₀
    rw [← Matrix.mul_assoc]
    congr 1
    ext i j
    by_cases same : i.1=j <;> cases sv : safe i.2 <;>
      simp [Q,Diagonal.realDiag,Matrix.diagonal_mul,prep,x,same,sv]
  have diff : ‖D-prep L (fun i => x i)*G‖≤ε+η := by
    rw [← proj,show D-Q*B₀=(1-Q)*D+Q*(D-B₀) by simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub]; abel]
    refine (norm_add_le ..).trans ((add_le_add bandLeak ?_).trans_eq (add_comm _ _))
    exact (Matrix.l2_opNorm_mul ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) qNorm).trans extracted)
  obtain ⟨unit,hn⟩ := normalize_column D G iso unitG x margin diff
  let z : EuclideanSpace ℂ B := ((‖x‖⁻¹ : ℝ):ℂ) • x
  refine ⟨fun i => z i,unit,?_,hn⟩
  intro i hi
  change ((‖x‖⁻¹ : ℝ):ℂ) * (if safe i then raw i else 0)=0
  simp [hi]

/-- A gate displacement and the subsequent hold displacement enter the
same restart estimate with their sum. The hold is evaluated on the
actual post-gate carrier. -/
theorem round_from_swap (base : L) (P H : Mat (L × B)) (G : Mat L)
    (χ : B → ℂ) (massχ : mass χ=1) (uP : Pᴴ*P=1) (uH : Hᴴ*H=1) (uG : Gᴴ*G=1)
    (safe : B → Bool) (εgate εhold η : ℝ) (margin : εgate+εhold+η<1) :
    let C := prep L (fixedColumn base χ)
    let T := twist G
    ‖(lift L P*swap-T*lift L P)*C‖≤εgate →
    ‖(lift L H*T-T*lift L H)*(lift L P*C)‖≤εhold →
    ‖(1-Diagonal.realDiag (fun i : L × B => if safe i.2 then 1 else 0))*(H*P*prep L χ)‖≤η →
    ∃ ψ : B → ℂ, mass ψ=1 ∧ (∀ i, safe i=false → ψ i=0) ∧
      ‖H*P*prep L χ-prep L ψ*G‖≤2*(εgate+εhold+η) := by
  intro C T gate hold leak
  have co : ‖(lift L (H*P)*swap-T*lift L (H*P))*C‖≤εgate+εhold := by
    rw [lift_product]
    let A := (lift L P*swap-T*lift L P)*C
    let B' := (lift L H*T-T*lift L H)*(lift L P*C)
    have eq : (lift L H*lift L P*swap-T*(lift L H*lift L P))*C=lift L H*A+B' := by
      unfold A B'
      simp only [Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub]
      abel
    rw [eq]
    have nH : ‖lift L H‖≤1 := opnorm_of_gram _ (lift_unit (L := L) H uH)
    exact (norm_add_le ..).trans
      (add_le_add ((MemoryProofs.DecodedProtocol.contract_left _ _ nH).trans gate) hold)
  exact restart_from_swap base (H*P) G χ massχ (gram_mul uH uP) uG safe
    (εgate+εhold) η margin co leak

end
end MemoryProofs.PacketRestartClose

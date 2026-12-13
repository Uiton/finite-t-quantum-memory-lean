import MemoryProofs.CSSPauliComparison

namespace MemoryProofs.PacketOperatorClock
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketThermalReturn
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

section Compression
variable {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

private def insertPacket (b : B) : Matrix (S × B) S ℂ :=
  fun y x => if y=(x,b) then 1 else 0

private theorem packet_insert_iso (b : B) :
    (insertPacket (S := S) b)ᴴ*insertPacket (S := S) b=(1:Mat S) := by
  ext x y
  rw [Matrix.mul_apply,Finset.sum_eq_single (x,b)]
  · by_cases eq : x=y <;> simp [insertPacket,Matrix.conjTranspose_apply,Matrix.one_apply,eq]
  · intro z _ ne
    simp [Matrix.conjTranspose_apply,insertPacket,ne]
  · simp

private theorem packet_block (b : B) (A : Mat (S × B)) :
    (insertPacket (S := S) b)ᴴ*A*insertPacket (S := S) b =
      (fun x y => A (x,b) (y,b) : Mat S) := by
  have left (x : S) (z : S × B) :
      ((insertPacket (S := S) b)ᴴ*A) x z=A (x,b) z := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (x,b)]
    · simp [Matrix.conjTranspose_apply,insertPacket]
    · intro y _ ne
      simp [Matrix.conjTranspose_apply,insertPacket,ne]
    · simp
  ext x y
  change (((insertPacket (S := S) b)ᴴ*A*insertPacket (S := S) b : Mat S)) x y=A (x,b) (y,b)
  rw [Matrix.mul_apply,Finset.sum_eq_single (y,b),left]
  · simp [insertPacket]
  · intro z _ ne
    simp [insertPacket,ne]
  · simp

/-- Thermal compression is an operator-norm contraction on the full
matrix algebra. The packet basis projections are isometries. -/
theorem compress_norm [Nonempty B] (e : B → ℝ) (β : ℝ) (A : Mat (S × B)) :
    ‖thermalCompress e β A‖ ≤ ‖A‖ := by
  have nonneg (b : B) : 0 ≤ probability e β b := by
    unfold probability
    positivity
  have each (b : B) : ‖(insertPacket (S := S) b)ᴴ*A*insertPacket b‖ ≤ ‖A‖ := by
    let V := insertPacket (S := S) b
    have iso := packet_insert_iso (S := S) b
    have n := Matrix.l2_opNorm_conjTranspose_mul_self V
    rw [iso] at n
    have one : ‖(1 : Mat S)‖ ≤ 1 := Diagonal.norm_unitary_le (by simp)
    have v : ‖V‖ ≤ 1 := by nlinarith [norm_nonneg V]
    have adj : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
    exact (Matrix.l2_opNorm_mul ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) v).trans
        ((Matrix.l2_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg A) adj)))
  have eq : thermalCompress e β A = ∑ b, (probability e β b:ℂ) •
      ((insertPacket (S := S) b)ᴴ*A*insertPacket b) := by
    ext x y
    simp only [thermalCompress,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,packet_block]
  rw [eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b, probability e β b*‖A‖ := by
      apply sum_le_sum
      intro b _
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (nonneg b)]
      exact mul_le_mul_of_nonneg_left (each b) (nonneg b)
    _ = _ := by rw [← sum_mul,probabilities_sum,one_mul]

def compressLinear (e : B → ℝ) (β : ℝ) : Mat (S × B) →ₗ[ℂ] Mat S where
  toFun := thermalCompress e β
  map_add' A D := by
    ext x y
    simp [thermalCompress,Matrix.add_apply,mul_add,sum_add_distrib]
  map_smul' c A := by
    ext x y
    simp only [thermalCompress,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    ring

omit [Fintype S] [DecidableEq S] [DecidableEq B] in
theorem compressLinear_apply (e : B → ℝ) (β : ℝ) (A : Mat (S × B)) :
    compressLinear e β A=thermalCompress e β A := rfl

/-- Lifting a sharp observable through a spectator identity preserves
its elementary diagonal form. -/
theorem lift_realDiag (f : S → ℝ) :
    PacketContactConstruction.chipLift (B := B) (Diagonal.realDiag f) =
      Diagonal.realDiag (fun x : S × B => f x.1) := by
  rw [PacketContactConstruction.chipLift_apply]
  ext ⟨x,b⟩ ⟨y,c⟩
  by_cases h : x=y <;> by_cases h' : b=c <;>
    simp [Matrix.kronecker_apply,Matrix.one_apply,Diagonal.realDiag,Matrix.diagonal_apply,h,h']

/-- An idle packet factor does not increase the chip operator norm. -/
theorem lift_norm (A : Mat S) :
    ‖PacketContactConstruction.chipLift (B := B) A‖ ≤ ‖A‖ := by
  let X : Mat (S × B) := PacketContactConstruction.chipLift A
  have h : Xᴴ*X = PacketContactConstruction.chipLift (Aᴴ*A) := by
    simp only [X,PacketContactConstruction.chipLift_apply,CarrierSwap.adj_tensor,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have pos : (Aᴴ*A).IsHermitian := by
    simp [Matrix.IsHermitian,Matrix.conjTranspose_mul]
  let U : Mat S := pos.eigenvectorUnitary
  let D := Diagonal.realDiag pos.eigenvalues
  let L : Mat S →ₐ[ℂ] Mat (S × B) := PacketContactConstruction.chipLift
  have left : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp pos.eigenvectorUnitary.2
  have adj : (L U)ᴴ=L Uᴴ := by
    simp [L,PacketContactConstruction.chipLift_apply,CarrierSwap.adj_tensor]
  have ul : (L U)ᴴ*L U=1 := by rw [adj,← map_mul,left,map_one]
  have ur : L Uᴴ*(L Uᴴ)ᴴ=1 := by rw [← adj,Matrix.conjTranspose_conjTranspose,ul]
  have diag : ‖L D‖ ≤ ‖D‖ := by
    change ‖PacketContactConstruction.chipLift (B := B) (Diagonal.realDiag pos.eigenvalues)‖ ≤ ‖D‖
    rw [lift_realDiag]
    exact Diagonal.diag_norm_le _ (norm_nonneg _) (fun x => by
      simpa [D,Diagonal.realDiag] using OrderedVolume.entry_le_norm D x.1 x.1)
  have spec : Aᴴ*A=U*D*Uᴴ := pos.spectral_theorem
  have compare : ‖Xᴴ*X‖ ≤ ‖Aᴴ*A‖ := by
    rw [h,spec,map_mul,map_mul,Sylvester.right_norm ur,Sylvester.left_norm ul,
      Sylvester.right_norm (by simpa only [Matrix.conjTranspose_conjTranspose] using left),
      Sylvester.left_norm left]
    exact diag
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,Matrix.l2_opNorm_conjTranspose_mul_self] at compare
  change ‖X‖ ≤ ‖A‖
  nlinarith [norm_nonneg X,norm_nonneg A]

/-- The exact one-packet Heisenberg channel acts on all chip observables. -/
def packetStep (U : Mat (S × B)) (e : B → ℝ) (β : ℝ) : Mat S →L[ℂ] Mat S :=
  (LinearMap.toContinuousLinearMap (compressLinear e β)).comp
    (LinearMap.toContinuousLinearMap
      ((LinearMap.mulRight ℂ U).comp
        ((LinearMap.mulLeft ℂ Uᴴ).comp (PacketContactConstruction.chipLift (B := B)).toLinearMap)))

theorem packetStep_apply (U : Mat (S × B)) (e : B → ℝ) (β : ℝ) (A : Mat S) :
    packetStep U e β A=thermalCompress e β (pull U (PacketContactConstruction.chipLift A)) := rfl

/-- Contraction in operator norm controls propagation even when the
intermediate exact observable has logical blocks. -/
theorem packetStep_contract [Nonempty B] (U : Mat (S × B)) (unitary : Uᴴ*U=1)
    (e : B → ℝ) (β : ℝ) (A D : Mat S) :
    ‖packetStep U e β A-packetStep U e β D‖ ≤ ‖A-D‖ := by
  rw [← map_sub,packetStep_apply]
  apply (compress_norm e β _).trans
  rw [pull,Sylvester.right_norm (mul_eq_one_comm.mp unitary),
    Sylvester.left_norm (by simpa only [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp unitary)]
  exact lift_norm _

end Compression

section Expectations
open scoped ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A full operator bound controls the mean for every normalized positive
chip density, including coherent states in a degenerate syndrome. -/
theorem expect_difference_le (ρ A B : Mat I) (positive : ρ.PosSemidef) (traceOne : ρ.trace=1) :
    |expect ρ A-expect ρ B| ≤ ‖A-B‖ := by
  let U : Mat I := positive.1.eigenvectorUnitary
  let D := Diagonal.realDiag positive.1.eigenvalues
  let X := A-B
  let Y := Uᴴ*X*U
  have left : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp positive.1.eigenvectorUnitary.2
  have right : U*Uᴴ=1 := mul_eq_one_comm.mp left
  have spec : ρ=U*D*Uᴴ := positive.1.spectral_theorem
  have sum : (∑ i, positive.1.eigenvalues i)=1 := by
    have trace : (U*D*Uᴴ).trace=D.trace := by
      rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,left,Matrix.one_mul]
    have h := spec ▸ traceOne
    rw [trace] at h
    simpa only [D,Diagonal.realDiag,Matrix.trace_diagonal,Complex.re_sum,Complex.ofReal_re,Complex.one_re]
      using congrArg Complex.re h
  have eq : (ρ*X).trace=(D*Y).trace := by
    rw [spec]
    change (((U*D)*Uᴴ)*X).trace=(D*((Uᴴ*X)*U)).trace
    rw [Matrix.mul_assoc (U*D),Matrix.mul_assoc U,Matrix.trace_mul_comm U,← Matrix.mul_assoc D]
    simp only [Matrix.mul_assoc]
  have uniform : ‖Y‖=‖X‖ := by
    change ‖Uᴴ*X*U‖=‖X‖
    rw [Sylvester.right_norm right,
      Sylvester.left_norm (by simpa only [Matrix.conjTranspose_conjTranspose] using right)]
  change |(ρ*A).trace.re-(ρ*B).trace.re| ≤ ‖X‖
  rw [← Complex.sub_re,← Matrix.trace_sub,← Matrix.mul_sub]
  change |(ρ*X).trace.re| ≤ ‖X‖
  rw [eq]
  simp only [D,Diagonal.realDiag,Matrix.trace,Matrix.diag,Matrix.diagonal_mul,Complex.re_sum,
    Complex.re_ofReal_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, positive.1.eigenvalues i*‖X‖ := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (positive.eigenvalues_nonneg i)]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans ((OrderedVolume.entry_le_norm Y i i).trans_eq uniform))
        (positive.eigenvalues_nonneg i)
    _ = _ := by rw [← sum_mul,sum,one_mul]

end Expectations
end
end MemoryProofs.PacketOperatorClock

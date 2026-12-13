import MemoryProofs.PacketRectangularPulse

namespace MemoryProofs.PacketGateEnergy
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PhysicalCNOT
open MemoryProofs.PacketOrbitReturn (born)
open MemoryProofs.SpinWords (heat)
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "PChip" => Space I

/-- The native CNOT imaginary-time contraction in the common
check eigenbasis. -/
theorem ideal_gate_tilt (rows : J → Seed I) (css : ∀ i j, Orth (rows i) (rows j))
    (V : Mat PChip) (unit : Vᴴ*V=1)
    (e : PChip → ℝ) (basis : pull V (energyMatrix rows)=Diagonal.realDiag e)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    ‖heat e (-(θ/2))*pull V (G (I := I))*heat e θ‖≤1 := by
  simpa only [PacketRectangularPulse.decode,pull] using
    (PacketRectangularPulse.ideal_gate_tilt rows css V unit (mul_eq_one_comm.mp unit) e basis θ hθ)

theorem moment_from_tilt {P : Type*} [Fintype P] [DecidableEq P]
    (K R : Mat P) (e : P → ℝ) (ψ : EuclideanSpace ℂ P) (θ : ℝ)
    (tilt : ‖heat e (-(θ/2))*K*heat e θ‖≤1) :
    (∑ i, born (K*R) ψ i*Real.exp (θ*e i)) ≤ ∑ i, born R ψ i*Real.exp ((2*θ)*e i) := by
  have cancel : heat e θ*heat e (-θ)=1 := by
    unfold heat Diagonal.realDiag
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    rw [← Complex.ofReal_mul,← Real.exp_add,show -θ*e i+-(-θ)*e i=0 by ring,Real.exp_zero,Complex.ofReal_one]
  let X := heat e (-(θ/2))*K*heat e θ
  let z := Matrix.toEuclideanCLM (𝕜 := ℂ) (heat e (-θ)*R) ψ
  have eq : X*(heat e (-θ)*R)=heat e (-(θ/2))*(K*R) := by
    unfold X
    calc
      _ = heat e (-(θ/2))*K*(heat e θ*heat e (-θ))*R := by noncomm_ring
      _ = _ := by rw [cancel,Matrix.mul_one,Matrix.mul_assoc]
  have action : Matrix.toEuclideanCLM (𝕜 := ℂ) (heat e (-(θ/2))*(K*R)) ψ=
      Matrix.toEuclideanCLM (𝕜 := ℂ) X z := by
    rw [← eq,map_mul]
    rfl
  have nX : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖≤1 := (Matrix.cstar_norm_def X).symm.le.trans tilt
  have le := pow_le_pow_left₀ (norm_nonneg _) (((Matrix.toEuclideanCLM (𝕜 := ℂ) X).le_opNorm z).trans
    (mul_le_of_le_one_left (norm_nonneg z) nX)) 2
  rw [← action] at le
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (heat e (-(θ/2))*(K*R)) ψ‖^2 ≤
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (heat e (-θ)*R) ψ‖^2 at le
  rw [show -θ=-(2*θ/2) by ring] at le
  simp only [map_mul,ContinuousLinearMap.mul_apply,PacketTilt.spectral_moment] at le
  simpa only [born,mul_comm,map_mul,ContinuousLinearMap.mul_apply] using le

/-- The transversal ideal CNOT doubles the tilt sufficient to control
its outgoing energy. This estimate holds for coherent inputs. -/
theorem ideal_gate_moment (rows : J → Seed I) (css : ∀ i j, Orth (rows i) (rows j))
    (V : Mat PChip) (unit : Vᴴ*V=1)
    (e : PChip → ℝ) (basis : pull V (energyMatrix rows)=Diagonal.realDiag e)
    (R : Mat PChip) (ψ : EuclideanSpace ℂ PChip) (θ : ℝ) (hθ : 0 ≤ θ) :
    (∑ i, born (pull V (G (I := I))*R) ψ i*Real.exp (θ*e i)) ≤
      ∑ i, born R ψ i*Real.exp ((2*θ)*e i) := by
  exact moment_from_tilt (pull V (G (I := I))) R e ψ θ (ideal_gate_tilt rows css V unit e basis θ hθ)

end
end MemoryProofs.PacketGateEnergy

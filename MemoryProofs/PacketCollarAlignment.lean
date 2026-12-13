import MemoryProofs.CSSHoldClosure
import MemoryProofs.PacketProbability

namespace MemoryProofs.PacketCollarAlignment
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketOrbitReturn
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

/-- If two energy coordinates agree on the nonzero change-of-basis
entries, their high-energy projectors are the same physical test. -/
theorem band_intertwine (U : Matrix X Y ℂ) (e : X → ℝ) (f : Y → ℝ) (cut : ℝ)
    (aligned : Diagonal.realDiag e*U=U*Diagonal.realDiag f) :
    upperBand e cut*U=U*upperBand f cut := by
  ext i j
  simp only [upperBand,Diagonal.realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : U i j=0
  · simp [h]
  · have eq := congrArg (fun A : Matrix X Y ℂ => A i j) aligned
    simp only [Diagonal.realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul] at eq
    rw [mul_comm (U i j)] at eq
    exact (show e i=f j by exact_mod_cast mul_right_cancel₀ h eq) ▸ mul_comm _ _

/-- Energy-projector probabilities agree on the physical operator and on
the decoded carrier, even for a rectangular change of indices. -/
theorem band_probability (U : Matrix X Y ℂ) (unit : Uᴴ*U=1) (ρ : Mat Y)
    (e : X → ℝ) (f : Y → ℝ) (cut : ℝ)
    (aligned : Diagonal.realDiag e*U=U*Diagonal.realDiag f) :
    Thermal.expect (U*ρ*Uᴴ) (upperBand e cut)=Thermal.expect ρ (upperBand f cut) := by
  have h : upperBand e cut*U=U*upperBand f cut := band_intertwine U e f cut aligned
  unfold Thermal.expect
  apply congrArg Complex.re
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm U,Matrix.mul_assoc ρ,
    Matrix.mul_assoc Uᴴ (upperBand e cut),h,← Matrix.mul_assoc Uᴴ,unit,Matrix.one_mul]

/-- The simultaneous energy basis and a physical decoder give the same
projector at every collar threshold if each diagonalizes the same
Hamiltonian in its stated syndrome coordinates. -/
theorem decoder_intertwine (H : Mat X) (U : Matrix X Y ℂ) (V : Matrix X Z ℂ)
    (ontoU : U*Uᴴ=1) (ontoV : V*Vᴴ=1)
    (e : Y → ℝ) (f : Z → ℝ)
    (basis : Uᴴ*H*U=Diagonal.realDiag e) (decoder : Vᴴ*H*V=Diagonal.realDiag f) :
    Diagonal.realDiag e*(Uᴴ*V)=(Uᴴ*V)*Diagonal.realDiag f := by
  rw [← basis,← decoder]
  calc
    _ = Uᴴ*H*(U*Uᴴ)*V := by simp only [Matrix.mul_assoc]
    _ = Uᴴ*(V*Vᴴ)*H*V := by simp only [ontoU,ontoV,Matrix.mul_one,Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- High-band expectations on any decoder density can therefore be
passed to the physical check basis used by the exact hold estimates. -/
theorem common_energy_density (H : Mat X) (U : Matrix X Y ℂ) (V : Matrix X Z ℂ)
    (ontoU : U*Uᴴ=1) (ontoV : V*Vᴴ=1) (unitV : Vᴴ*V=1)
    (e : Y → ℝ) (f : Z → ℝ)
    (basis : Uᴴ*H*U=Diagonal.realDiag e) (decoder : Vᴴ*H*V=Diagonal.realDiag f)
    (ρ : Mat Z) (cut : ℝ) :
    Thermal.expect ((Uᴴ*V)*ρ*(Uᴴ*V)ᴴ) (upperBand e cut)=Thermal.expect ρ (upperBand f cut) := by
  have unit : (Uᴴ*V)ᴴ*(Uᴴ*V)=1 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ,ontoU,Matrix.one_mul,unitV]
  exact band_probability _ unit ρ e f cut (decoder_intertwine H U V ontoU ontoV e f basis decoder)

end
end MemoryProofs.PacketCollarAlignment

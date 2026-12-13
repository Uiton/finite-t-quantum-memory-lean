import MemoryProofs.PacketRectangularPulse

namespace MemoryProofs.PacketBarePulse
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.PhysicalCNOT
open MemoryProofs.DrivenContour
open MemoryProofs.NativeCNOTSupport (chart spread spread_card pulse_support)
open MemoryProofs.NativeSpinRates (incidentChecks siteChecks incident_count)
open MemoryProofs.PacketSupport MemoryProofs.SwapTransport
open MemoryProofs.PacketOrbitReturn (born)
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

variable {I C J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype C] [DecidableEq C]
local notation "PChip" => Space I
local notation "Patch" => Finset (Bool × I)

/-- The exact bare driven CNOT has a local exponential-moment estimate in
the interaction picture. The bound retains the physical check and field
terms while their supports spread through the pair drive. -/
theorem moving_energy_moment (V : Mat PChip) (unitV : Vᴴ*V=1)
    (e : C → PChip → ℝ) (checkPatch : C → Patch)
    (checks : ∀ c, chart I (push V (Diagonal.realDiag (e c))) ∈ algebra CNOT.Bit (checkPatch c))
    (low : ∀ c i, 0 ≤ e c i) (high : ∀ c i, e c i ≤ 1)
    (A : J → Mat PChip) (patch : J → Patch) (width : J → ℕ) (b₀ : ℕ)
    (inc : ∀ x, (siteChecks checkPatch x).card ≤ b₀)
    (support : ∀ j, chart I (A j) ∈ algebra CNOT.Bit (patch j))
    (size : ∀ j, (patch j).card ≤ width j) (herm : ∀ j, (A j)ᴴ=A j)
    (τ t θ μ : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (small : ∀ j, θ*(b₀*(2*width j):ℕ) ≤ 1)
    (budget : ∑ j, ((2*width j:ℕ):ℝ)*‖A j‖ ≤ μ)
    (ψ : EuclideanSpace ℂ PChip) :
    let G := NativeDrive.control I τ
    let U := evolution (G+∑ j, A j) t
    let R := pull V ((evolution G t)ᴴ*U)
    let E := ∑ c, e c
    (∑ i, born R ψ i*Real.exp (θ*E i)) ≤
      Real.exp (3*θ*b₀*μ*t)*(∑ i, ‖ψ i‖^2*Real.exp (θ*E i)) := by
  simpa only [PacketRectangularPulse.decode,PacketRectangularPulse.encode,pull,push] using
    (PacketRectangularPulse.moving_energy_moment V unitV (mul_eq_one_comm.mp unitV) e checkPatch
      checks low high A patch width b₀ inc support size herm τ t θ μ ht hθ small budget ψ)

end
end MemoryProofs.PacketBarePulse

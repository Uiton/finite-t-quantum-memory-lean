import MemoryProofs.PacketBarePulse
import MemoryProofs.PacketGateEnergy
namespace MemoryProofs.PacketPulseEndpoint
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.PhysicalCNOT
open MemoryProofs.NativeCNOTSupport (chart)
open MemoryProofs.NativeSpinRates (siteChecks)
open MemoryProofs.PacketSupport MemoryProofs.ResonantPackets
open MemoryProofs.PacketOrbitReturn (born pureDensity upperBand born_mass born_upper_band born_nonneg)
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {I C J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype C] [DecidableEq C]
local notation "PChip" => Space I
local notation "Patch" => Finset (Bool × I)

/-- During a bare transversal pulse, the local interaction-picture cost
and the exact factor-two gate tilt give an energy-tail bound at the
actual endpoint. No collision or measurement occurs during this pulse. -/
theorem endpoint_energy_tail (rows : C → Seed I) (css : ∀ i j, Orth (rows i) (rows j))
    (V : Mat PChip) (unitV : Vᴴ*V=1) (e : C → PChip → ℝ)
    (basis : pull V (energyMatrix rows)=Diagonal.realDiag (∑ c, e c))
    (checkPatch : C → Patch)
    (checks : ∀ c, chart I (push V (Diagonal.realDiag (e c))) ∈ algebra CNOT.Bit (checkPatch c))
    (low : ∀ c i, 0 ≤ e c i) (high : ∀ c i, e c i ≤ 1)
    (A : J → Mat PChip) (patch : J → Patch) (width : J → ℕ) (b₀ : ℕ)
    (inc : ∀ x, (siteChecks checkPatch x).card ≤ b₀)
    (support : ∀ j, chart I (A j) ∈ algebra CNOT.Bit (patch j))
    (size : ∀ j, (patch j).card ≤ width j) (herm : ∀ j, (A j)ᴴ=A j)
    (τ θ μ entrance target : ℝ) (ht : 0 < τ) (hθ : 0 ≤ θ)
    (small : ∀ j, (2*θ)*(b₀*(2*width j):ℕ) ≤ 1)
    (budget : ∑ j, ((2*width j:ℕ):ℝ)*‖A j‖ ≤ μ)
    (ψ : EuclideanSpace ℂ PChip) (norm : ‖ψ‖=1)
    (input : ∀ i, entrance < (∑ c, e c i) → ψ i=0) :
    let G := NativeDrive.control I τ
    let W := pull V (evolution (G+∑ j, A j) τ)
    let E := ∑ c, e c
    Thermal.expect (push W (pureDensity ψ)) (upperBand E target) ≤
      Real.exp (θ*(2*entrance+6*b₀*μ*τ-target)) := by
  intro G W E
  let U := evolution (G+∑ j, A j) τ
  let R := pull V ((evolution G τ)ᴴ*U)
  have physically : pull V (PhysicalCNOT.G (I := I))*R=W := by
    have gate : evolution G τ=PhysicalCNOT.G (I := I) := NativeDrive.native_endpoint τ ht
    have u : evolution G τ*(evolution G τ)ᴴ=1 :=
      evolution_unitary G (NativeDrive.control_herm τ) τ
    rw [← gate]
    change (Vᴴ*evolution G τ*V)*(Vᴴ*((evolution G τ)ᴴ*U)*V)=Vᴴ*U*V
    calc
      _ = Vᴴ*(evolution G τ*(V*Vᴴ)*(evolution G τ)ᴴ)*U*V := by noncomm_ring
      _ = _ := by rw [mul_eq_one_comm.mp unitV,Matrix.mul_one,u,Matrix.mul_one]
  have gateMoment := PacketGateEnergy.ideal_gate_moment rows css V unitV E basis R ψ θ hθ
  rw [physically] at gateMoment
  have moving := PacketBarePulse.moving_energy_moment V unitV e checkPatch checks low high A patch
    width b₀ inc support size herm τ τ (2*θ) μ ht.le (mul_nonneg (by norm_num) hθ) small budget ψ
  have bound (i : PChip) : ‖ψ i‖^2*Real.exp ((2*θ)*E i) ≤ ‖ψ i‖^2*Real.exp ((2*θ)*entrance) := by
    by_cases hi : E i≤entrance
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num) hθ))) (sq_nonneg _)
    · have off : ψ i=0 := input i (by simpa only [Finset.sum_apply,E] using lt_of_not_ge hi)
      simp [off]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset PChip)) (fun i _ => bound i)
  have mass := PiLp.norm_sq_eq_of_L2 (fun _ : PChip => ℂ) ψ
  rw [norm,one_pow] at mass
  rw [← Finset.sum_mul,← mass,one_mul] at hs
  dsimp only at moving
  have hm := gateMoment.trans (moving.trans (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le))
  rw [born_upper_band]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (θ*target))
  refine (spectral_tail (born W ψ) E (born_nonneg W ψ) hθ target).trans (hm.trans_eq ?_)
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

end
end MemoryProofs.PacketPulseEndpoint

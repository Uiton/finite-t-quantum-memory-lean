import MemoryProofs.PacketDefect
import MemoryProofs.CodeWeights

namespace MemoryProofs.PacketWork
open Matrix MemoryProofs.Thermal MemoryProofs.Gibbs
open scoped Matrix.L2OpNorm ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact work for a rectangular contact. Resonance eliminates the
bare spin and packet energy from the work bound, leaving the static
field commutator. -/
theorem rectangular_resonant_work (H₀ V K ρ : Mat I)
    (h₀ : H₀ᴴ=H₀) (hV : Vᴴ=V) (hK : Kᴴ=K) (charge : Commute H₀ K)
    (pos : ρ.PosSemidef) (mass : ρ.trace.re=1)
    {g dt : ℝ} (gpos : 0 ≤ g) (dtpos : 0 ≤ dt) :
    let F := H₀+V
    let U := evolution (F+(g:ℂ) • K) dt
    |Thermal.expect (push U ρ) F-Thermal.expect ρ F| ≤ g*dt*‖K*V-V*K‖ := by
  intro F U
  let H := F+(g:ℂ) • K
  have herm : Hᴴ=H := by simp [H,F,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    h₀,hV,hK,Complex.star_def]
  have unit : U*Uᴴ=1 := evolution_unitary H herm dt
  have unit' : Uᴴ*U=1 := mul_eq_one_comm.mp unit
  have co : F*H-H*F=(g:ℂ) • (V*K-K*V) := by
    calc
      _ = (g:ℂ) • (F*K-K*F) := by
        simp only [H,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
        abel
      _ = _ := by
        congr 1
        simp only [F,Matrix.add_mul,Matrix.mul_add,charge.eq]
        abel
  have heis : ‖pull U F-F‖=‖push U F-F‖ := by
    have eq : U*(pull U F-F)*Uᴴ=F-push U F := by
      unfold pull push
      rw [Matrix.mul_sub,Matrix.sub_mul]
      congr 1
      calc
        _ = (U*Uᴴ)*F*(U*Uᴴ) := by noncomm_ring
        _ = _ := by rw [unit,Matrix.one_mul,Matrix.mul_one]
    have hn : ‖U*(pull U F-F)*Uᴴ‖=‖pull U F-F‖ := by
      rw [Sylvester.right_norm (V := Uᴴ) (by rw [Matrix.conjTranspose_conjTranspose,unit']),
        Sylvester.left_norm unit']
    rw [eq,norm_sub_rev] at hn
    exact hn.symm
  have drift := PacketDefect.one_layer H F herm dtpos
  change ‖push U F-F‖≤dt*‖F*H-H*F‖ at drift
  rw [co,norm_smul,Complex.norm_real,Real.norm_of_nonneg gpos,norm_sub_rev (V*K) (K*V)] at drift
  have expectEq : Thermal.expect (push U ρ) F-Thermal.expect ρ F =
      (ρ*(pull U F-F)).trace.re := by
    rw [Thermal.transport]
    simp only [Thermal.expect,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  rw [expectEq]
  calc
    _ ≤ ‖(ρ*(pull U F-F)).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ‖pull U F-F‖ := by simpa only [mass,one_mul] using CodeWeights.weighted_trace ρ (pull U F-F) pos
    _ = _ := heis
    _ ≤ _ := drift.trans_eq (by ring)

end
end MemoryProofs.PacketWork

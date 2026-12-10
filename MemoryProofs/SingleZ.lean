import MemoryProofs.PhysicalCNOT

namespace MemoryProofs.SingleZ
open Matrix MemoryProofs.CNOT MemoryProofs.PhysicalCNOT MemoryProofs.CheckGate
open scoped BigOperators
noncomputable section

/-- Both blocks have the X₀X₁ check. All four physical qubits start in |+⟩;
keeping the common vector unnormalised makes every entry exact. -/
abbrev V := Space (Fin 2)
def rows (_ : Unit) : Seed (Fin 2) := .X (fun _ => 1)
def ground (_ : V) : ℂ := 1
def excitation (v : V) : ℂ := sign (v.2 0)
def targetZ : Mat V := mono id excitation

theorem mono_vec {D : Type*} [Fintype D] [DecidableEq D] (f : D → D) (a v : D → ℂ) (i : D) :
    (mono f a *ᵥ v) i = a i * v (f i) := by
  simp [Matrix.mulVec,dotProduct,mono,ite_mul]

theorem single_target_Z : targetZ *ᵥ ground = excitation := by
  funext i; simp [targetZ,mono_vec,ground]

private abbrev A := stabilizer true (rows ())
private abbrev B := stabilizer false (rows ())

private theorem actions : A *ᵥ excitation = excitation ∧ B *ᵥ excitation = -excitation := by
  constructor <;> funext i <;> simp [A,B,stabilizer,mono_vec,amp,action,rows,excitation,
    Pi.add_apply,sign_add,show sign 1 = -1 by simp [sign]]

private theorem energy_form : energyMatrix rows=penalty A+penalty B := by
  simp [energyMatrix,H,P,Q,A,B,rows,copied]

private theorem pulled_form : pull G (energyMatrix rows)=penalty (A*B)+penalty B := by
  rw [energy_form]
  have lin (D E : Mat V) : pull G (D+E)=pull G D+pull G E := by
    simp [pull,Matrix.mul_add,Matrix.add_mul]
  rw [lin,pull_penalty gate_unit,pull_penalty gate_unit]
  exact congrArg₂ (fun D E : Mat V => penalty D + penalty E)
    (copied_conjugation (rows ())) (fixed_conjugation (rows ()))

private theorem zero_pen {D : Mat V} {v : V → ℂ} (h : D *ᵥ v=v) : penalty D *ᵥ v=0 := by
  simp [penalty,Matrix.smul_mulVec_assoc,Matrix.sub_mulVec,h]
private theorem one_pen {D : Mat V} {v : V → ℂ} (h : D *ᵥ v=-v) : penalty D *ᵥ v=v := by
  rw [penalty,Matrix.smul_mulVec_assoc,Matrix.sub_mulVec,Matrix.one_mulVec,h,sub_neg_eq_add,smul_add,← add_smul]
  norm_num

theorem ground_energy : energyMatrix rows *ᵥ ground=0 := by
  have a : A *ᵥ ground = ground := by funext i; simp [A,stabilizer,mono_vec,amp,ground,rows]
  have b : B *ᵥ ground = ground := by funext i; simp [B,stabilizer,mono_vec,amp,ground,rows]
  rw [energy_form,Matrix.add_mulVec,zero_pen a,zero_pen b,add_zero]

/-- The single target Z takes the energy from 1 before CNOT to 2 after it. -/
theorem energy_witness :
    energyMatrix rows *ᵥ (targetZ *ᵥ ground) = excitation ∧
    pull G (energyMatrix rows) *ᵥ (targetZ *ᵥ ground) = excitation+excitation := by
  obtain ⟨a,b⟩ := actions
  have ab : (A*B) *ᵥ excitation = -excitation := by
    rw [← Matrix.mulVec_mulVec,b,Matrix.mulVec_neg,a]
  rw [single_target_Z,energy_form,Matrix.add_mulVec,zero_pen a,one_pen b,zero_add]
  constructor
  · rfl
  · rw [← energy_form,pulled_form,Matrix.add_mulVec,one_pen ab,one_pen b]

theorem energy_not_invariant : pull G (energyMatrix rows) ≠ energyMatrix rows := by
  intro h
  have pair := energy_witness
  rw [h,pair.1] at pair
  have atZero := congrFun pair.2 (0:V)
  norm_num [excitation,sign] at atZero

end
end MemoryProofs.SingleZ

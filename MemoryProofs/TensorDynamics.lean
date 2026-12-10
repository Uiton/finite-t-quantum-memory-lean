import MemoryProofs.SwapTransport
import MemoryProofs.NativeDrive
namespace MemoryProofs.TensorDynamics
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.CarrierSwap MemoryProofs.SwapTransport
open MemoryProofs.BranchExpansion MemoryProofs.DrivenContour
open scoped Matrix.L2OpNorm BigOperators Kronecker
noncomputable section
variable {S B J C : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

def system (B : Type*) [Fintype B] [DecidableEq B] : Mat S →ₐ[ℂ] Mat (S×B) where
  toFun A := A ⊗ₖ (1:Mat B)
  map_zero' := Matrix.zero_kronecker _
  map_one' := Matrix.one_kronecker_one
  map_add' A D := Matrix.add_kronecker A D _
  map_mul' A D := by simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul A D (1:Mat B) 1
  commutes' z := by simp only [Algebra.algebraMap_eq_smul_one,Matrix.smul_kronecker,Matrix.one_kronecker_one]

def reservoir (S : Type*) [Fintype S] [DecidableEq S] : Mat B →ₐ[ℂ] Mat (S×B) where
  toFun A := (1:Mat S) ⊗ₖ A
  map_zero' := Matrix.kronecker_zero _
  map_one' := Matrix.one_kronecker_one
  map_add' A D := Matrix.kronecker_add _ A D
  map_mul' A D := lift_product A D
  commutes' z := by simp only [Algebra.algebraMap_eq_smul_one,Matrix.kronecker_smul,Matrix.one_kronecker_one]

theorem separated (H : Mat S) (K : Mat B) : system B H*reservoir S K=H ⊗ₖ K :=
  (Matrix.mul_kronecker_mul H 1 (1:Mat B) K).symm.trans (by simp)
theorem independent (H : Mat S) (K : Mat B) : Commute (system B H) (reservoir S K) := by
  show _*_=_*_; rw [separated]
  exact ((Matrix.mul_kronecker_mul 1 H K 1).symm.trans (by simp)).symm

private theorem map_heat {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (f : Mat A →ₐ[ℂ] Mat D) (h : Mat A) (z : ℂ) : heat (f h) z=f (heat h z) := by
  unfold heat; rw [← map_smul,NormedSpace.map_exp ℂ f f.toLinearMap.continuous_of_finiteDimensional]

/-- Includes real and both imaginary branches at arbitrary complex time. -/
theorem free_heat (H : Mat S) (K : Mat B) (z : ℂ) :
    heat (system B H+reservoir S K) z=heat H z ⊗ₖ heat K z := by
  unfold heat; rw [smul_add,Matrix.exp_add_of_commute ℂ _ _ (((independent H K).smul_left z).smul_right z)]
  change heat (system B H) z * heat (reservoir S K) z = _
  rw [map_heat (system B) H z,map_heat (reservoir S) K z,separated]; rfl

def chip (H_B : Mat B) (control : Mat S) (hc : C → Mat S) (site : J → Mat S) (field : J → Mat B) :
    Chip (S×B) J C where
  bath := reservoir S H_B
  control := system B control
  checks c := system B (hc c)
  perturbation j := site j ⊗ₖ field j

theorem pulse_free (K : Mat B) (V : Mat S) (hc : C → Mat S) (s : J → Mat S) (b : J → Mat B) (t : ℝ) :
    (chip K V hc s b).D t=evolution V t ⊗ₖ evolution K t := free_heat V K _

theorem bare_free [Fintype C] (K : Mat B) (V : Mat S) (hc : C → Mat S) (s : J → Mat S) (b : J → Mat B) (z : ℂ) :
    heat (chip K V hc s b).free z=heat (∑ c, hc c) z ⊗ₖ heat K z := by
  change heat ((∑ c, system B (hc c))+reservoir S K) z=_
  rw [← map_sum]; exact free_heat _ _ _

theorem pulse_cnot {I : Type*} [Fintype I] [DecidableEq I] (τ : ℝ) (ht : 0<τ)
    (K : Mat B) (checks : C → Mat (PhysicalCNOT.Space I)) (site : J → Mat (PhysicalCNOT.Space I)) (b : J → Mat B) :
    (chip K (NativeDrive.control I τ) checks site b).D τ=PhysicalCNOT.G ⊗ₖ evolution K τ := by
  rw [pulse_free,NativeDrive.native_endpoint τ ht]

theorem word (w : List (Mat S × Mat B)) :
    (w.map (fun p => p.1 ⊗ₖ p.2)).prod=(w.map Prod.fst).prod ⊗ₖ (w.map Prod.snd).prod := by
  induction w with
  | nil => simp [Matrix.one_kronecker_one]
  | cons a l ih => simp only [List.map_cons,List.prod_cons,ih,← Matrix.mul_kronecker_mul]

theorem word_trace (w : List (Mat S × Mat B)) : (w.map (fun p => p.1 ⊗ₖ p.2)).prod.trace=
    (w.map Prod.fst).prod.trace*(w.map Prod.snd).prod.trace := by rw [word,Matrix.trace_kronecker]

/-- The physically ordered first word crosses the negative imaginary branch
once. The endpoint adjoint and both free heat weights stay together. -/
theorem cycle (F Fi G R T₁ T₂ T₃ : Mat S) (inv : Fi*F=1) :
    (F*T₁*Gᴴ*R*T₂*G*T₃).trace=((F*Gᴴ*R)*T₂*G*T₃*(F*T₁*Fi)).trace := by
  rw [Matrix.trace_mul_comm _ (F*T₁*Fi)]
  apply congrArg Matrix.trace
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Fi F,inv,Matrix.one_mul]

omit [DecidableEq S] [DecidableEq B] in
/-- Conjugation by a separated propagator preserves each elementary tensor. -/
theorem conjugate (U A : Mat S) (V D : Mat B) :
    (U ⊗ₖ V)ᴴ*(A ⊗ₖ D)*(U ⊗ₖ V)=(Uᴴ*A*U) ⊗ₖ (Vᴴ*D*V) := by
  rw [adj_tensor,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]

local instance : NormedAlgebra ℝ (Mat B) := NormedAlgebra.restrictScalars ℝ ℂ (Mat B)
local instance : NormedAlgebra ℝ (Mat (S×B)) := NormedAlgebra.restrictScalars ℝ ℂ (Mat (S×B))

/-- Add an idle message without changing the evolution of the carrier. -/
def spectator (S : Type*) [Fintype S] [DecidableEq S] (P : Path B) : Path (S×B) where
  u t := lift S (P.u t)
  back t := lift S (P.back t)
  gen t := lift S (P.gen t)
  start := by rw [P.start]; exact Matrix.one_kronecker_one
  startBack := by rw [P.startBack]; exact Matrix.one_kronecker_one
  inverse t := by rw [← lift_product,P.inverse]; exact Matrix.one_kronecker_one
  adjoint t := by rw [P.adjoint]; simp only [lift,adj_tensor,Matrix.conjTranspose_one]
  forward t := by
    let f := (reservoir S (B := B)).toLinearMap.toContinuousLinearMap.restrictScalars ℝ
    have h := f.hasFDerivAt.comp_hasDerivAt t (P.forward t)
    change HasDerivAt (fun v => lift S (P.u v)) (reservoir S (P.gen t*P.u t)) t at h
    rw [map_mul] at h; exact h
  backward t := by
    let f := (reservoir S (B := B)).toLinearMap.toContinuousLinearMap.restrictScalars ℝ
    have h := f.hasFDerivAt.comp_hasDerivAt t (P.backward t)
    change HasDerivAt (fun v => lift S (P.back v)) (reservoir S (-(P.back t*P.gen t))) t at h
    rw [map_neg,map_mul] at h; exact h

end
end MemoryProofs.TensorDynamics

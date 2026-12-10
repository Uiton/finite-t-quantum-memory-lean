import MemoryProofs.DrivenContour
import MemoryProofs.CarrierSwap

namespace MemoryProofs.SwapTransport
open Matrix MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.CarrierSwap
open MemoryProofs.Dyson MemoryProofs.BranchExpansion MemoryProofs.DrivenContour
open scoped Matrix.L2OpNorm
noncomputable section
variable {A L : Type*} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
local instance : NormedAlgebra ℝ (Mat A) := NormedAlgebra.restrictScalars ℝ ℂ (Mat A)
local instance : NormedSpace ℝ (Matrix A L ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix A L ℂ)

/-- Right multiplication by the purification column uses the rectangular
operator norm. The logical message index is kept free. -/
def rightColumn (C : Matrix A L ℂ) : Mat A →L[ℝ] Matrix A L ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => X*C
    map_add' := fun X Y => Matrix.add_mul X Y C
    map_smul' := fun r X => Matrix.smul_mul r X C }

structure Path (A : Type*) [Fintype A] [DecidableEq A] where
  u : ℝ → Mat A
  back : ℝ → Mat A
  gen : ℝ → Mat A
  start : u 0=1
  startBack : back 0=1
  inverse : ∀ s, u s*back s=1
  adjoint : ∀ s, back s=(u s)ᴴ
  forward : ∀ s, HasDerivAt u (gen s*u s) s
  backward : ∀ s, HasDerivAt back (-(back s*gen s)) s

namespace Path
variable (P : Path A)

theorem norm_u (s : ℝ) : ‖P.u s‖≤1 := opnorm_of_gram _ (mul_eq_one_comm.mp (P.adjoint s ▸ P.inverse s))
theorem norm_back (s : ℝ) : ‖P.back s‖≤1 := by rw [P.adjoint,Matrix.l2_opNorm_conjTranspose]; exact P.norm_u s

/-- Integrating the transported commutator on its actual input column is valid
for a time-dependent generator and for a carrier already correlated with its bath. -/
theorem move (S : Mat A) (C : Matrix A L ℂ) {t m : ℝ} (ht : 0≤t)
    (bound : ∀ s∈Set.Ico 0 t, ‖(S*P.gen s-P.gen s*S)*(P.u s*C)‖≤m) :
    ‖(P.u t*S-S*P.u t)*C‖≤m*t := by
  let f := fun s => (P.u t*P.back s*S*P.u s)*C
  let d := fun s => (P.u t*P.back s)*((S*P.gen s-P.gen s*S)*(P.u s*C))
  have derivative (s : ℝ) : HasDerivAt f (d s) s := by
    have h := (((hasDerivAt_const s (P.u t)).mul (P.backward s)).mul (hasDerivAt_const s S)).mul (P.forward s)
    have applied := (rightColumn C).hasFDerivAt.comp_hasDerivAt s h
    change HasDerivAt f ((((0*P.back s+P.u t* -(P.back s*P.gen s))*S+P.u t*P.back s*0)*P.u s+
      P.u t*P.back s*S*(P.gen s*P.u s))*C) s at applied
    convert applied using 1
    dsimp [d]
    simp only [zero_mul,mul_zero,zero_add,add_zero,Matrix.mul_neg,Matrix.neg_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_assoc]
    abel
  have major (s : ℝ) (hs : s∈Set.Ico 0 t) : ‖d s‖≤m := by
    have h := (norm_mul_le (P.u t) (P.back s)).trans (mul_le_mul (P.norm_u t) (P.norm_back s) (norm_nonneg _) zero_le_one)
    exact (Matrix.l2_opNorm_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (h.trans_eq (one_mul 1))).trans (bound s hs))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (derivative s).hasDerivWithinAt) major t ⟨ht,le_rfl⟩
  simp only [f,P.start,P.startBack,P.inverse,Matrix.one_mul,Matrix.mul_one,sub_zero] at h
  rw [Matrix.sub_mul,norm_sub_rev]; exact h

end Path

/-- Both derivative equations follow directly from the hardware exponential. -/
def hold (H : Mat A) (hH : Hᴴ=H) : Path A where
  u := evolution H
  back := fun s => (evolution H s)ᴴ
  gen := fun _ => (Chip.negI • H)
  start := by simp [evolution]
  startBack := by simp [evolution]
  inverse := evolution_unitary H hH
  adjoint := fun _ => rfl
  forward := by
    have e : evolution H=prop (Chip.negI • H) := by funext t; rw [Chip.evolution_as_heat,scaled_prop]
    rw [e]; intro s; exact hasDerivAt_exp_smul_const' _ _
  backward := by
    have e : (fun s => (evolution H s)ᴴ)=prop (-(Chip.negI • H)) := by
      funext s; rw [Chip.inverse_time _ hH,← neg_smul,scaled_prop]
    intro s; rw [show (evolution H s)ᴴ=prop (-(Chip.negI • H)) s from congrFun e s,e,← mul_neg]
    exact hasDerivAt_exp_smul_const _ _

/-- In the interaction picture only the difference of the full and free
generators appears. The bare checks remain in this difference. -/
def moving (H F : Mat A) (hH : Hᴴ=H) (hF : Fᴴ=F) : Path A where
  u := fun s => (hold F hF).back s*(hold H hH).u s
  back := fun s => (hold H hH).back s*(hold F hF).u s
  gen := fun s => (hold F hF).back s*((hold H hH).gen s-(hold F hF).gen s)*(hold F hF).u s
  start := by rw [(hold F hF).startBack,(hold H hH).start,Matrix.one_mul]
  startBack := by rw [(hold H hH).startBack,(hold F hF).start,Matrix.one_mul]
  inverse := by
    intro s; rw [Matrix.mul_assoc,← Matrix.mul_assoc ((hold H hH).u s),Path.inverse,Matrix.one_mul,
      mul_eq_one_comm.mp ((hold F hF).inverse s)]
  adjoint := by intro s; simp [Matrix.conjTranspose_mul,Path.adjoint]
  forward := by
    intro s
    have h := ((hold F hF).backward s).mul ((hold H hH).forward s)
    convert h using 1
    rw [Matrix.mul_assoc _ ((hold F hF).u s),← Matrix.mul_assoc ((hold F hF).u s),Path.inverse,Matrix.one_mul]
    noncomm_ring
  backward := by
    intro s
    have h := ((hold H hH).backward s).mul ((hold F hF).forward s)
    convert h using 1
    have e := (hold F hF).inverse s
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((hold F hF).u s) ((hold F hF).back s),e,Matrix.one_mul]
    noncomm_ring

theorem driven_orbit {J C : Type*} [Fintype J] [Fintype C] (P : Chip A J C)
    (hH : (P.H+P.control)ᴴ=P.H+P.control) (hF : P.driveFreeᴴ=P.driveFree) (s : ℝ) :
    (moving _ _ hH hF).u s=P.R s ∧
    (moving _ _ hH hF).gen s=(P.D s)ᴴ*(Chip.negI • (∑ j, P.driveTerms j))*P.D s := by
  refine ⟨rfl,?_⟩
  change (P.D s)ᴴ*(Chip.negI • (P.H+P.control)-Chip.negI • P.driveFree)*P.D s=_
  rw [← smul_sub,← P.drive_total]; congr 3; abel

end
end MemoryProofs.SwapTransport

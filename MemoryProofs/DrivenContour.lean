import MemoryProofs.BranchExpansion
import Mathlib.Data.Matrix.Kronecker

namespace MemoryProofs.DrivenContour
open MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.BranchExpansion MemoryProofs.LabelledDyson
open Matrix Finset
open scoped Matrix.L2OpNorm BigOperators Kronecker
noncomputable section
variable {I J C : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype C]
local instance : NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

/-- Every label carries its original coefficient and matrix. During the real
pulse the bare checks are added explicitly to the list of insertions. -/
structure Chip (I J C : Type*) [Fintype I] [DecidableEq I] where
  bath : Mat I
  control : Mat I
  checks : C → Mat I
  perturbation : J → Mat I

namespace Chip
variable (P : Chip I J C)
def bare := ∑ c, P.checks c
def free := P.bare+P.bath
def H := P.free+∑ j, P.perturbation j
def driveFree := P.control+P.bath
def driveTerms := Sum.elim P.checks P.perturbation

theorem drive_total : P.driveFree+∑ j, P.driveTerms j=P.H+P.control := by
  simp [driveFree,driveTerms,H,free,bare,Fintype.sum_sum_type]; abel

def negI : ℂ := -Complex.I
def D (t : ℝ) := evolution P.driveFree t
def U (t : ℝ) := evolution (P.H+P.control) t
def R (t : ℝ) := (P.D t)ᴴ*P.U t

theorem unit_adj (A : Mat I) (h : A*Aᴴ=1) : Aᴴ*A=1 :=
  mul_eq_one_comm.mp h

theorem evolution_as_heat (A : Mat I) (t : ℝ) : evolution A t=heat A ((t:ℂ)*negI) := by
  unfold evolution heat negI; rw [neg_mul,mul_neg]

theorem inverse_time (A : Mat I) (h : Aᴴ=A) (t : ℝ) :
    (evolution A t)ᴴ=heat A ((t:ℂ)*(-negI)) := by
  rw [evolution_as_heat]; unfold heat negI
  rw [← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,h]
  simp [Complex.star_def]

def movingBranch (h : P.driveFreeᴴ=P.driveFree) (t : ℝ) (ht : 0≤t) :
    Expansion (History (C ⊕ J)) (P.R t) :=
  (interaction (negI • P.driveFree) (fun j => negI • P.driveTerms j) t ht).changeTarget (by
    rw [R,D,U,inverse_time _ h,evolution_as_heat,← Finset.smul_sum,← smul_add,P.drive_total,
      ← neg_smul,scaled_prop,scaled_prop])

/-- Physical protocol includes the exact drive endpoint D; the second choice
is the moving frame needed to estimate the instantaneous collar. -/
def endpoint (physical : Bool) (t : ℝ) : Mat I := if physical then P.D t else 1
def X (physical : Bool) (t : ℝ) := P.endpoint physical t*P.R t

theorem physical_X (h : P.driveFreeᴴ=P.driveFree) (t : ℝ) : P.X true t=P.U t := by
  simp only [X,endpoint,if_true,R,← Matrix.mul_assoc,D,evolution_unitary _ h,Matrix.one_mul]

theorem moving_X (t : ℝ) : P.X false t=P.R t := by simp [X,endpoint]

def heatMinus (β : ℝ) (hp : 0≤β) : Expansion (History J) (heat P.H ((-2*β:ℝ):ℂ)) :=
  (heatBranch P.free P.perturbation (-1) (2*β) (by positivity)).changeTarget (by
    unfold H; push_cast; ring_nf)

def heatPlus (β : ℝ) (hp : 0≤β) : Expansion (History J) (heat P.H (β:ℂ)) :=
  (heatBranch P.free P.perturbation 1 β hp).changeTarget (by simp [H])

abbrev Quad (J C : Type*) := ((History J × History (C ⊕ J)) × History J) × History (C ⊕ J)

def workExpansion (h : P.driveFreeᴴ=P.driveFree) (physical : Bool) (β t : ℝ) (hb : 0≤β) (ht : 0≤t) :
    Expansion (Quad J C) (heat P.H ((-2*β:ℝ):ℂ) * (P.X physical t)ᴴ * heat P.H (β:ℂ) * P.X physical t) :=
  let pulse := (P.movingBranch h t ht).left (P.endpoint physical t)
  (((P.heatMinus β hb).product pulse.adj).product (P.heatPlus β hb)).product pulse

def counts {A : Type*} (field : A → Bool) (w : History A) : ℕ × ℕ :=
  ((univ.filter (fun i => field (w.2 i)=false)).card,(univ.filter (fun i => field (w.2 i)=true)).card)

def workDegree (field : J → Bool) (w : Quad J C) :=
  counts field w.1.1.1 + counts (Sum.elim (fun _ => false) field) w.1.1.2 +
  counts field w.1.2 + counts (Sum.elim (fun _ => false) field) w.2

/-- The trace-series identity for both endpoints, grouped by the actual
numbers of scalar and bath insertions across all four branches. -/
theorem work_series (h : P.driveFreeᴴ=P.driveFree) (physical : Bool) (β t B : ℝ) (hb : 0≤β) (ht : 0≤t)
    (field : J → Bool) :
    MomentEstimates.value ((P.workExpansion h physical β t hb ht).byOrder (workDegree field) B)=
      (heat P.H ((-2*β:ℝ):ℂ) * (P.X physical t)ᴴ * heat P.H (β:ℂ) * P.X physical t).trace/(B:ℂ) :=
  Expansion.trace_orders .. 

theorem petz_work (h : P.driveFreeᴴ=P.driveFree) (full : (P.H+P.control)ᴴ=P.H+P.control)
    (physical : Bool) (β t : ℝ) (hb : 0≤β) (ht : 0≤t) {B Z : ℝ} (bp : 0<B) (zp : 0<Z) (field : J → Bool) :
    Thermal.expect ((push (P.X physical t) (equilibrium P.H β Z))^2) (equilibrium P.H β Z)⁻¹ =
      (MomentEstimates.value ((P.workExpansion h physical β t hb ht).byOrder (workDegree field) B)).re/(Z/B) := by
  have u : P.U t*(P.U t)ᴴ=1 := evolution_unitary _ full t
  have d : P.D t*(P.D t)ᴴ=1 := evolution_unitary _ h t
  have x : (P.X physical t)ᴴ*P.X physical t=1 := by
    cases physical with
    | true => rw [P.physical_X h]; exact unit_adj _ u
    | false =>
      rw [moving_X,R,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
      calc _ = (P.U t)ᴴ*(P.D t*(P.D t)ᴴ)*P.U t := by simp only [Matrix.mul_assoc]
           _ = _ := by rw [d,Matrix.mul_one,unit_adj _ u]
  rw [TraceEstimates.work_identity _ _ β Z zp.ne' x,P.work_series,div_eq_mul_inv _ (B:ℂ),
    ← Complex.ofReal_inv,mul_comm _ ((B⁻¹:ℝ):ℂ),Complex.re_ofReal_mul]
  unfold heat; field_simp

end Chip
end
end MemoryProofs.DrivenContour

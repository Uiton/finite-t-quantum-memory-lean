import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace MemoryProofs.PacketNonresonantSpin
open Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The diagonal population update is specified by the actual transition
probability in each parity block of the two-spin unitary. -/
def chipAfter (p q r c : ℝ) : ℝ :=
  r*((1-p)*q)+(1-r)*(p*(1-q))+c*((1-p)*(1-q))+(1-c)*(p*q)

def bathAfter (p q r c : ℝ) : ℝ :=
  (1-r)*((1-p)*q)+r*(p*(1-q))+c*((1-p)*(1-q))+(1-c)*(p*q)

/-- Exact parity-block population and switching work identities. The
odd block exchanges excitations, while the even block changes them in pairs. -/
theorem exact_update (p q r c ω : ℝ) :
    chipAfter p q r c=p+r*(q-p)+c*(1-p-q) ∧
    ω*(chipAfter p q r c+bathAfter p q r c-p-q)=2*ω*c*(1-p-q) := by
  unfold chipAfter bathAfter
  exact ⟨by ring,by ring⟩

def stationary (q r c : ℝ) : ℝ :=
  (r*q+c*(1-q))/(r+c)

/-- The fixed state and the exact affine contraction of the
independently refreshed nonresonant two-spin experiment. -/
theorem iterate_from_stationary (p q r c : ℝ) (hn : r+c≠0) (n : ℕ) :
    ((fun x => chipAfter x q r c)^[n]) p-stationary q r c =
      (1-r-c)^n*(p-stationary q r c) := by
  have helper (x : ℝ) : chipAfter x q r c-stationary q r c=(1-r-c)*(x-stationary q r c) := by
    rw [(exact_update x q r c 0).1]
    unfold stationary
    field_simp [hn]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',helper,ih,pow_succ',mul_assoc]
    
/-- Pure pair creation approaches the inverted population even at small
positive flip probability. The strict contraction holds for every initial
diagonal chip state, while the fixed state is above the cold Gibbs value. -/
theorem pair_creation_obstruction (p q c : ℝ) (cold : q<1/2) (hc : 0<c) (cap : c≤1) :
    q<1-q ∧ Tendsto (fun n : ℕ => ((fun x => chipAfter x q 0 c)^[n]) p) atTop (𝓝 (1-q)) := by
  refine ⟨by linarith,?_⟩
  have nz : (0:ℝ)+c≠0 := by simpa only [zero_add] using hc.ne'
  have fixed : stationary q 0 c=1-q := by
    simp only [stationary,zero_mul,zero_add]
    field_simp [hc.ne']
  have mod : |1-(0:ℝ)-c|<1 := by
    rw [sub_zero,abs_of_nonneg (sub_nonneg.mpr cap)]
    linarith
  have pow := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one mod).mul_const (p-(1-q))
  have conv := pow.const_add (1-q)
  simp only [zero_mul,add_zero] at conv
  refine conv.congr' (Eventually.of_forall (fun n => ?_))
  have h := iterate_from_stationary p q 0 c nz n
  rw [fixed] at h
  linarith

end
end MemoryProofs.PacketNonresonantSpin

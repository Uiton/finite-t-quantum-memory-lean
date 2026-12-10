import MemoryProofs.ProtocolMoments
import MemoryProofs.ProtocolSwapBound
namespace MemoryProofs.AnalyticProtocol
open Finset Matrix MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.BranchExpansion
open MemoryProofs.DrivenContour MemoryProofs.ProtocolMoments MemoryProofs.MomentEstimates MemoryProofs.PhysicalMoments
open MemoryProofs.PurifiedCollar MemoryProofs.CarrierSwap MemoryProofs.DecodedProtocol MemoryProofs.ProtocolSwapBound
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
variable {I A F C : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F] [Fintype C]

def bounded (a : ℕ → ℕ → ℂ) (M p : ℕ) (K v s x : ℝ) :=
  ∀ k n, ‖a k n‖≤K*envelope M v s x p k n

/-- From specific orders of the exact finite Hamiltonian, with scalar/field
labels, to a pinned column on the unreset joint orbit. The shorter strip may
use its own positive bath normalization to absorb a constant energy shift. -/
theorem pinned_orbit (P : Chip I (A ⊕ F) C) (u : Params) (T Q D : Mat I) (hH : P.Hᴴ=P.H)
    (hF : P.driveFreeᴴ=P.driveFree) (hh : (P.H+P.control)ᴴ=P.H+P.control) (phys : Bool)
    (hQ : Qᴴ=Q) (proj : Q^2=Q) (hD : Dᴴ=D) (comm : Commute Q D)
    (t₁ t₂ t : ℝ) (ht : 0≤t) (hts : 0≤u.T) (leβ : u.T≤u.β) {B Bc m : ℝ} (bp : 0<B) (cp : 0<Bc)
    (zp : 0<partition P u.β) (hz : 1≤u.z) (hv : 0≤u.v) (hs : 0≤(u.M:ℝ)*u.T*u.ε) (hx : 0≤u.β*u.g)
    (mp : 0≤m) (pin : 2*PinnedWick.shifted u.v (u.z*u.β*u.g*u.v) 8≤m^8)
    (zWork : Real.exp (-u.M*(u.β*u.ε+u.Lb))≤partition P u.β/B)
    (zTail : Real.exp (-u.M*u.Lb)≤partition P u.β/Bc)
    (fwd : bounded ((forward P u.β (hts.trans leβ)).byOrder (Chip.counts isField) B)
      u.M 0 ((2:ℝ)^u.M) u.v (u.M*u.β*u.ε) (u.β*u.g))
    (code : bounded ((ProtocolMoments.code P (density T) B u.β (hts.trans leβ)).byOrder (Chip.counts isField) 1)
      u.M 0 1 u.vβ (u.M*u.β*u.ε*u.A₀) (u.β*u.g*u.A₀))
    (work : bounded ((P.workExpansion hF phys u.β t (hts.trans leβ) ht).byOrder (Chip.workDegree isField) B)
      u.M 0 ((2:ℝ)^u.M) u.v₂ (u.M*u.A*(u.L*u.ε+2*u.q*u.τ)) (u.g*u.A*u.L))
    (lo : bounded (lowOrders P u (Q*D^8) hts leβ Bc) u.M 8
      ((2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε)*Real.exp (-u.M*(u.T*u.b/2))) u.v (u.M*u.T*u.ε) (u.β*u.g))
    (hi : bounded (highOrders P u (Q*D^8) hts leβ Bc) u.M 8
      ((2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε)) u.v (u.M*u.T*u.ε) (u.β*u.g)) :
    Real.sqrt (mass (vector ((Q*D)*(evolution P.H t₂*(P.X phys t*(evolution P.H t₁*T))))))≤
      m*Real.exp (-((u.h-2*u.c-u.w)/8)*u.M) := by
  have hxUnit : P.X phys t*(P.X phys t)ᴴ=1 := by
    cases phys with
    | true => rw [P.physical_X hF]; exact evolution_unitary _ hh _
    | false =>
      have uu : P.U t*(P.U t)ᴴ=1 := evolution_unitary _ hh _
      rw [P.moving_X,Chip.R,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc (P.U t),uu,Matrix.one_mul]
      exact mul_eq_one_comm.mp (evolution_unitary P.driveFree hF t)
  apply pin_after P.H (P.X phys t) Q D T hH hxUnit hQ proj hD comm zp mp
    (ProtocolMoments.clean P u _ (hts.trans leβ) bp zp fwd code)
    (ProtocolMoments.pulse P u hF hh phys (hts.trans leβ) ht bp zp zWork work)
  exact (pinned P u _ 8 cp zp hts leβ hz hv hs hx zTail lo hi).trans (mul_le_mul_of_nonneg_right pin (Real.exp_pos _).le)

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

/-- With safe local columns the rate input in the protocol theorem follows
from squared-field probabilities in the current carrier. -/
theorem local_rate {J : Type*} [Fintype J] (P : SwapTransport.Path (L×B)) (S : Mat (L×(L×B)))
    (χ : L×B → ℂ) (s : ℝ) (Q : Mat (L×B)) (bg : Mat (L×(L×B))) (V : J → Mat (L×(L×B)))
    (field : J → Mat (L×B)) (sn : ‖S‖≤1) (free : Commute bg S)
    (decompose : lift L (P.gen s)=bg+∑ j, V j*lift L (field j))
    (safe : ∀ j, (V j*S-S*V j)*(1-lift L Q)=0) (bath : ∀ j, Commute (lift L (field j)) S) :
    columnRate P S χ s≤∑ j, 2*‖V j‖*Real.sqrt (mass (Q *ᵥ ((field j) *ᵥ (P.u s *ᵥ χ)))) := by
  unfold columnRate; rw [decompose]
  apply (local_sum bg S (lift L Q) V (fun j => lift L (field j)) _ sn free safe bath).trans
  apply sum_le_sum; intro j _; rw [lift_prep,lift_prep]
  exact mul_le_mul_of_nonneg_left (norm_prep _) (by positivity)

end
end MemoryProofs.AnalyticProtocol

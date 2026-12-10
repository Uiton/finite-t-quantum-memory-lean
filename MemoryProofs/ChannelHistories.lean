import MemoryProofs.ReducedLimits
import MemoryProofs.ContourIntegrals
set_option maxHeartbeats 900000
namespace MemoryProofs.ChannelHistories
open Finset Matrix MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.CarrierSwap
open MemoryProofs.TensorDynamics MemoryProofs.BranchExpansion MemoryProofs.LabelledDyson MemoryProofs.DrivenContour
open MemoryProofs.ReducedChannel MemoryProofs.DecodedProtocol MemoryProofs.OperationalLimit
open scoped Matrix.L2OpNorm BigOperators ComplexConjugate
noncomputable section
variable {J L B : Type*} [Fintype J] [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

def segment (F : Mat (L×B)) (W : J → Mat (L×B)) (t : ℝ) (ht : 0≤t) :
    Expansion (History J) (evolution (F+∑ j, W j) t) :=
  (heatBranch F W Chip.negI t ht).changeTarget (Chip.evolution_as_heat _ t).symm

abbrev Times (J : Type*) := (History J × History J) × History J
def total (F C : Mat (L×B)) (W : J → Mat (L×B)) (t₁ τ t₂ : ℝ) (h₁ : 0≤t₁) (ht : 0≤τ) (h₂ : 0≤t₂) :
    Expansion (Times J) (evolution (F+∑ j, W j) t₂*evolution ((F+C)+∑ j, W j) τ*evolution (F+∑ j, W j) t₁) :=
  (((segment F W t₂ h₂).product (segment (F+C) W τ ht))).product (segment F W t₁ h₁)

def component (ψ : L×B → ℂ) (i a : L) (e : L×B) : Mat (L×B) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun U => output U ψ (a,e) i
    map_add' := fun U V => by
      simp only [output,lift,Matrix.kronecker_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
    map_smul' := fun z U => by
      simp only [output,lift,Matrix.kronecker_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,RingHom.id_apply] }

private theorem tensor_sum {α : Type*} {f g : α → ℂ} {u v : ℂ}
    (x : HasSum f u) (y : HasSum g v) (ax : Summable (fun n => ‖f n‖)) (ay : Summable (fun n => ‖g n‖)) :
    HasSum (fun w : α×α => f w.1*conj (g w.2)) (u*conj v) := by
  have h : Summable (fun n => ‖conj (g n)‖) := by simpa only [Complex.norm_conj] using ay
  have yy : HasSum (fun n => conj (g n)) (conj v) := by
    simpa only [Complex.star_def] using (HasSum.star y)
  have xy := summable_mul_of_summable_norm (f := f) (g := fun n => conj (g n)) ax h
  exact HasSum.mul (f := f) (g := fun n => conj (g n)) x yy xy

theorem entry {α : Type*} {U : Mat (L×B)} (p : Expansion α U) (ψ : L×B → ℂ) (i j a b : L) :
    HasSum (fun w : α×α => cross (output (p.term w.1) ψ) (output (p.term w.2) ψ) i j a b)
      (reduced (output U ψ) i j a b) := by
  have c (i a : L) (e : L×B) : HasSum (fun k => output (p.term k) ψ (a,e) i) (output U ψ (a,e) i) :=
    p.identity.mapL (component ψ i a e)
  have absC (i a : L) (e : L×B) : Summable (fun k => ‖output (p.term k) ψ (a,e) i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => (component ψ i a e).le_opNorm (p.term k)) (p.absolute.mul_left ‖component ψ i a e‖)
  have paired (e : L×B) : HasSum
      (fun w : α×α => output (p.term w.1) ψ (a,e) i*conj (output (p.term w.2) ψ (b,e) j))
      (output U ψ (a,e) i*conj (output U ψ (b,e) j)) := by
    exact tensor_sum (f := fun k => output (p.term k) ψ (a,e) i)
      (g := fun k => output (p.term k) ψ (b,e) j)
      (u := output U ψ (a,e) i) (v := output U ψ (b,e) j)
      (c i a e) (c j b e) (absC i a e) (absC j b e)
  exact hasSum_sum (s := univ) (f := fun (e : L×B) (w : α×α) =>
    output (p.term w.1) ψ (a,e) i*conj (output (p.term w.2) ψ (b,e) j))
    (a := fun e => output U ψ (a,e) i*conj (output U ψ (b,e) j)) (fun e _ => paired e)

def length (a : Times J) := a.1.1.1+a.1.2.1+a.2.1

/-- Exact entries of the decoded finite evolution organized by the combined
number of insertions on both real-time branches. The chip and its drive can
be included in the reference Hamiltonian on every interval. -/
theorem protocol_entries (F C : Mat (L×B)) (W : J → Mat (L×B)) (t₁ τ t₂ : ℝ) (h₁ : 0≤t₁) (ht : 0≤τ) (h₂ : 0≤t₂)
    (ψ : L×B → ℂ) (i j a b : L) :
    let p := total F C W t₁ τ t₂ h₁ ht h₂
    let degree := fun y : Times J × Times J => length y.1+length y.2
    HasSum (fun n : ℕ => ∑' y : degree ⁻¹' {n},
      cross (output (p.term y.val.1) ψ) (output (p.term y.val.2) ψ) i j a b)
      (reduced (output (evolution (F+∑ j, W j) t₂*evolution ((F+C)+∑ j, W j) τ*evolution (F+∑ j, W j) t₁) ψ) i j a b) :=
  (entry (total F C W t₁ τ t₂ h₁ ht h₂) ψ i j a b).tsum_fiberwise _

end
end MemoryProofs.ChannelHistories

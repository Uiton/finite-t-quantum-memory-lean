import MemoryProofs.PacketIntegerReplay
import Mathlib.Tactic

namespace MemoryProofs.PacketIntegerReplayBounds

open Finset
open scoped BigOperators
set_option autoImplicit false

/-- One grid update accumulates the whole nonnegative integer convolution
before dividing by the probability scale. -/
def lowerUpdate {X Y : Type*} [Fintype X] (N : ℕ) (m : X → ℕ)
    (k : X → Y → ℕ) (y : Y) : ℕ :=
  (∑ x, m x*k x y)/N

/-- Integer floors introduce missing mass in only the safe direction
when the incoming masses and transition weights are lower bounds. -/
theorem lowerUpdate_sound {X Y : Type*} [Fintype X] {N : ℕ} (n : 0<N)
    (m : X → ℕ) (k : X → Y → ℕ) (p : X → ℝ) (P : X → Y → ℝ)
    (mass : ∀ x, (m x:ℝ)/N≤p x)
    (kernel : ∀ x y, (k x y:ℝ)/N≤P x y) (y : Y) :
    (lowerUpdate N m k y:ℝ)/N≤∑ x, p x*P x y := by
  have den : (0:ℝ)<N := by exact_mod_cast n
  have total : (lowerUpdate N m k y:ℝ)*N≤∑ x, (m x:ℝ)*(k x y:ℝ) := by
    norm_cast
    exact Nat.div_mul_le_self _ _
  calc
    _≤(∑ x, (m x:ℝ)*(k x y:ℝ))/((N:ℝ)*N) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ den).mpr total) den.le
    _=∑ x, ((m x:ℝ)/N)*((k x y:ℝ)/N) := by
      rw [sum_div]
      apply sum_congr rfl
      intro x _
      rw [div_mul_div_comm]
    _≤_ := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul (mass x) (kernel x y) (by positivity)
        ((by positivity : 0≤(m x:ℝ)/N).trans (mass x))

/-- Success and failure lower masses can coexist with arbitrary missing
mass. That mass gives an interval for the clean nonidentity probability. -/
theorem failure_interval {X : Type*} [Fintype X] (ok : X → Prop) [DecidablePred ok]
    (p low : X → ℝ) (mass : ∀ x, low x≤p x) (norm : ∑ x, p x=1) :
    (∑ x ∈ univ.filter (fun x => ¬ok x), low x) ≤
      (∑ x ∈ univ.filter (fun x => ¬ok x), p x) ∧
    (∑ x ∈ univ.filter (fun x => ¬ok x), p x) ≤
      1-(∑ x ∈ univ.filter ok, low x) := by
  refine ⟨sum_le_sum (fun x _ => mass x),?_⟩
  have part := Finset.sum_filter_add_sum_filter_not (s := univ) ok p
  have success : (∑ x ∈ univ.filter ok, low x)≤∑ x ∈ univ.filter ok, p x :=
    sum_le_sum (fun x _ => mass x)
  linarith

/-- The nonidentity interval for the clean Pauli law and a coherent
perturbation budget enclose the full-protocol unhalved diamond distance. -/
theorem diamond_interval {d p fail ok delta : ℝ}
    (d0 : 0≤d) (d2 : d≤2) (lower : fail≤p) (upper : p≤1-ok)
    (stability : |d-2*p|≤delta) :
    max 0 (2*fail-delta)≤d ∧ d≤min 2 (2*(1-ok)+delta) := by
  have err := abs_le.mp stability
  exact ⟨max_le d0 (by linarith [err.1]), le_min d2 (by linarith [err.2])⟩

end MemoryProofs.PacketIntegerReplayBounds

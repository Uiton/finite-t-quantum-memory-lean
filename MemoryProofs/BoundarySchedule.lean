import MemoryProofs.BoundaryDuhamel
import MemoryProofs.PacketBoundary

namespace MemoryProofs.BoundarySchedule
open Matrix Finset MeasureTheory Thermal Gibbs CompressionDuhamel BoundaryDuhamel
open CSSComponentCompression PacketBoundary
open scoped Classical Matrix.L2OpNorm Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

/-- Cauchy–Schwarz first within each occupied segment and then across
the finite schedule. Durations off the active range are unconstrained. -/
theorem exposure_cauchy (c d : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (n : ℕ)
    (hd : ∀ i<n,0≤d i) (hc : ∀ i<n,0≤c i)
    (hf : ∀ i<n,Continuous (f i)) (hpos : ∀ i<n,∀ s,0≤f i s) :
    (∑ i ∈ range n,c i*(∫ s in (0:ℝ)..d i,f i s))^2≤
      (∑ i ∈ range n,d i*c i^2)*(∑ i ∈ range n,∫ s in (0:ℝ)..d i,(f i s)^2) := by
  let mass (i : ℕ) := ∫ s in (0:ℝ)..d i,(f i s)^2
  let a (i : ℕ) := Real.sqrt (d i)*c i
  let b (i : ℕ) := Real.sqrt (mass i)
  have hm (i : ℕ) (hi : i<n) : 0≤mass i :=
    intervalIntegral.integral_nonneg (hd i hi) (fun s _ => sq_nonneg _)
  have point (i : ℕ) (hi : i<n) :
      c i*(∫ s in (0:ℝ)..d i,f i s)≤a i*b i := by
    have bound := integral_square_bound (f i) (hf i hi) (hd i hi)
    have e : (Real.sqrt (d i)*Real.sqrt (mass i))^2=d i*mass i := by
      rw [mul_pow,Real.sq_sqrt (hd i hi),Real.sq_sqrt (hm i hi)]
    have h : (∫ s in (0:ℝ)..d i,f i s)≤Real.sqrt (d i)*Real.sqrt (mass i) :=
      le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity) (by rw [e]; exact bound)
    calc
      _ ≤ c i*(Real.sqrt (d i)*Real.sqrt (mass i)) := mul_le_mul_of_nonneg_left h (hc i hi)
      _ = a i*b i := by unfold a b; ring
  have nonneg : 0≤∑ i ∈ range n,c i*(∫ s in (0:ℝ)..d i,f i s) := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hc i (mem_range.mp hi))
      (intervalIntegral.integral_nonneg (hd i (mem_range.mp hi)) (fun s _ => hpos i (mem_range.mp hi) s))
  have left : (∑ i ∈ range n,(a i)^2)=∑ i ∈ range n,d i*c i^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    change (Real.sqrt (d i)*c i)^2=d i*c i^2
    rw [mul_pow,Real.sq_sqrt (hd i (mem_range.mp hi))]
  have right : (∑ i ∈ range n,(b i)^2)=∑ i ∈ range n,mass i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (hm i (mem_range.mp hi))
  calc
    _ ≤ (∑ i ∈ range n,a i*b i)^2 :=
      pow_le_pow_left₀ nonneg (Finset.sum_le_sum (fun i hi => point i (mem_range.mp hi))) 2
    _ ≤ (∑ i ∈ range n,(a i)^2)*(∑ i ∈ range n,(b i)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [left,right]

variable {J R : Type*} [Fintype J] [Fintype R]

/-- The true segment entrance is the endpoint of every preceding
full evolution. This recurrence never inserts a band projection. -/
def entrance (A : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) (j : ℕ) : Matrix J R ℂ :=
  CSSComponentLeakage.trajectory (fun i => evolution (A i) (d i)) Y j

def orbit (A : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) (j : ℕ) (s : ℝ) : Matrix J R ℂ :=
  evolution (A j) s*entrance A d Y j

omit [Fintype R] in
theorem entrance_zero (A : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) :
    entrance A d Y 0=Y := rfl

omit [Fintype R] in
theorem entrance_succ (A : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) (j : ℕ) :
    entrance A d Y (j+1)=orbit A d Y j (d j) := rfl

def boundary (p : J → Prop) (A : ℕ → Mat J) (j : ℕ) : Mat J := selector (incoming p (A j))

def coupling (p : J → Prop) (A : ℕ → Mat J) (j : ℕ) : ℝ :=
  ‖selector p*A j*boundary p A j‖

def amplitude (p : J → Prop) (A : ℕ → Mat J) (d : ℕ → ℝ)
    (Y : Matrix J R ℂ) (j : ℕ) (s : ℝ) : ℝ := ‖boundary p A j*orbit A d Y j s‖

structure ExposureBound (p : J → Prop) (A : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ) (n : ℕ) : Prop where
  endpoint :
    ‖selector p*entrance A d Y n‖≤‖selector p*Y‖+
      ∑ j ∈ range n,coupling p A j*(∫ s in (0:ℝ)..d j,amplitude p A d Y j s)
  squared :
    selector p*Y=0 →
    ‖selector p*entrance A d Y n‖^2≤
      (∑ j ∈ range n,d j*(coupling p A j)^2)*
      (∑ j ∈ range n,∫ s in (0:ℝ)..d j,(amplitude p A d Y j s)^2)

private theorem amplitude_continuous (p : J → Prop) (A : ℕ → Mat J) (d : ℕ → ℝ)
    (Y : Matrix J R ℂ) (j : ℕ) : Continuous (amplitude p A d Y j) :=
  (boundary_continuous (A j) (boundary p A j) (entrance A d Y j)).norm

theorem step_growth (p : J → Prop) (A : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ)
    (j : ℕ) (hA : (A j)ᴴ=A j) (hd : 0≤d j) :
    ‖selector p*entrance A d Y (j+1)‖≤‖selector p*entrance A d Y j‖+
      coupling p A j*(∫ s in (0:ℝ)..d j,amplitude p A d Y j s) :=
  boundary_growth (A j) (selector p) (boundary p A j) hA
    (CompressionReturn.selector_hermitian p) (selector_square p)
    (selector_square (incoming p (A j))) (incoming_block p (A j)) (entrance A d Y j) hd

theorem endpoint_growth (p : J → Prop) (A : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ)
    (n : ℕ) (hA : ∀ j<n,(A j)ᴴ=A j) (hd : ∀ j<n,0≤d j) :
    ‖selector p*entrance A d Y n‖≤‖selector p*Y‖+
      ∑ j ∈ range n,coupling p A j*(∫ s in (0:ℝ)..d j,amplitude p A d Y j s) := by
  induction n with
  | zero => simp [entrance_zero]
  | succ k ih =>
    rw [sum_range_succ,← add_assoc]
    exact (step_growth p A d Y k (hA k (Nat.lt_succ_self _)) (hd k (Nat.lt_succ_self _))).trans
      (add_le_add_right (ih (fun i hi => hA i (Nat.lt.step hi)) (fun i hi => hd i (Nat.lt.step hi))) _)

theorem schedule_bound (p : J → Prop) (A : ℕ → Mat J) (d : ℕ → ℝ) (Y : Matrix J R ℂ)
    (n : ℕ) (hA : ∀ j<n,(A j)ᴴ=A j) (hd : ∀ j<n,0≤d j) :
    ExposureBound p A d Y n := by
  have ep := endpoint_growth p A d Y n hA hd
  refine ⟨ep,?_⟩
  intro start
  rw [start,norm_zero,zero_add] at ep
  refine (pow_le_pow_left₀ (norm_nonneg _) ep 2).trans ?_
  exact exposure_cauchy (coupling p A) d (amplitude p A d Y) n hd
    (fun j _ => norm_nonneg _) (fun j _ => amplitude_continuous p A d Y j)
    (fun j _ s => norm_nonneg _)

end
end MemoryProofs.BoundarySchedule

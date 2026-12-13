import MemoryProofs.LogisticDirichlet

namespace MemoryProofs.LogisticPaths
open Finset MemoryProofs.LogisticSemigroup MemoryProofs.LogisticReturn
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {S P D : Type*} [Fintype S] [Fintype P] [Fintype D]

/-- A dictionary word may be padded to a fixed maximum length by
identity slots. Each prefix is a bijection of the syndrome space. -/
def walk (dest : P → S → S) (word : ℕ → Option P) : ℕ → S → S
  | 0, x => x
  | k+1, x => (word k).elim (walk dest word k x) (fun p => dest p (walk dest word k x))

omit [Fintype S] [Fintype P] [Fintype D] in
theorem walk_bijective (dest : P → S → S) (inv : ∀ p, Function.Involutive (dest p))
    (word : ℕ → Option P) (k : ℕ) : Function.Bijective (walk dest word k) := by
  induction k with
  | zero => exact Function.bijective_id
  | succ k ih =>
    cases h : word k with
    | none => simpa only [walk,h,Option.elim] using ih
    | some p =>
      simpa only [walk,h,Option.elim,Function.comp_def] using (inv p).bijective.comp ih

omit [Fintype S] [Fintype P] [Fintype D] in
private theorem telescope_walk (dest : P → S → S) (word : ℕ → Option P) (f : S → ℝ) (x : S)
    (n : ℕ) :
    (∑ k ∈ range n, (f (walk dest word k x)-f (walk dest word (k+1) x))) =
      f x-f (walk dest word n x) := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [sum_range_succ,ih]; ring

omit [Fintype S] [Fintype P] [Fintype D] in
private theorem path_square (dest : P → S → S) (word : ℕ → Option P) (f : S → ℝ) (x : S)
    (n : ℕ) :
    (f x-f (walk dest word n x))^2 ≤
      (n:ℝ)*∑ k : Fin n,(f (walk dest word k x)-f (walk dest word (k.val+1) x))^2 := by
  let z (k : ℕ) := f (walk dest word k x)-f (walk dest word (k+1) x)
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) z
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,card_range,mul_one] at h
  change _ ≤ (n:ℝ)*∑ k : Fin n, z k ^ 2
  rw [Fin.sum_univ_eq_sum_range (fun k => z k^2)]
  exact (congrArg (fun a : ℝ => a^2) (telescope_walk dest word f x n)).ge.trans h

/-- Reversible site paths compare the physical Dirichlet form with the
dictionary form. The congestion count is on directed site labels and
prefixes. A prefix can leave the live band since all functions here
are defined on the entire syndrome space. -/
theorem path_comparison [DecidableEq P] (e : S → ℝ) (dest : P → S → S) (jump : D → S → S)
    (inv : ∀ p, Function.Involutive (dest p)) (β : ℝ) (n : ℕ)
    (word : D → ℕ → Option P)
    (endPath : ∀ d x, walk dest (word d) n x=jump d x)
    (R : ℝ) (hR : 0 ≤ R) (B : ℕ)
    (congestion : ∀ p, (univ.filter fun dk : D × Fin n => word dk.1 dk.2 = some p).card ≤ B)
    (cost : ∀ d (k : Fin n) x p, word d k = some p →
      weight e β x*rate e jump β d x ≤
        R*(weight e β (walk dest (word d) k x)*rate e dest β p (walk dest (word d) k x)))
    (f : S → ℝ) :
    (∑ d, ∑ x, (weight e β x*rate e jump β d x)*(f x-f (jump d x))^2) ≤
      ((n:ℝ)*R*B)*(∑ p, ∑ x, (weight e β x*rate e dest β p x)*(f x-f (dest p x))^2) := by
  let E (p : P) (x : S) := (weight e β x*rate e dest β p x)*(f x-f (dest p x))^2
  let Eₚ (p : P) := ∑ x, E p x
  let C (d : D) (x : S) := weight e β x*rate e jump β d x
  let step (d : D) (k : Fin n) (x : S) := f (walk dest (word d) k x)-f (walk dest (word d) (k.val+1) x)
  have C₀ (d : D) (x : S) : 0 ≤ C d x := mul_nonneg (weight_pos _ _ _).le (rate_nonneg _ _ _ _ _)
  have E₀ (p : P) : 0 ≤ Eₚ p := sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (weight_pos _ _ _).le (rate_nonneg _ _ _ _ _)) (sq_nonneg _)
  have sums (d : D) (k : Fin n) :
      (∑ x, C d x*(step d k x)^2) ≤ R*∑ p, if word d k=some p then Eₚ p else 0 := by
    cases hd : word d k with
    | none => simp [step,walk,hd]
    | some p =>
      have rearrange : (∑ x, E p (walk dest (word d) k x))=Eₚ p :=
        Fintype.sum_equiv (Equiv.ofBijective _ (walk_bijective dest inv (word d) k)) _ _ (fun _ => rfl)
      calc
        _ ≤ ∑ x, R*E p (walk dest (word d) k x) := by
          apply sum_le_sum
          intro x _
          have h := mul_le_mul_of_nonneg_right (cost d k x p hd) (sq_nonneg (step d k x))
          simpa only [step,walk,hd,Option.elim,E,← mul_assoc] using h
        _ = _ := by
          classical
          rw [← mul_sum,rearrange]
          simp [hd]
  have pointwise (d : D) (x : S) :
      C d x*(f x-f (jump d x))^2 ≤ (n:ℝ)*∑ k : Fin n,C d x*(step d k x)^2 := by
    have h := path_square dest (word d) f x n
    rw [endPath] at h
    convert mul_le_mul_of_nonneg_left h (C₀ d x) using 1
    rw [← mul_sum,mul_left_comm]
  have regroup (d : D) :
      (∑ x, ∑ k : Fin n,C d x*(step d k x)^2) = ∑ k : Fin n,∑ x,C d x*(step d k x)^2 :=
    sum_comm
  have counted : (∑ d, ∑ k : Fin n, ∑ p, if word d k=some p then Eₚ p else 0) ≤ B*∑ p,Eₚ p := by
    let g (dk : D × Fin n) (p : P) := if word dk.1 dk.2=some p then Eₚ p else 0
    change (∑ d, ∑ k, ∑ p, g (d,k) p) ≤ _
    rw [← Fintype.sum_prod_type (fun dk => ∑ p, g dk p),sum_comm,mul_sum]
    dsimp only [g]
    apply sum_le_sum
    intro p _
    rw [← Finset.sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast congestion p) (E₀ p)
  change (∑ d, ∑ x, C d x*(f x-f (jump d x))^2) ≤ ((n:ℝ)*R*B)*∑ p,Eₚ p
  calc
    _ ≤ (n:ℝ)*∑ d, ∑ k : Fin n, ∑ x, C d x*(step d k x)^2 := by
      simp only [← regroup,mul_sum]
      exact sum_le_sum fun d _ => sum_le_sum fun x _ => by
        simpa only [mul_sum] using pointwise d x
    _ ≤ (n:ℝ)*(R*(∑ d, ∑ k : Fin n, ∑ p, if word d k=some p then Eₚ p else 0)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simp only [mul_sum]
      exact sum_le_sum fun d _ => sum_le_sum fun k _ => by
        simpa only [mul_sum] using sums d k
    _ ≤ (n:ℝ)*(R*(B*∑ p,Eₚ p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left counted hR) (Nat.cast_nonneg _)
    _ = _ := by ring

omit [Fintype S] [Fintype P] [Fintype D] in
/-- Boltzmann ratios and the strictly positive logistic acceptance
provide the uniform coefficient for each edge of the dictionary path. -/
theorem path_cost (e : S → ℝ) (dest : P → S → S) (jump : D → S → S)
    (β J D₀ : ℝ) (hb : 0 ≤ β) (x y : S) (p : P) (d : D)
    (prefixBound : e y-e x ≤ D₀) (site : e (dest p y)-e y ≤ J) :
    weight e β x*rate e jump β d x ≤
      (Real.exp (β*D₀)*(1+Real.exp (β*J)))*(weight e β y*rate e dest β p y) := by
  have exp₀ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left prefixBound hb)
  rw [mul_sub,Real.exp_sub] at exp₀
  have w : weight e β x ≤ Real.exp (β*D₀)*weight e β y := by
    unfold weight
    rw [show -β*e x= -(β*e x) by ring,show -β*e y= -(β*e y) by ring,
      Real.exp_neg,Real.exp_neg]
    calc
      _ = (Real.exp (β*e y)/Real.exp (β*e x))*(Real.exp (β*e y))⁻¹ := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right exp₀ (by positivity)
  have accepted : 1 ≤ (1+Real.exp (β*J))*rate e dest β p y := by
    unfold rate PrivatePacket.logistic
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact add_le_add_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left site hb)) _
  calc
    _ ≤ weight e β x := mul_le_of_le_one_right (weight_pos _ _ _).le (rate_le_one _ _ _ _ _)
    _ ≤ Real.exp (β*D₀)*weight e β y := w
    _ ≤ (Real.exp (β*D₀)*weight e β y)*((1+Real.exp (β*J))*rate e dest β p y) :=
      le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le (weight_pos e β y).le) accepted
    _ = _ := by ring

end
end MemoryProofs.LogisticPaths

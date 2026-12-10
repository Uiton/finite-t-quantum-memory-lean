import MemoryProofs.Wick
namespace MemoryProofs.PinnedWick
open MemoryProofs.Wick Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- Wick polynomial with p identical pinned slots before the ordered free slots.
The first pinned slot can pair with any remaining pin or any free slot. -/
def pinned {A R : Type*} [Semiring R] (C : A → A → R) (b : A) :
    (p n : ℕ) → (Fin n → A) → R
  | 0,n,w => word C n w
  | 1,0,_ => 0
  | 1,n+1,w => ∑ j, C b (w j) * word C n (j.removeNth w)
  | p+2,0,w => (p+1:R)*C b b*pinned C b p 0 w
  | p+2,n+1,w => (p+1:R)*C b b*pinned C b p (n+1) w +
      ∑ j, C b (w j)*pinned C b (p+1) n (j.removeNth w)

def mixed (v c V : ℝ) : ℕ → ℕ → ℝ
  | 0,n => moment V n
  | 1,0 => 0
  | 1,n+1 => (n+1:ℝ)*c*moment V n
  | p+2,0 => (p+1:ℝ)*v*mixed v c V p 0
  | p+2,n+1 => (p+1:ℝ)*v*mixed v c V p (n+1)+(n+1:ℝ)*c*mixed v c V (p+1) n

def shifted (v μ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => μ
  | p+2 => (p+1:ℝ)*v*shifted v μ p+μ*shifted v μ (p+1)

private theorem pick_label (J : Type*) [Fintype J] [DecidableEq J] (a : J) (v : ℝ)
    {n : ℕ} (j : Fin (n+1)) (f : (Fin n → J) → ℝ) :
    (∑ w : Fin (n+1) → J, equalLabel v a (w j) * f (j.removeNth w)) = v * ∑ w, f w := by
  rw [pick j (fun b w => equalLabel v a b * f w)]
  simp [← mul_sum,equalLabel,ite_mul,Finset.sum_ite_eq]

theorem label_sum (J : Type*) [Fintype J] [DecidableEq J] (a : J) (v : ℝ) :
    ∀ p n, (∑ w : Fin n → J, pinned (equalLabel v) a p n w) = mixed v v (Fintype.card J*v) p n
  | 0,n => Wick.label_sum J v n
  | 1,0 => by simp [pinned,mixed]
  | 1,n+1 => by
    simp only [pinned,mixed]; rw [Finset.sum_comm]
    simp_rw [pick_label J a v _ _,Wick.label_sum J v n]; simp [mul_assoc]
  | p+2,0 => by
    simp only [pinned,mixed,← mul_sum,equalLabel,if_true,label_sum J a v p 0]
  | p+2,n+1 => by
    simp only [pinned,mixed,sum_add_distrib,← mul_sum,equalLabel,if_true]
    congr 1
    · rw [label_sum J a v p (n+1)]
    · rw [Finset.sum_comm]
      change (∑ j : Fin (n+1), ∑ w : Fin (n+1) → J, equalLabel v a (w j) *
        pinned (equalLabel v) a (p+1) n (j.removeNth w)) = _
      simp_rw [pick_label J a v _ _,label_sum J a v (p+1) n]
      simp [mul_assoc]

private theorem norm_succ (n : ℕ) : ‖(n:ℂ)+1‖=(n:ℝ)+1 := by
  rw [← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]

theorem majorize {A J : Type*} [DecidableEq J] (C : A → A → ℂ) (label : A → J) (v : ℝ)
    (bound : ∀ a b, ‖C a b‖ ≤ equalLabel v (label a) (label b)) (b : A) :
    ∀ p n w, ‖pinned C b p n w‖ ≤ pinned (equalLabel v) (label b) p n (label ∘ w)
  | 0,n,w => (Wick.majorize C _ bound n w).trans_eq (naturality (equalLabel v) label n w)
  | 1,0,_ => by simp [pinned]
  | 1,n+1,w => by
    simp only [pinned]; apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro j _; rw [norm_mul]
    apply mul_le_mul (bound ..) _ (norm_nonneg _) ((norm_nonneg _).trans (bound ..))
    exact (Wick.majorize C _ bound n _).trans_eq (naturality (equalLabel v) label n _)
  | p+2,0,w => by
    simp only [pinned,norm_mul]
    apply mul_le_mul _ (majorize C label v bound b p 0 w) (norm_nonneg _) (by
      apply mul_nonneg (by positivity) ((norm_nonneg _).trans (bound b b)))
    simpa only [norm_succ] using mul_le_mul_of_nonneg_left (bound b b) (show 0≤(p+1:ℝ) by positivity)
  | p+2,n+1,w => by
    simp only [pinned]
    apply (norm_add_le ..).trans
    apply add_le_add
    · simp only [norm_mul]
      apply mul_le_mul _ (majorize C label v bound b p (n+1) w) (norm_nonneg _) (by
        apply mul_nonneg (by positivity) ((norm_nonneg _).trans (bound b b)))
      simpa only [norm_succ] using mul_le_mul_of_nonneg_left (bound b b) (show 0≤(p+1:ℝ) by positivity)
    · apply (norm_sum_le _ _).trans; apply sum_le_sum; intro j _; rw [norm_mul]
      exact mul_le_mul (bound ..) (majorize C label v bound b (p+1) n _) (norm_nonneg _)
        ((norm_nonneg _).trans (bound ..))

theorem pinned_tendsto {A : Type*} (C : ℕ → A → A → ℂ) (D : A → A → ℂ)
    (lim : ∀ a b, Tendsto (fun k => C k a b) atTop (𝓝 (D a b))) (b : A) :
    ∀ p n w, Tendsto (fun k => pinned (C k) b p n w) atTop (𝓝 (pinned D b p n w))
  | 0,n,w => word_tendsto C D lim n w
  | 1,0,_ => tendsto_const_nhds
  | 1,n+1,_ => tendsto_finset_sum _ (fun _ _ => (lim ..).mul (word_tendsto C D lim n _))
  | p+2,0,w => (tendsto_const_nhds.mul (lim b b)).mul (pinned_tendsto C D lim b p 0 w)
  | p+2,n+1,w => ((tendsto_const_nhds.mul (lim b b)).mul (pinned_tendsto C D lim b p _ w)).add
      (tendsto_finset_sum _ (fun _ _ => (lim ..).mul (pinned_tendsto C D lim b (p+1) n _)))

private def mark (c : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (n+1:ℝ)*c*f n

private theorem mark_sum {f : ℕ → ℝ} {x a : ℝ} (c : ℝ)
    (h : HasSum (fun n => x^n/(Nat.factorial n:ℝ)*f n) a) :
    HasSum (fun n => x^n/(Nat.factorial n:ℝ)*mark c f n) (x*c*a) := by
  have tail : HasSum (fun n => x^(n+1)/(Nat.factorial (n+1):ℝ)*mark c f (n+1)) (x*c*a) := by
    apply (h.mul_left (x*c)).congr_fun
    intro n; rw [mark,Nat.factorial_succ,pow_succ]; push_cast; field_simp; ring
  apply (hasSum_nat_add_iff' (f := fun n => x^n/(Nat.factorial n:ℝ)*mark c f n) 1).mp
  simpa [mark] using tail

theorem pinned_sum (v c V x : ℝ) : ∀ p,
    HasSum (fun n => x^n/(Nat.factorial n:ℝ)*mixed v c V p n)
      (shifted v (x*c) p * Real.exp (V*x^2/2))
  | 0 => by simpa [mixed,shifted] using gaussian_sum V x
  | 1 => by
    apply (mark_sum c (gaussian_sum V x)).congr_fun
    intro n; cases n <;> rfl
  | p+2 => by
    have a := (pinned_sum v c V x p).mul_left ((p+1:ℝ)*v)
    have b := mark_sum c (pinned_sum v c V x (p+1))
    have eq : shifted v (x*c) (p+2) * Real.exp (V*x^2/2) =
        ((p+1:ℝ)*v)*(shifted v (x*c) p*Real.exp (V*x^2/2))+
        x*c*(shifted v (x*c) (p+1)*Real.exp (V*x^2/2)) := by rw [shifted]; ring
    rw [eq]
    apply (a.add b).congr_fun
    intro n; cases n <;> simp only [Pi.add_apply,PinnedWick.mixed,mark] <;> ring

theorem eighth_moment (v μ : ℝ) : shifted v μ 8 =
    μ^8 + 28*v*μ^6 + 210*v^2*μ^4 + 420*v^3*μ^2 + 105*v^4 := by
  norm_num [shifted]; ring

end
end MemoryProofs.PinnedWick

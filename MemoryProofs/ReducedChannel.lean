import MemoryProofs.OperationalLimit
import MemoryProofs.Diagonal

namespace MemoryProofs.ReducedChannel
open MemoryProofs.OperationalLimit Finset Matrix
open scoped BigOperators ComplexConjugate Matrix.L2OpNorm
noncomputable section
variable {I O B : Type*} [Fintype I] [Fintype O] [Fintype B] [DecidableEq O]
abbrev Dilation (I O B : Type*) := Matrix (O × B) I ℂ

/-- Cross term of two purifying maps, with a common discarded environment. -/
def cross (V W : Dilation I O B) : Channel I O :=
  fun i j a b => ∑ e, V (a,e) i * conj (W (b,e) j)

def reduced (V : Dilation I O B) := cross V V

def slice {r : ℕ} (V : Dilation I O B) (x : I → Fin r → ℂ) (e : B) : O → Fin r → ℂ :=
  fun a t => ∑ i, V (a,e) i*x i t

private theorem block_form {r : ℕ} (obs : O → Fin r → O → Fin r → ℂ) (a b : O) (x y : Fin r → ℂ) :
    form obs (insertBlock b y) (insertBlock a x) = ∑ t, ∑ s, conj (y t)*obs b t a s*x s := by
  classical
  unfold form
  rw [sum_eq_single b]
  · simp only [insertBlock,if_true]
    apply sum_congr rfl; intro t _
    rw [sum_eq_single a]
    · simp
    · intro k _ ne; simp [ne]
    · simp
  · intro k _ ne; simp [insertBlock,ne]
  · simp

omit [DecidableEq O] in
private theorem rearrange {D : Type*} [Fintype D] (f : I → I → O → O → B → D → D → ℂ) :
    (∑ i, ∑ j, ∑ a, ∑ b, ∑ e, ∑ t, ∑ s, f i j a b e t s) =
    ∑ e, ∑ b, ∑ t, ∑ a, ∑ s, ∑ i, ∑ j, f i j a b e t s := by
  classical
  conv_lhs => arg 2; ext i; arg 2; ext j; arg 2; ext a; rw [sum_comm]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  conv_lhs => rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext i; arg 2; ext j; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext i; rw [sum_comm]
  conv_lhs => arg 2; ext e; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext b; arg 2; ext i; arg 2; ext j; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext b; arg 2; ext i; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext b; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext b; arg 2; ext t; arg 2; ext i; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext b; arg 2; ext t; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext b; arg 2; ext t; arg 2; ext a; arg 2; ext i; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext b; arg 2; ext t; arg 2; ext a; rw [sum_comm]

theorem evaluate_cross (V W : Dilation I O B) (P : Test I O) :
    evaluate (cross V W) P=∑ e, form P.obs (slice W P.y e) (slice V P.x e) := by
  classical
  unfold evaluate cross
  simp_rw [block_form,Finset.sum_mul,Finset.mul_sum]
  unfold form slice
  simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [rearrange]
  iterate 7
    apply sum_congr rfl
    intro _ _
  ring

private theorem square_amplitude {A : Type*} [Fintype A] {r : ℕ} (x : A → Fin r → ℂ) :
    amplitude x^2=∑ a, ∑ t, ‖x a t‖^2 := Real.sq_sqrt (by positivity)

private theorem square_vec {A : Type*} [Fintype A] (x : EuclideanSpace ℂ A) :
    ‖x‖^2=∑ a, ‖x a‖^2 := by rw [EuclideanSpace.norm_eq,Real.sq_sqrt]; positivity

variable [DecidableEq I]

omit [DecidableEq O] in
theorem column_bound {r : ℕ} (V : Dilation I O B) (x : I → Fin r → ℂ) (hx : amplitude x≤1) :
    ∑ e, (amplitude (slice V x e))^2 ≤ ‖V‖^2 := by
  classical
  let u := fun t : Fin r => (EuclideanSpace.equiv I ℂ).symm (fun i => x i t)
  let v := fun t : Fin r => (EuclideanSpace.equiv (O×B) ℂ).symm (V *ᵥ u t)
  have one t : ‖v t‖^2≤‖V‖^2*‖u t‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec V (u t)) 2
  have eqt t : ‖v t‖^2=∑ a, ∑ e, ‖slice V x e a t‖^2 := by
    rw [square_vec,Fintype.sum_prod_type]; rfl
  have ui : ∑ t, ‖u t‖^2=(amplitude x)^2 := by simp_rw [square_vec,square_amplitude]; exact sum_comm
  calc _ = ∑ t, ‖v t‖^2 := by
           simp only [square_amplitude,eqt]
           conv_lhs => arg 2; ext e; rw [sum_comm]
           rw [sum_comm]; apply sum_congr rfl; intro t _; exact sum_comm
       _ ≤ ∑ t, ‖V‖^2*‖u t‖^2 := sum_le_sum (fun t _ => one t)
       _ ≤ _ := by
          rw [← mul_sum,ui]; apply mul_le_of_le_one_right (sq_nonneg _)
          simpa using pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2

theorem cross_bound (V W : Dilation I O B) (P : Test I O) :
    ‖evaluate (cross V W) P‖≤‖V‖*‖W‖ := by
  rw [evaluate_cross]; apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun e _ => P.contract (slice W P.y e) (slice V P.x e))).trans
  let u := fun e => amplitude (slice W P.y e)
  let v := fun e => amplitude (slice V P.x e)
  have cs := sum_mul_sq_le_sq_mul_sq univ u v
  have sq := mul_le_mul (column_bound W P.y P.ny) (column_bound V P.x P.nx)
    (sum_nonneg fun e _ => sq_nonneg (v e)) (sq_nonneg ‖W‖)
  change (∑ e, u e*v e) ≤ _
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity : 0≤‖V‖*‖W‖)
  exact (cs.trans sq).trans_eq (by ring)

theorem displacement (V W : Dilation I O B) :
    diamond (reduced V-reduced W)≤(‖V‖+‖W‖)*‖V-W‖ := by
  apply csSup_le ⟨_,Set.mem_insert _ _⟩
  rintro y (rfl | ⟨P,rfl⟩)
  · positivity
  · have cols i j a b : (reduced V-reduced W) i j a b =
        cross (V-W) V i j a b+cross W (V-W) i j a b := by
      change cross V V i j a b-cross W W i j a b=_; unfold cross
      rw [← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl; intro e _
      simp only [Matrix.sub_apply,map_sub]; ring
    have h : evaluate (reduced V-reduced W) P=evaluate (cross (V-W) V) P+evaluate (cross W (V-W)) P := by
      unfold evaluate; simp only [cols,add_mul,sum_add_distrib]
    change ‖evaluate (reduced V-reduced W) P‖≤_
    rw [h]; exact (norm_add_le ..).trans ((add_le_add (cross_bound ..) (cross_bound ..)).trans_eq (by ring))

theorem two_displacement (V W : Dilation I O B) (v : ‖V‖≤1) (w : ‖W‖≤1) :
    diamond (reduced V-reduced W)≤2*‖V-W‖ :=
  (displacement V W).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end
end MemoryProofs.ReducedChannel

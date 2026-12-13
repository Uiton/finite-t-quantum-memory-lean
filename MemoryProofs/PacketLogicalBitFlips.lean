import MemoryProofs.ReducedChannel
import MemoryProofs.CarrierSwap

namespace MemoryProofs.PacketLogicalBitFlips

open Finset Matrix MemoryProofs.OperationalLimit MemoryProofs.ReducedChannel
open scoped BigOperators ComplexConjugate Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- The relative errors in the clean control are logical bit translations.
Computational-basis zero distinguishes the identity from every nonzero
translation, so a one-dimensional reference suffices for the lower bound. -/
def translated (s : G) : Channel G G :=
  fun i j a b => if a=i+s ∧ b=j+s then 1 else 0

private def column (s : G) : Dilation G G Unit :=
  fun a i => if a.1=i+s then 1 else 0

omit [Fintype G] in
private theorem translated_column (s : G) : translated s=reduced (column s) := by
  funext i j a b
  by_cases ai : a=i+s <;> by_cases bj : b=j+s <;>
    simp [ai,bj,translated,reduced,cross,column]

private theorem column_norm (s : G) : ‖column s‖≤1 := by
  apply MemoryProofs.CarrierSwap.opnorm_of_gram
  ext i j
  by_cases e : i=j
  · subst j
    simp [Matrix.mul_apply,column,Matrix.one_apply, Fintype.sum_prod_type]
  · have no : i+s≠j+s := fun h => e (add_right_cancel h)
    simp [Matrix.mul_apply,column,Matrix.one_apply,Fintype.sum_prod_type,no,e,Ne.symm no]

private def signAt (a : G) : ℂ := if a=0 then -1 else 1

omit [Fintype G] in
private theorem sign_norm (a : G) : ‖signAt a‖=1 := by
  by_cases z : a=0 <;> simp [signAt,z]

omit [DecidableEq G] [AddCommGroup G] in
private theorem scalar_amp (u : G → Fin 1 → ℂ) :
    amplitude u=Real.sqrt (∑ a, ‖u a 0‖^2) := by
  simp [amplitude,Fin.sum_univ_one]

private theorem zero_input : amplitude (fun (a : G) (_ : Fin 1) => if a=0 then 1 else 0)≤1 := by
  rw [scalar_amp]
  have h (a : G) : ‖if a=0 then (1:ℂ) else 0‖^2=(if a=0 then (1:ℝ) else 0) := by
    by_cases z : a=0 <;> simp [z]
  simp [h]

private def witness : Test G G where
  r := 1
  x := fun a _ => if a=0 then 1 else 0
  y := fun a _ => if a=0 then 1 else 0
  nx := zero_input
  ny := zero_input
  obs := fun a _ b _ => if a=b then signAt a else 0
  contract := by
    intro u v
    rw [scalar_amp,scalar_amp]
    have vform : form (fun a (_ : Fin 1) b _ => if a=b then signAt a else 0) u v=
        ∑ a, conj (u a 0)*signAt a*v a 0 := by
      simp [form,Fin.sum_univ_one,mul_ite,ite_mul]
    rw [vform]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,Complex.norm_conj,sign_norm,mul_one]
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun a => ‖u a 0‖) (fun a => ‖v a 0‖)
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact cs

private theorem translated_witness (s : G) :
    evaluate (translated s) witness=signAt s := by
  rw [translated_column,reduced,evaluate_cross]
  simp only [Fintype.sum_unique]
  change form (fun a (_ : Fin 1) b (_ : Fin 1) => if a=b then signAt a else 0)
    (slice (column s) (fun a _ => if a=0 then 1 else 0) ())
    (slice (column s) (fun a _ => if a=0 then 1 else 0) ())=_
  have slices (a : G) (t : Fin 1) :
      slice (column s) (fun a _ => if a=0 then 1 else 0) () a t=if a=s then 1 else 0 := by
    simp [ReducedChannel.slice,column,mul_ite]
  simp [form,Fin.sum_univ_one,slices,mul_ite,ite_mul]

/-- A real signed mixture of these translations has diamond norm equal
to its total variation when the coefficient at the identity is nonpositive
and all other coefficients are nonnegative. -/
theorem signed_translation_distance (w : G → ℝ)
    (zero : w 0≤0) (others : ∀ s ≠ 0, 0≤w s) :
    diamond (fun i j a b => ∑ s, (w s:ℂ)*translated s i j a b)=∑ s, |w s| := by
  let T : Channel G G := fun i j a b => ∑ s, (w s:ℂ)*translated s i j a b
  have linear (P : Test G G) : evaluate T P=∑ s, (w s:ℂ)*evaluate (translated s) P := by
    simp only [evaluate,T,sum_mul,mul_sum,mul_assoc]
    conv_lhs => arg 2; ext i; arg 2; ext j; arg 2; ext a; rw [sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [sum_comm]
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
  have upper : diamond T≤∑ s, |w s| := by
    apply csSup_le ⟨_,Set.mem_insert _ _⟩
    rintro y (rfl | ⟨P,rfl⟩)
    · positivity
    · change ‖evaluate T P‖≤_
      rw [linear]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro s _
      rw [translated_column,reduced,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have one := (cross_bound (column s) (column s) P).trans (mul_le_one₀
        (column_norm s) (norm_nonneg _) (column_norm s))
      exact mul_le_of_le_one_right (abs_nonneg _) one
  have lower : (∑ s, |w s|)≤diamond T := by
    have eq : evaluate T witness=((∑ s, |w s|):ℝ) := by
      rw [linear,Complex.ofReal_sum]
      apply sum_congr rfl
      intro s _
      rw [translated_witness]
      by_cases e : s=0
      · subst s
        simp [signAt,abs_of_nonpos zero]
      · simp [signAt,e,abs_of_nonneg (others s e)]
    have hit := test_le_diamond T witness
    simpa only [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sum_nonneg (fun s _ => abs_nonneg (w s)))] using hit
  exact le_antisymm upper lower

/-- The normalized reference law has unhalved diamond error exactly
twice its nonidentity probability. -/
theorem reference_distance (p : G → ℝ) (hp : ∀ s, 0≤p s) (norm : (∑ s, p s)=1) :
    let Φ : Channel G G := fun i j a b => ∑ s, (p s:ℂ)*translated s i j a b
    diamond (Φ-translated 0)=2*(1-p 0) := by
  intro Φ
  let w (s : G) := p s-if s=0 then 1 else 0
  have one : p 0≤1 := by
    rw [← norm]
    exact single_le_sum (fun s _ => hp s) (mem_univ (0:G))
  have z : w 0≤0 := by simpa [w] using one
  have nz (s : G) (e : s≠0) : 0≤w s := by simpa [w,e] using hp s
  have diff : Φ-translated 0 = fun i j a b => ∑ s, (w s:ℂ)*translated s i j a b := by
    funext i j a b
    have point (s : G) :
        (w s:ℂ)*translated s i j a b =
          (p s:ℂ)*translated s i j a b-(if s=0 then translated 0 i j a b else 0) := by
      by_cases e : s=0
      · subst s
        simp [w,sub_mul]
      · simp [w,e]
    simp [Φ,point,sum_sub_distrib]
  rw [diff,signed_translation_distance w z nz]
  have absval (s : G) : |w s|=p s+if s=0 then 1-2*p 0 else 0 := by
    by_cases e : s=0
    · subst s
      rw [abs_of_nonpos z]
      simp only [w,if_true]
      ring
    · rw [abs_of_nonneg (nz s e)]
      simp [w,e]
  rw [sum_congr rfl (fun s _ => absval s),sum_add_distrib,norm]
  simp
  ring

end
end MemoryProofs.PacketLogicalBitFlips

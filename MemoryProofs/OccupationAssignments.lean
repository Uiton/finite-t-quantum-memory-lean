import MemoryProofs.OccupationLoss
import MemoryProofs.TensorReservoir

namespace MemoryProofs.OccupationAssignments
open Filter Finset MemoryProofs.NumberCore MemoryProofs.NumberCutoff MemoryProofs.Modes
open MemoryProofs.FreeOscillator MemoryProofs.OccupationMajorant MemoryProofs.OccupationLoss
open MemoryProofs.ReservoirSeries MemoryProofs.TensorReservoir MemoryProofs.WickLists MemoryProofs.ContourLimit
open scoped Topology BigOperators
noncomputable section

/-- Replacing each factor by one within a certified error charges only its
own increase in the absolute majorant. An empty word incurs zero increase. -/
theorem product_error {D : Type*} [DecidableEq D] (x y : D → ℂ) (b c : D → ℝ)
    (hx : ∀ j, ‖x j‖≤b j) (hy : ∀ j, ‖y j‖≤b j) (diff : ∀ j, ‖x j-y j‖≤c j-b j) (s : Finset D) :
    ‖(∏ j ∈ s, x j)-(∏ j ∈ s, y j)‖≤(∏ j ∈ s, c j)-(∏ j ∈ s, b j) := by
  have hb j := (norm_nonneg _).trans (hx j)
  have bc j : b j≤c j := by linarith [norm_nonneg (x j-y j),diff j]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let X := ∏ j ∈ s,x j
    let Y := ∏ j ∈ s,y j
    let B := ∏ j ∈ s,b j
    let C := ∏ j ∈ s,c j
    have bys : ‖Y‖≤B := by simpa only [Y,B,norm_prod] using prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hy j)
    have delta : 0≤C-B := (norm_nonneg _).trans ih
    simp only [prod_insert hi]
    change ‖x i*X-y i*Y‖≤c i*C-b i*B
    rw [show x i*X-y i*Y=x i*(X-Y)+(x i-y i)*Y by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    have step := add_le_add (mul_le_mul (hx i) ih (norm_nonneg _) (hb i))
      (mul_le_mul (diff i) bys (norm_nonneg _) (sub_nonneg.mpr (bc i)))
    exact step.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr (bc i)) delta])

variable {J A : Type*} [Fintype J] [DecidableEq J]
variable (r : J → ℝ) (s : J → A → Field)

def subword (l : List (J × A)) (j : J) := fun i : Fin (letters l j).length => s j ((letters l j).get i).2

def box (k : ℕ) (l : List (J × A)) := ∏ j, finiteTrace (r j) k (letters l j).length (subword s l j)
def uncut (l : List (J × A)) := ∏ j, full (r j) (letters l j).length (subword s l j)
def major (gain : J → ℝ) (l : List (J × A)) :=
  ∏ j, (gain j)^(letters l j).length*mass (r j) (letters l j).length (subword s l j)

theorem single {r : ℝ} (hr : 0<r) (hl : r<1) {k : ℕ} (hk : 0<k) (N n : ℕ)
    (len : n≤N) (w : Fin n → Field) :
    ‖finiteTrace r k n w-full r n w‖≤(1+loss N r k)^n*mass r n w-mass r n w := by
  have l := loss_nonneg N k hr.le
  have b := mass_nonneg hr.le hl.le n w
  cases n with
  | zero => rw [finite_empty hr.le hk,full,word,thermal_id hr hl]; simp
  | succ n =>
    have one : 1≤1+loss N r k := by linarith
    have amp : 1+loss N r k≤(1+loss N r k)^(n+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ one (show 1≤n+1 by omega)
    exact (difference hr hl hk (n+1) w).trans (by
      nlinarith [mul_le_mul_of_nonneg_right (loss_mono hr hl k len) b,mul_le_mul_of_nonneg_right amp b])

variable (hr : ∀ j, 0<r j) (hl : ∀ j, r j<1)
include hr hl

theorem box_bound {k : ℕ} (hk : 0<k) (l : List (J × A)) :
    ‖box r s k l‖≤major r s (fun _ => 1) l := by
  simp only [box,major,one_pow,one_mul,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => finite_bound (hr j) (hl j) hk _ _)

theorem box_error {k : ℕ} (hk : 0<k) (l : List (J × A)) :
    ‖box r s k l-uncut r s l‖≤major r s (fun j => 1+loss l.length (r j) k) l-major r s (fun _ => 1) l := by
  simp only [box,uncut,major,one_pow,one_mul]
  apply product_error
  · intro j; exact finite_bound (hr j) (hl j) hk _ _
  · intro j; exact full_bound (hr j) (hl j) _ _
  · intro j; exact single (hr j) (hl j) hk _ _ (List.length_filter_le ..) _

theorem sum_uncut (n : ℕ) (w : Fin n → A) :
    (∑ a : Fin n → J, uncut r s (List.ofFn fun i => (a i,w i)))=
      Wick.word (fun x y => ∑ j, contraction (r j) (s j x) (s j y)) n w := by
  rw [← sum_modes]
  apply sum_congr rfl; intro a _
  rw [← eval_ofFn]
  exact (oscillator_product r hr hl s _).symm

theorem sum_major (gain : J → ℝ) (n : ℕ) (w : Fin n → A) :
    (∑ a : Fin n → J, major r s gain (List.ofFn fun i => (a i,w i)))=
      Wick.word (fun x y => ∑ j, (gain j)^2*absPair (r j) (s j x) (s j y)) n w := by
  let d := fun j x y => (gain j)^2*absPair (r j) (s j x) (s j y)
  let C := fun j x y => (d j x y:ℂ)
  have layer (l : List (J × A)) : (major r s gain l:ℂ)=eval (independent C) l := by
    rw [major,Complex.ofReal_prod,split_kernels]; apply prod_congr rfl; intro j _
    rw [show C j=fun x y => (d j x y:ℂ) by rfl,real_word]
    apply congrArg Complex.ofReal
    rw [mass_wick (hr j) (hl j)]
    unfold d
    rw [wick_scale,Wick.naturality (absPair (r j)) (s j)]
    rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← real_word]
  change (∑ a : Fin n → J, (major r s gain (List.ofFn fun i => (a i,w i)):ℂ))=
    Wick.word (fun x y => ((∑ j,d j x y:ℝ):ℂ)) n w
  simp only [layer,eval_ofFn,Complex.ofReal_sum,C]
  exact sum_modes (fun j x y => (d j x y:ℂ)) n w

def summedBox (k n : ℕ) (w : Fin n → A) := ∑ a : Fin n → J, box r s k (List.ofFn fun i => (a i,w i))

theorem summed_bound {k : ℕ} (hk : 0<k) (n : ℕ) (w : Fin n → A) :
    ‖summedBox r s k n w‖≤Wick.word (fun x y => ∑ j, absPair (r j) (s j x) (s j y)) n w := by
  apply (norm_sum_le _ _).trans
  have b := sum_le_sum (s := univ) (fun (a : Fin n → J) _ => box_bound r s hr hl hk (List.ofFn fun i => (a i,w i)))
  exact b.trans_eq (by simpa only [one_pow,one_mul] using sum_major r s hr hl (fun _ => 1) n w)

theorem summed_error {k : ℕ} (hk : 0<k) (n : ℕ) (w : Fin n → A) :
    ‖summedBox r s k n w-Wick.word (fun x y => ∑ j, contraction (r j) (s j x) (s j y)) n w‖≤
      Wick.word (fun x y => ∑ j, (1+loss n (r j) k)^2*absPair (r j) (s j x) (s j y)) n w-
      Wick.word (fun x y => ∑ j, absPair (r j) (s j x) (s j y)) n w := by
  rw [summedBox,← sum_uncut r s hr hl,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun a _ => box_error r s hr hl hk (List.ofFn fun i => (a i,w i)))).trans_eq
  simp only [List.length_ofFn,sum_sub_distrib,sum_major r s hr hl,one_pow,one_mul]

end
end MemoryProofs.OccupationAssignments

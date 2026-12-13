import MemoryProofs.PrivatePacket
import MemoryProofs.SwapTransport
import MemoryProofs.OrderedVolume

namespace MemoryProofs.PacketRemainder
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.SwapTransport
open MemoryProofs.ResonantPackets MemoryProofs.PrivatePacket
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 2500000

variable {I : Type*} [Fintype I] [DecidableEq I]
local instance : NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

def commutator (A X : Mat I) := A*X-X*A

private theorem pull_derivative (K X : Mat I) (hK : Kᴴ=K) (t : ℝ) :
    HasDerivAt (fun s => pull (evolution K s) X)
      (pull (evolution K t) (commutator (Complex.I • K) X)) t := by
  let P := hold K hK
  have h := ((P.backward t).mul_const X).mul (P.forward t)
  change HasDerivAt (fun s => pull (evolution K s) X) _ t at h
  refine h.congr_deriv ?_
  change -(P.back t*(DrivenContour.Chip.negI • K))*X*P.u t +
    P.back t*X*((DrivenContour.Chip.negI • K)*P.u t) =
    P.back t*commutator (Complex.I • K) X*P.u t
  rw [DrivenContour.Chip.negI,neg_smul]
  unfold commutator
  noncomm_ring

private theorem at_zero (K X : Mat I) : pull (evolution K 0) X = X := by simp [pull,evolution]

/-- Taylor's quadratic approximation to the exact joint unitary.
The constant is the norm of the third nested commutator, so it can be
estimated with local contact supports independently of volume. -/
theorem quadratic_remainder (K X : Mat I) (hK : Kᴴ=K) {α : ℝ} (hα : 0 ≤ α) :
    let A := Complex.I • K
    let D₁ := commutator A X
    let D₂ := commutator A D₁
    let D₃ := commutator A D₂
    ‖pull (evolution K α) X-(X+α • D₁+(α^2/2) • D₂)‖ ≤ ‖D₃‖*α^3 := by
  dsimp only
  let A := Complex.I • K
  let D₁ := commutator A X
  let D₂ := commutator A D₁
  let D₃ := commutator A D₂
  let U (Y : Mat I) (s : ℝ) := pull (evolution K s) Y
  let R₁ (s : ℝ) := U D₁ s-(D₁+s • D₂)
  let R₀ (s : ℝ) := U X s-(X+s • D₁+(s^2/2) • D₂)
  have diff₂ (s : ℝ) : HasDerivAt (U D₂) (U D₃ s) s := pull_derivative K D₂ hK s
  have diff₁ (s : ℝ) : HasDerivAt R₁ (U D₂ s-D₂) s := by
    have h := (pull_derivative K D₁ hK s).sub
      ((hasDerivAt_const s D₁).add ((hasDerivAt_id s).smul_const D₂))
    simpa only [R₁,U,D₂,id_eq,one_smul,zero_add] using h
  have diff₀ (s : ℝ) : HasDerivAt R₀ (R₁ s) s := by
    have p : HasDerivAt (fun q : ℝ => q^2/2) s s := by
      convert ((hasDerivAt_id s).pow 2).div_const (2:ℝ) using 1
      simp [pow_one]
    have h := (pull_derivative K X hK s).sub
      (((hasDerivAt_const s X).add ((hasDerivAt_id s).smul_const D₁)).add (p.smul_const D₂))
    simpa only [R₀,R₁,U,D₁,id_eq,one_smul,zero_add] using h
  have uniform (s : ℝ) : ‖U D₃ s‖ ≤ ‖D₃‖ := by
    let P := hold K hK
    have h := (norm_mul_le (P.back s*D₃) (P.u s)).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le (P.back s) D₃) (norm_nonneg _))
    exact h.trans (by
      rw [mul_assoc]
      calc
        _ ≤ 1*(‖D₃‖*‖P.u s‖) := mul_le_mul_of_nonneg_right (P.norm_back s) (by positivity)
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (P.norm_u s) (norm_nonneg D₃))
  have bound₂ (s : ℝ) (hs : 0 ≤ s) : ‖U D₂ s-D₂‖ ≤ ‖D₃‖*s := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (diff₂ t).hasDerivWithinAt) (fun t _ => uniform t) s
      (show s ∈ Set.Icc (0:ℝ) s from ⟨hs,le_rfl⟩)
    simpa [U,at_zero] using h
  have bound₁ (s : ℝ) (hs : 0 ≤ s) : ‖R₁ s‖ ≤ ‖D₃‖*s^2 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (diff₁ t).hasDerivWithinAt)
      (fun t (ht : t ∈ Set.Ico (0:ℝ) s) =>
        (bound₂ t ht.1).trans (mul_le_mul_of_nonneg_left ht.2.le (norm_nonneg D₃))) s
      (show s ∈ Set.Icc (0:ℝ) s from ⟨hs,le_rfl⟩)
    simpa [R₁,U,at_zero,pow_two,mul_assoc] using h
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (diff₀ t).hasDerivWithinAt)
    (fun t (ht : t ∈ Set.Ico (0:ℝ) α) =>
      (bound₁ t ht.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.1 ht.2.le 2) (norm_nonneg D₃))) α
    (show α ∈ Set.Icc (0:ℝ) α from ⟨hα,le_rfl⟩)
  simpa [R₀,U,at_zero,pow_succ,mul_assoc] using h

omit [DecidableEq I] in
theorem quadratic_formula (K X : Mat I) :
    (1/2:ℝ) • commutator (Complex.I • K) (commutator (Complex.I • K) X) =
      K*X*K-(1/2:ℂ) • (K*K*X+X*(K*K)) := by
  unfold commutator
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,smul_sub,
    smul_smul,Complex.I_mul_I,neg_smul,one_smul,Matrix.mul_assoc]
  module

variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

private theorem compress_diag_bound (b : (J → Bool) → ℝ) (β : ℝ)
    (Z : Mat (S × (J → Bool))) (x : S) :
    |(PacketThermalReturn.thermalCompress b β Z x x).re| ≤ ‖Z‖ := by
  simp only [PacketThermalReturn.thermalCompress,Complex.re_sum,Complex.re_ofReal_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p, probability b β p*‖Z‖ := by
      apply sum_le_sum
      intro p _
      have nonneg : 0 ≤ probability b β p :=
        div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)
      rw [abs_mul,abs_of_nonneg nonneg]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans (OrderedVolume.entry_le_norm _ _ _)) nonneg
    _ = _ := by rw [← sum_mul,probabilities_sum,one_mul]

/-- The actual finite-angle packet, evaluated on a sharp chip basis
state, differs from the quadratic logistic clock step by the cubic
commutator remainder. -/
theorem finite_angle_clock {P : Type*} [Fintype P] [DecidableEq P]
    (e : S → ℝ) (ω : J → ℝ) (owner : J → P) (A : P → Mat S) (dest : P → S → S)
    (herm : ∀ p, (A p)ᴴ=A p) (gaps : ∀ j, 0 ≤ ω j)
    (seed : ∀ p x y, ‖A p y x‖^2 = if y=dest p x then 1 else 0)
    (present : ∀ p x, ∃! j, owner j=p ∧ |e (dest p x)-e x|=ω j)
    (β : ℝ) (f : S → ℝ) (x : S) {α : ℝ} (hα : 0 ≤ α) :
    let K := ∑ j, contact e ω j (A (owner j))
    let F := Diagonal.realDiag (fun i : S × (J → Bool) => f i.1)
    let V := Complex.I • K
    let C := ∑ p, logistic β (e (dest p x)-e x)*(f (dest p x)-f x)
    |(PacketThermalReturn.thermalCompress (energy ω) β (pull (evolution K α) F) x x).re -
      (f x+α^2*C)| ≤ ‖commutator V (commutator V (commutator V F))‖*α^3 := by
  dsimp only
  let K := ∑ j, contact e ω j (A (owner j))
  let F := Diagonal.realDiag (fun i : S × (J → Bool) => f i.1)
  let Z := PacketThermalReturn.thermalCompress (S := S) (energy ω) β
  let Q := K*F*K-(1/2:ℂ) • (K*K*F+F*(K*K))
  let C := ∑ p, logistic β (e (dest p x)-e x)*(f (dest p x)-f x)
  have kHerm : Kᴴ=K := by simp [K,Matrix.conjTranspose_sum,contact_hermitian]
  have lin : Z (commutator (Complex.I • K) F)=0 := by
    have zero := thermal_linear_zero e ω (fun j => A (owner j)) β f
    change Z (K*F-F*K)=0 at zero
    have scale (c : ℂ) (M : Mat (S × (J → Bool))) : Z (c • M)=c • Z M := by
      ext i j
      simp only [Z,PacketThermalReturn.thermalCompress,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    unfold commutator
    rw [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,scale,zero,smul_zero]
  have qRow : (Z Q x x).re=C :=
    sharp_syndrome_clock e ω owner A dest herm gaps seed present β f x
  have fRow : (Z F x x).re=f x := by
    simp only [Z,F,PacketThermalReturn.thermalCompress,Diagonal.realDiag,Matrix.diagonal_apply_eq,
      Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re]
    rw [← sum_mul,probabilities_sum,one_mul]
  let M := pull (evolution K α) F-(F+(α:ℂ) • commutator (Complex.I • K) F+(α^2:ℂ) • Q)
  have applyRow : (Z M x x).re = (Z (pull (evolution K α) F) x x).re-(f x+α^2*C) := by
    have realLinear : ∀ U V : Mat (S × (J → Bool)), ∀ a : ℝ,
        Z (U+(a:ℂ) • V) = Z U+(a:ℂ) • Z V := by
      intro U V a
      ext i j
      simp only [Z,PacketThermalReturn.thermalCompress,Matrix.add_apply,Matrix.smul_apply,
        smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro p _
      ring
    have sub (U V : Mat (S × (J → Bool))) : Z (U-V)=Z U-Z V := by
      simpa [sub_eq_add_neg] using realLinear U V (-1)
    simp only [M,sub,realLinear,lin,smul_zero,add_zero,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,Complex.sub_re,Complex.add_re,Complex.ofReal_pow,
      ← Complex.ofReal_pow,Complex.re_ofReal_mul,fRow,qRow]
  rw [← applyRow]
  refine (compress_diag_bound _ _ M x).trans ?_
  have rem := quadratic_remainder K F kHerm hα
  dsimp only at rem
  have eq : (α^2:ℝ) • ((1/2:ℝ) • commutator (Complex.I • K) (commutator (Complex.I • K) F)) =
      (α^2:ℂ) • Q := by
    rw [quadratic_formula]
    change (((α^2:ℝ):ℂ) • Q) = _
    rw [Complex.ofReal_pow]
  have scale (Y : Mat (S × (J → Bool))) :
      (α^2/2:ℝ) • Y = (α^2:ℝ) • ((1/2:ℝ) • Y) := by
    rw [smul_smul,div_eq_mul_inv,one_div]
  rw [scale,eq] at rem
  exact rem

/-- Bare precession cancels in the joint Heisenberg observable of a
clean collision. The equality retains simultaneous overlapping terms. -/
theorem clean_free_cancels (e : S → ℝ) (ω : J → ℝ) (A : J → Mat S)
    (f : S → ℝ) (g t : ℝ) :
    let H₀ := Diagonal.realDiag (bare e (energy ω))
    let K := ∑ j, contact e ω j (A j)
    let F := Diagonal.realDiag (fun i : S × (J → Bool) => f i.1)
    pull (evolution (H₀+(g:ℂ) • K) t) F = pull (evolution K (g*t)) F := by
  dsimp only
  let H₀ := Diagonal.realDiag (bare e (energy ω))
  let K := ∑ j, contact e ω j (A j)
  let F := Diagonal.realDiag (fun i : S × (J → Bool) => f i.1)
  have clean : Commute H₀ ((g:ℂ) • K) := (contact_sum_conserves e ω A).smul_right _
  have factor : evolution (H₀+(g:ℂ) • K) t = evolution H₀ t*evolution K (g*t) := by
    unfold evolution
    rw [smul_add,Matrix.exp_add_of_commute ℂ _ _ ((clean.smul_left _).smul_right _),smul_smul]
    congr 2
    push_cast
    ring
  have herm : H₀ᴴ=H₀ := by simp [H₀,Diagonal.realDiag,Matrix.diagonal_conjTranspose]
  have diag : Commute F H₀ := by
    show F*H₀=H₀*F
    simp only [F,H₀,Diagonal.realDiag,Matrix.diagonal_mul_diagonal,mul_comm]
  have move : Commute F (evolution H₀ t) := (diag.smul_right _).exp_right ℂ
  change pull (evolution (H₀+(g:ℂ) • K) t) F = _
  rw [factor,Thermal.pull,Matrix.conjTranspose_mul]
  have left : (evolution H₀ t)ᴴ*evolution H₀ t=1 :=
    mul_eq_one_comm.mp (evolution_unitary H₀ herm t)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc F (evolution H₀ t),move.eq,Matrix.mul_assoc (evolution H₀ t) F,
    ← Matrix.mul_assoc (evolution H₀ t)ᴴ (evolution H₀ t),left,Matrix.one_mul]
  simp only [Thermal.pull,Matrix.mul_assoc]
  rfl

/-- The clean physical Hamiltonian, including bare chip and packet
energies, gives the logistic clock step with a cubic angle error. -/
theorem clean_collision_clock {P : Type*} [Fintype P] [DecidableEq P]
    (e : S → ℝ) (ω : J → ℝ) (owner : J → P) (A : P → Mat S) (dest : P → S → S)
    (herm : ∀ p, (A p)ᴴ=A p) (gaps : ∀ j, 0 ≤ ω j)
    (seed : ∀ p x y, ‖A p y x‖^2 = if y=dest p x then 1 else 0)
    (present : ∀ p x, ∃! j, owner j=p ∧ |e (dest p x)-e x|=ω j)
    (β : ℝ) (f : S → ℝ) (x : S) {g t : ℝ} (angle : 0 ≤ g*t) :
    let H₀ := Diagonal.realDiag (bare e (energy ω))
    let K := ∑ j, contact e ω j (A (owner j))
    let F := Diagonal.realDiag (fun i : S × (J → Bool) => f i.1)
    let V := Complex.I • K
    let C := ∑ p, logistic β (e (dest p x)-e x)*(f (dest p x)-f x)
    |(PacketThermalReturn.thermalCompress (energy ω) β
        (pull (evolution (H₀+(g:ℂ) • K) t) F) x x).re -
      (f x+(g*t)^2*C)| ≤ ‖commutator V (commutator V (commutator V F))‖*(g*t)^3 := by
  dsimp only
  rw [clean_free_cancels e ω (fun j => A (owner j)) f g t]
  exact finite_angle_clock e ω owner A dest herm gaps seed present β f x angle

section Local
open MemoryProofs.PacketSupport MemoryProofs.PacketIncidence
variable {J X R : Type*} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R]

/-- Only contacts meeting the current support can enter the next bracket.
The support of the result consists of that patch and the incident terms. -/
theorem local_commutator (H : J → Op X R) (patch : J → Finset X) (s : Finset X) (Y : Op X R)
    (support : ∀ j, H j ∈ algebra R (patch j)) (localY : Y ∈ algebra R s)
    (q d : ℕ) (size : ∀ j, (patch j).card ≤ q)
    (degree : ∀ x, (univ.filter fun j => x∈patch j).card ≤ d)
    {h : ℝ} (hh : 0 ≤ h) (strength : ∀ j, ‖H j‖ ≤ h) :
    ∃ t : Finset X, t.card ≤ s.card*(1+d*q) ∧
      commutator (Complex.I • ∑ j, H j) Y ∈ algebra R t ∧
      ‖commutator (Complex.I • ∑ j, H j) Y‖ ≤ 2*h*d*s.card*‖Y‖ := by
  let near := touching s patch
  let t := s ∪ near.biUnion patch
  have count : near.card ≤ s.card*d := cardinal s patch d (fun i _ => degree i)
  have restricted : commutator (Complex.I • ∑ j, H j) Y =
      ∑ j ∈ near, commutator (Complex.I • H j) Y := by
    rw [Finset.smul_sum]
    simp only [commutator,Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.subset_univ near)
    intro j _ far
    have d : Disjoint s (patch j) := Finset.disjoint_left.mpr
      (fun x hx hj => far (mem_touching.mpr ⟨x,hx,hj⟩))
    exact sub_eq_zero.mpr ((disjoint_comm d localY (support j)).smul_right Complex.I).eq.symm
  refine ⟨t, ?_, ?_, ?_⟩
  · have many : (near.biUnion patch).card ≤ near.card*q := by
      refine Finset.card_biUnion_le.trans ?_
      simpa using (Finset.sum_le_sum (fun j _ => size j) :
        (∑ j ∈ near, (patch j).card) ≤ ∑ _j ∈ near, q)
    calc
      t.card ≤ s.card+(near.biUnion patch).card := Finset.card_union_le _ _
      _ ≤ s.card+(s.card*d)*q := Nat.add_le_add_left (many.trans (Nat.mul_le_mul_right _ count)) _
      _ = _ := by ring
  · rw [restricted]
    refine (algebra R t).sum_mem (fun j hj => ?_)
    have y : Y ∈ algebra R t := mono Finset.subset_union_left localY
    have a : Complex.I • H j ∈ algebra R t := by
      apply (algebra R t).smul_mem _ _
      exact mono (fun x hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,hx⟩))
        (support j)
    exact (algebra R t).sub_mem ((algebra R t).mul_mem a y) ((algebra R t).mul_mem y a)
  · have normTerm (j : J) : ‖commutator (Complex.I • H j) Y‖ ≤ 2*h*‖Y‖ := by
      unfold commutator
      have v := (norm_sub_le ((Complex.I • H j)*Y) (Y*(Complex.I • H j))).trans
        (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      simp only [norm_smul,Complex.norm_I,one_mul] at v
      exact v.trans (by nlinarith [mul_le_mul_of_nonneg_right (strength j) (norm_nonneg Y)])
    rw [restricted]
    refine (norm_sum_le ..).trans ((sum_le_sum (fun j _ => normTerm j)).trans ?_)
    simp only [sum_const,nsmul_eq_mul]
    have countR : (near.card:ℝ) ≤ s.card*d := by exact_mod_cast count
    exact (mul_le_mul_of_nonneg_right countR (by positivity)).trans_eq (by ring)

/-- Iterating the incident-support bound three times gives a cubic bound
with constants independent of the total number of chip and packet sites. -/
theorem local_third (H : J → Op X R) (patch : J → Finset X) (s : Finset X) (Y : Op X R)
    (support : ∀ j, H j ∈ algebra R (patch j)) (localY : Y ∈ algebra R s)
    (q d : ℕ) (size : ∀ j, (patch j).card ≤ q)
    (degree : ∀ x, (univ.filter fun j => x∈patch j).card ≤ d)
    {h : ℝ} (hh : 0 ≤ h) (strength : ∀ j, ‖H j‖ ≤ h) :
    let A := Complex.I • ∑ j, H j
    ‖commutator A (commutator A (commutator A Y))‖ ≤
      (2*h*d*s.card)^3*(1+(d:ℝ)*q)^3*‖Y‖ := by
  dsimp only
  let A := Complex.I • ∑ j, H j
  obtain ⟨s₁,n₁,l₁,b₁⟩ := local_commutator H patch s Y support localY q d size degree hh strength
  obtain ⟨s₂,n₂,l₂,b₂⟩ := local_commutator H patch s₁ (commutator A Y) support l₁ q d size degree hh strength
  obtain ⟨_,_,_,b₃⟩ := local_commutator H patch s₂ (commutator A (commutator A Y))
    support l₂ q d size degree hh strength
  have t₁ : (s₁.card:ℝ) ≤ s.card*(1+(d:ℝ)*q) := by exact_mod_cast n₁
  have t₂ : (s₂.card:ℝ) ≤ s₁.card*(1+(d:ℝ)*q) := by exact_mod_cast n₂
  calc
    _ ≤ 2*h*d*s₂.card*‖commutator A (commutator A Y)‖ := b₃
    _ ≤ 2*h*d*(s.card*(1+(d:ℝ)*q)^2)*
        (2*h*d*(s.card*(1+(d:ℝ)*q))*(2*h*d*s.card*‖Y‖)) := by
      have t₃ : (s₂.card:ℝ) ≤ s.card*(1+(d:ℝ)*q)^2 := by
        rw [pow_two,← mul_assoc]
        exact t₂.trans (mul_le_mul_of_nonneg_right t₁ (by positivity))
      gcongr
      exact b₂.trans (by gcongr)
    _ = _ := by ring

end Local
end
end MemoryProofs.PacketRemainder

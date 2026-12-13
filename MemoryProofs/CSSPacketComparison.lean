import MemoryProofs.LogisticLocal

namespace MemoryProofs.CSSPacketComparison
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketRemainder MemoryProofs.LogisticSemigroup MemoryProofs.LogisticLocal
open MemoryProofs.Barrier MemoryProofs.PrivatePacket
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option maxHeartbeats 3200000

variable {I X Z P J : Type*} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
variable (H : Bits I →+ Bits X) (Kz : Bits I →+ Bits Z)
  [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]


private def paritySign (b : ZMod 2) : ℝ := if b=0 then 1 else -1

private theorem paritySign_injective : Function.Injective paritySign := by
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [paritySign]

private theorem paritySign_add (a b : ZMod 2) :
    paritySign (a+b)=paritySign a*paritySign b := by
  fin_cases a <;> fin_cases b <;> norm_num [paritySign]
  decide

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range] in
private theorem checkBit_injective : Function.Injective (checkBit H Kz) := by
  intro a b eq
  apply Prod.ext
  · apply Subtype.ext
    funext x
    exact congrFun eq (.inl x)
  · apply Subtype.ext
    funext x
    exact congrFun eq (.inr x)

omit [Fintype P] [DecidableEq P] [DecidableEq X] [DecidableEq Z] in
/-- The concrete CSS shifts have a separating diagonal charge for each
check. The matched spin sign of each private Gibbs packet preserves
this charge through the full collision, including zero-gap contacts. -/
theorem css_diagonal_closed
    (ω : J → ℝ) (owner : J → P) (A : P → Mat (H.range × Kz.range))
    (flip : P → H.range × Kz.range)
    (seed : ∀ p x y, ‖A p y x‖^2=if y=x+flip p then 1 else 0)
    (β g dt : ℝ) :
    let V := ∑ j, contact (penaltyEnergy H Kz) ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare (penaltyEnergy H Kz) (energy ω))+(g:ℂ) • V) dt
    ∀ f : H.range × Kz.range → ℝ, ∃ v : H.range × Kz.range → ℝ,
      PacketThermalReturn.thermalCompress (energy ω) β
        (pull U (Diagonal.realDiag fun i : (H.range × Kz.range) × (J → Bool) => f i.1)) =
        Diagonal.realDiag v := by
  let charge (d : X ⊕ Z) (a : H.range × Kz.range) := paritySign (checkBit H Kz a d)
  let odd (d : X ⊕ Z) (j : J) := decide (checkBit H Kz (flip (owner j)) d ≠ 0)
  have separates (x y : H.range × Kz.range) (neq : x≠y) : ∃ d, charge d x≠charge d y := by
    by_contra! eq
    exact neq (checkBit_injective H Kz (funext fun d => paritySign_injective (eq d)))
  apply PacketClockBridge.clean_diagonal_closed charge separates (penaltyEnergy H Kz) ω
    (fun j => A (owner j)) odd
  intro d j
  ext y x
  simp only [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal]
  by_cases dest : y=x+flip (owner j)
  · have bits : checkBit H Kz y d = checkBit H Kz x d+checkBit H Kz (flip (owner j)) d := by
      rw [dest]
      cases d <;> rfl
    have sign : PacketCharge.contactSign (odd d) j=paritySign (checkBit H Kz (flip (owner j)) d) := by
      by_cases zero : checkBit H Kz (flip (owner j)) d=0 <;>
        simp [PacketCharge.contactSign,odd,paritySign,zero]
    simp only [sign,charge,bits,paritySign_add,Complex.ofReal_mul]
    ring
  · have zero : A (owner j) y x=0 := by
      have hn : ‖A (owner j) y x‖^2=0 := by simpa only [if_neg dest] using seed (owner j) x y
      exact norm_eq_zero.mp (pow_eq_zero hn)
    simp [zero]

/-- In the repeated physical packet comparison on realizable CSS syndromes,
the classical generator-square envelope follows from the support of each
shell and the Pauli proposal incidence. -/
theorem physical_css_comparison
    (ω : J → ℝ) (owner : J → P) (A : P → Mat (H.range × Kz.range))
    (flip : P → H.range × Kz.range)
    (herm : ∀ p, (A p)ᴴ=A p) (gaps : ∀ j, 0 ≤ ω j)
    (seed : ∀ p x y, ‖A p y x‖^2=if y=x+flip p then 1 else 0)
    (present : ∀ p x, ∃! j, owner j=p ∧
      |penaltyEnergy H Kz (x+flip p)-penaltyEnergy H Kz x|=ω j)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    (f : H.range × Kz.range → ℝ) {t C b growth hNorm η : ℝ} (ht : 0 ≤ t)
    (hb : 1 ≤ b) (hd : 1 ≤ growth) (hH : 0 ≤ hNorm) (hη : 0 ≤ η) (ratio : growth^3*η<1)
    (d q : ℕ) (degree : ∀ x, (univ.filter fun p => checkBit H Kz (flip p) x ≠ 0).card ≤ d)
    (size : ∀ p, (changedChecks H Kz (flip p)).card ≤ q)
    (hC : ((2*(d:ℝ))^2*(1+(d:ℝ)*q)) ≤ C)
    (shell : ℕ → ℕ → H.range × Kz.range → ℝ)
    (expand : ∀ i : ℕ, i < ⌈t/α^2⌉₊ →
      HasSum (shell i) (clock (penaltyEnergy H Kz) (fun p a => a+flip p) β (i*α^2) f))
    (decay : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ‖shell i k‖ ≤ hNorm*η^k)
    (localShell : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ∃ s : Finset (X ⊕ Z),
      (s.card:ℝ) ≤ b*growth^k ∧ Supported (checkBit H Kz) s (shell i k)) :
    let V := ∑ j, contact (penaltyEnergy H Kz) ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare (penaltyEnergy H Kz) (energy ω))+(g:ℂ) • V) dt
    let W := Complex.I • V
    let F (a : H.range × Kz.range → ℝ) := Diagonal.realDiag (fun i : (H.range × Kz.range) × (J → Bool) => a i.1)
    (∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k,
      ‖commutator W (commutator W (commutator W (F (shell i k))))‖ ≤ C*(b*growth^k)^3*‖shell i k‖) →
    ∀ x : H.range × Kz.range, |((fun Z =>
        PacketThermalReturn.thermalCompress (energy ω) β (pull U (Z ⊗ₖ (1:Mat (J → Bool)))))^[⌈t/α^2⌉₊]
          (Diagonal.realDiag f) x x).re-clock (penaltyEnergy H Kz) (fun p a => a+flip p) β t f x| ≤
      (2*(t+1)*(C*b^3*hNorm*(1-growth^3*η)⁻¹)+‖generator (penaltyEnergy H Kz) (fun p a => a+flip p) β f‖)*α := by
  dsimp only
  intro quantum x
  have nonneg : 0 ≤ C := (by positivity : 0 ≤ ((2*(d:ℝ))^2*(1+(d:ℝ)*q))).trans hC
  refine physical_reference_comparison (penaltyEnergy H Kz) ω owner A (fun p a => a+flip p)
    herm gaps seed present β g dt α angle ha ha1 f ht nonneg (zero_le_one.trans hb)
    (zero_le_one.trans hd) hH hη ratio shell expand decay ?_ (css_diagonal_closed H Kz ω owner A flip seed β g dt) quantum x
  intro i hi k
  obtain ⟨s,card,support⟩ := localShell i hi k
  have base : 1 ≤ b*growth^k := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hd)
  exact (css_shell_generator_budget H Kz flip s (shell i k) support β d q degree size base card).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (norm_nonneg _))

end
end MemoryProofs.CSSPacketComparison

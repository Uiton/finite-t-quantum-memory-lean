import MemoryProofs.PacketSectorComparison
import MemoryProofs.LogisticInfluence

namespace MemoryProofs.CSSClockClosure
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketSupport MemoryProofs.PacketSectorComparison MemoryProofs.PrivatePacket
open MemoryProofs.LogisticLocal MemoryProofs.LogisticSemigroup MemoryProofs.LogisticInfluence
open MemoryProofs.Barrier
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option maxHeartbeats 6200000
set_option autoImplicit false

variable {I X Z P J Y K : Type*} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
  [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
variable (H : Bits I →+ Bits X) (Kz : Bits I →+ Bits Z)
  [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]

/-- The repeated CSS comparison now constructs the reference shells
internally. A code supplies the local physical readout extension
for check-supported functions and the physical contact data. -/
theorem physical_css_geometric_comparison
    (ω : J → ℝ) (owner : J → P) (A : P → Mat (H.range × Kz.range))
    (flip : P → H.range × Kz.range)
    (herm : ∀ p, (A p)ᴴ=A p) (gaps : ∀ j, 0 ≤ ω j)
    (seed : ∀ p x y, ‖A p y x‖^2=if y=x+flip p then 1 else 0)
    (present : ∀ p x, ∃! j, owner j=p ∧
      |penaltyEnergy H Kz (x+flip p)-penaltyEnergy H Kz x|=ω j)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    (f : H.range × Kz.range → ℝ) {t C : ℝ} (ht : 0 ≤ t)
    (seedPatch : Finset (X ⊕ Z)) (fLocal : Supported (checkBit H Kz) seedPatch f)
    (d q : ℕ) (degree : ∀ x, (univ.filter fun p => checkBit H Kz (flip p) x ≠ 0).card ≤ d)
    (size : ∀ p, (changedChecks H Kz (flip p)).card ≤ q)
    (hC : ((2*(d:ℝ))^2*(1+(d:ℝ)*q)) ≤ C)
    (E : Matrix (Y → K) ((H.range × Kz.range) × (J → Bool)) ℂ) (iso : Eᴴ*E=1)
    {Check : Type*} [Fintype Check] (B : J → Op Y K)
    (contacts : ∀ j, B j*E=E*contact (penaltyEnergy H Kz) ω j (A (owner j)))
    (support : Check → Finset Y) (anchor packet : J → Y) (flipped : J → Finset Check)
    (incident : ∀ j c, c ∈ flipped j → anchor j ∈ support c)
    (privatePacket : Function.Injective packet) (multip w₀ d₀ : ℕ)
    (width : ∀ c, (support c).card ≤ w₀)
    (degree₀ : ∀ x, (univ.filter (fun c => x ∈ support c)).card ≤ d₀)
    (multiplicity : ∀ x, (univ.filter (fun j => anchor j=x)).card ≤ multip)
    (supported : ∀ j, B j ∈ algebra K (PacketExchangeSupport.contactPatch
      (anchor j) (packet j) (flipped j) support))
    {h : ℝ} (hh : 0 ≤ h) (strength : ∀ j, ‖B j‖ ≤ h)
    (quantumConstant :
      let w := 2+d₀*w₀
      let a := (1+d₀*w₀)*multip+1
      (2*h*(a:ℝ))^3*(1+(a:ℝ)*w)^3 ≤ C)
    (readWidth : ℕ) (hWidth : 1 ≤ readWidth)
    (readout : ∀ (s : Finset (X ⊕ Z)) (a : H.range × Kz.range → ℝ),
      Supported (checkBit H Kz) s a →
      ∃ (t : Finset Y) (O : Op Y K), t.card ≤ readWidth*s.card ∧ O ∈ algebra K t ∧
        ‖O‖ ≤ ‖a‖ ∧ O*E=E*Diagonal.realDiag
          (fun x : (H.range × Kz.range) × (J → Bool) => a x.1)) :
    let growth := ((1+d*q:ℕ):ℝ)
    let μ := Real.log (growth^4)+1
    let η := growth*Real.exp (-μ)
    let cap := (2*(seedPatch.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
    let hNorm := (1+2*(cap*t))*‖f‖
    let b := ((readWidth*max 1 seedPatch.card:ℕ):ℝ)
    let V := ∑ j, contact (penaltyEnergy H Kz) ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare (penaltyEnergy H Kz) (energy ω))+(g:ℂ) • V) dt
    ∀ x : H.range × Kz.range, |((fun Z =>
        PacketThermalReturn.thermalCompress (energy ω) β (pull U (Z ⊗ₖ (1:Mat (J → Bool)))))^[⌈t/α^2⌉₊]
          (Diagonal.realDiag f) x x).re-clock (penaltyEnergy H Kz) (fun p a => a+flip p) β t f x| ≤
      (2*(t+1)*(C*b^3*hNorm*(1-growth^3*η)⁻¹)+‖generator (penaltyEnergy H Kz) (fun p a => a+flip p) β f‖)*α := by
  dsimp only
  let growth := ((1+d*q:ℕ):ℝ)
  let b := ((readWidth*max 1 seedPatch.card:ℕ):ℝ)
  let μ := Real.log (growth^4)+1
  let η := growth*Real.exp (-μ)
  let cap := (2*(seedPatch.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
  let hNorm := (1+2*(cap*t))*‖f‖
  obtain ⟨sh,hH,hη,ratio,expand,decay,localShell⟩ :=
    css_geometric_shells H Kz flip seedPatch β f fLocal d q degree size ht ha
  have hb0 : (1:ℕ) ≤ readWidth*max 1 seedPatch.card :=
    (le_max_left 1 seedPatch.card).trans (Nat.le_mul_of_pos_left _ (zero_lt_one.trans_le hWidth))
  have hb : 1 ≤ b := by dsimp only [b]; exact_mod_cast hb0
  have hd : 1 ≤ growth := by dsimp only [growth]; exact_mod_cast (show 1 ≤ (1+d*q:ℕ) by omega)
  have rootCard : ∀ (s : Finset (X ⊕ Z)) (k : ℕ),
      (s.card:ℝ) ≤ (max 1 seedPatch.card:ℕ)*growth^k → (s.card:ℝ) ≤ b*growth^k := by
    intro s k n
    refine n.trans (mul_le_mul_of_nonneg_right ?_ (by dsimp only [growth]; positivity))
    dsimp only [b]
    exact_mod_cast (Nat.le_mul_of_pos_left (max 1 seedPatch.card) (zero_lt_one.trans_le hWidth))
  refine physical_css_comparison_local H Kz ω owner A flip herm gaps seed present β g dt α
    angle ha ha1 f (C := C) (b := b) (growth := growth) (hNorm := hNorm) (η := η)
    ht hb hd hH hη ratio d q degree size hC sh expand decay ?_
    E iso B contacts support anchor packet flipped incident privatePacket multip w₀ d₀ width degree₀
    multiplicity supported hh strength quantumConstant ?_
  · intro i hi k
    obtain ⟨s,n,supp⟩ := localShell i hi k
    exact ⟨s,rootCard s k n,supp⟩
  · intro i hi k
    obtain ⟨s,n,supp⟩ := localShell i hi k
    obtain ⟨p,O,card,localO,normO,eq⟩ := readout s (sh i k) supp
    refine ⟨p,O,?_,localO,normO,eq⟩
    have cardR : (p.card:ℝ) ≤ (readWidth:ℝ)*s.card := by exact_mod_cast card
    exact cardR.trans ((mul_le_mul_of_nonneg_left n (Nat.cast_nonneg _)).trans_eq
      (by simp only [b,growth,Nat.cast_mul,mul_assoc]))

end
end MemoryProofs.CSSClockClosure

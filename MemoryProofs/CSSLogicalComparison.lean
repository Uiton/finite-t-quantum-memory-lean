import MemoryProofs.PacketLogicalClock

namespace MemoryProofs.CSSLogicalComparison
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketSupport MemoryProofs.PrivatePacket MemoryProofs.PacketCheckReadout
open MemoryProofs.PacketSectorComparison MemoryProofs.LogisticLocal MemoryProofs.LogisticInfluence
open MemoryProofs.LogisticSemigroup MemoryProofs.Barrier MemoryProofs.CSSPhysicalReadout
open MemoryProofs.PacketOperatorClock MemoryProofs.PacketLogicalClock
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I X Z P J Y K N : Type*} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
  [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
variable (H : Bits I →+ Bits X) (Kz : Bits I →+ Bits Z)
  [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
local notation "Syn" => H.range × Kz.range

private theorem bits_equal {a b : ZMod 2} (same : decide (a ≠ 0)=decide (b ≠ 0)) : a=b := by
  fin_cases a <;> fin_cases b <;> simp_all

omit [Fintype X] [Fintype Z] [Fintype H.range] [DecidableEq H.range]
  [Fintype Kz.range] [DecidableEq Kz.range] in
/-- Resolving the local check projectors acts on every logical column
with that syndrome and has the same support and norm estimates. -/
theorem readout_all_columns [Fintype H.range] [Fintype Kz.range]
    (label : N → Syn) (E : Matrix (Y → K) (N × (J → Bool)) ℂ)
    (Zcheck : (X ⊕ Z) → Op Y K) (patch : (X ⊕ Z) → Finset Y)
    (herm : ∀ i, (Zcheck i)ᴴ=Zcheck i) (square : ∀ i, Zcheck i*Zcheck i=1)
    (comm : ∀ i j, Commute (Zcheck i) (Zcheck j))
    (loc : ∀ i, Zcheck i ∈ algebra K (patch i))
    (signs : ∀ i, Zcheck i*E=E*Diagonal.realDiag
      (fun x : N × (J → Bool) => sign (bit H Kz (label x.1) i)))
    (w : ℕ) (width : ∀ i, (patch i).card ≤ w) (s : Finset (X ⊕ Z)) (a : Syn → ℝ)
    (localA : Supported (checkBit H Kz) s a) :
    ∃ O : Op Y K, O ∈ algebra K (s.biUnion patch) ∧
      (s.biUnion patch).card ≤ w*s.card ∧ ‖O‖ ≤ ‖a‖ ∧
      O*E=E*Diagonal.realDiag (fun x : N × (J → Bool) => a (label x.1)) := by
  let Q := fun i => checkProjector (Zcheck i)
  have localP (i : X ⊕ Z) (b : Bool) : Q i b ∈ algebra K (patch i) := by
    let L := algebra K (patch i)
    have base := L.smul_mem (L.sub_mem L.one_mem (loc i)) ((2:ℂ)⁻¹)
    cases b
    · exact L.sub_mem L.one_mem base
    · exact base
  obtain ⟨O,hO,normO,same⟩ := local_readout_of_projectors Q E
    (fun x i => bit H Kz (label x.1) i) patch localP
    (fun i => projector_herm _ (herm i)) (fun i => projector_orth _ (square i))
    (fun i j => projectors_commute (comm i j))
    (fun i => projector_action (Zcheck i) E (fun x => bit H Kz (label x.1) i) (signs i))
    s (fun x => a (label x.1)) ‖a‖ (norm_nonneg _) (fun x => norm_le_pi_norm a (label x.1))
    (fun x y agree => localA (label x.1) (label y.1) (fun i hi => bits_equal (agree i hi)))
  exact ⟨O,hO,(card_biUnion_le_card_mul s patch w (fun i _ => width i)).trans_eq (Nat.mul_comm _ _),
    normO,same⟩

omit [DecidableEq H.range] [DecidableEq Kz.range] in
/-- S15's clean local comparison controls the operator norm on a chip
basis with syndrome labels and arbitrary logical multiplicities. Both
shell budgets use the physical check and contact patches. -/
theorem physical_css_operator_comparison
    (label : N → Syn) (ω : J → ℝ) (owner : J → P) (A : P → Mat N) (flip : P → Syn)
    (herm : ∀ p, (A p)ᴴ=A p) (unitary : ∀ p, (A p)ᴴ*A p=1)
    (shift : ∀ p y x, A p y x ≠ 0 → label y=label x+flip p) (gaps : ∀ j, 0 ≤ ω j)
    (present : ∀ p x, ∃! j, owner j=p ∧
      |penaltyEnergy H Kz (x+flip p)-penaltyEnergy H Kz x|=ω j)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    (f : Syn → ℝ) {t C : ℝ} (ht : 0 ≤ t)
    (seed : Finset (X ⊕ Z)) (fLocal : Supported (checkBit H Kz) seed f)
    (d q : ℕ) (degree : ∀ x, (univ.filter fun p => checkBit H Kz (flip p) x ≠ 0).card ≤ d)
    (size : ∀ p, (changedChecks H Kz (flip p)).card ≤ q)
    (hC : ((2*(d:ℝ))^2*(1+(d:ℝ)*q)) ≤ C)
    (E : Matrix (Y → K) (N × (J → Bool)) ℂ) (iso : Eᴴ*E=1)
    (B : J → Op Y K)
    (contacts : ∀ j, B j*E=E*contact (penaltyEnergy H Kz ∘ label) ω j (A (owner j)))
    (Zcheck : (X ⊕ Z) → Op Y K) (patch : (X ⊕ Z) → Finset Y)
    (checkHerm : ∀ i, (Zcheck i)ᴴ=Zcheck i) (checkSquare : ∀ i, Zcheck i*Zcheck i=1)
    (checkComm : ∀ i j, Commute (Zcheck i) (Zcheck j))
    (checkLocal : ∀ i, Zcheck i ∈ algebra K (patch i))
    (signs : ∀ i, Zcheck i*E=E*Diagonal.realDiag
      (fun x : N × (J → Bool) => sign (bit H Kz (label x.1) i)))
    (anchor packet : J → Y) (privatePacket : Function.Injective packet)
    (incident : ∀ j c, c ∈ changedChecks H Kz (flip (owner j)) → anchor j ∈ patch c)
    (multip w₀ d₀ : ℕ) (wpos : 1 ≤ w₀) (width : ∀ c, (patch c).card ≤ w₀)
    (degree₀ : ∀ x, (univ.filter (fun c => x ∈ patch c)).card ≤ d₀)
    (multiplicity : ∀ x, (univ.filter (fun j => anchor j=x)).card ≤ multip)
    (supported : ∀ j, B j ∈ algebra K (PacketExchangeSupport.contactPatch
      (anchor j) (packet j) (changedChecks H Kz (flip (owner j))) patch))
    {h : ℝ} (hh : 0 ≤ h) (strength : ∀ j, ‖B j‖ ≤ h)
    (quantumConstant :
      let w := 2+d₀*w₀
      let a := (1+d₀*w₀)*multip+1
      (2*h*(a:ℝ))^3*(1+(a:ℝ)*w)^3 ≤ C) :
    let growth := ((1+d*q:ℕ):ℝ)
    let μ := Real.log (growth^4)+1
    let η := growth*Real.exp (-μ)
    let cap := (2*(seed.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
    let hNorm := (1+2*(cap*t))*‖f‖
    let b := ((w₀*max 1 seed.card:ℕ):ℝ)
    let V := ∑ j, contact (penaltyEnergy H Kz ∘ label) ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare (penaltyEnergy H Kz ∘ label) (energy ω))+(g:ℂ) • V) dt
    let dest (p : P) (x : Syn) := x+flip p
    ‖(packetStep U (energy ω) β)^[⌈t/α^2⌉₊] (readout label f) -
      readout label (clock (penaltyEnergy H Kz) dest β t f)‖ ≤
      (2*(t+1)*(C*b^3*hNorm*(1-growth^3*η)⁻¹)+‖generator (penaltyEnergy H Kz) dest β f‖)*α := by
  dsimp only
  let growth := ((1+d*q:ℕ):ℝ)
  let b := ((w₀*max 1 seed.card:ℕ):ℝ)
  let μ := Real.log (growth^4)+1
  let η := growth*Real.exp (-μ)
  let cap := (2*(seed.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
  let hNorm := (1+2*(cap*t))*‖f‖
  have hb : 1 ≤ b := by
    change (1:ℝ) ≤ ((w₀*max 1 seed.card:ℕ):ℝ)
    exact_mod_cast (le_max_left 1 seed.card).trans
      (Nat.le_mul_of_pos_left (max 1 seed.card) (zero_lt_one.trans_le wpos))
  have hd : 1 ≤ growth := by
    change (1:ℝ) ≤ ((1+d*q:ℕ):ℝ)
    exact_mod_cast (show 1 ≤ (1+d*q:ℕ) by omega)
  have hC₀ : 0 ≤ C := (by positivity : 0 ≤ ((2*(d:ℝ))^2*(1+(d:ℝ)*q))).trans hC
  obtain ⟨sh,hH,hη,ratio,expansion,decay,localShell⟩ :=
    css_geometric_shells H Kz flip seed β f fLocal d q degree size ht ha
  refine repeated_operator_clock label (penaltyEnergy H Kz) ω owner A (fun p x => x+flip p)
    herm unitary shift gaps present β g dt f (C := C) (b := b) (d := growth) (h := hNorm) (η := η)
    angle ht ha ha1 hC₀ (zero_le_one.trans hb) (zero_le_one.trans hd) hH hη ratio sh expansion decay ?_ ?_
  · intro i hi k
    obtain ⟨s,n,localS⟩ := localShell i hi k
    obtain ⟨O,loc,card,opNorm,eq⟩ := readout_all_columns H Kz label E Zcheck patch checkHerm checkSquare
      checkComm checkLocal signs w₀ width s (sh i k) localS
    have cardR : ((s.biUnion patch).card:ℝ) ≤ (w₀:ℝ)*s.card := by exact_mod_cast card
    have cardShell : ((s.biUnion patch).card:ℝ) ≤ b*growth^k :=
      cardR.trans ((mul_le_mul_of_nonneg_left n (Nat.cast_nonneg _)).trans_eq
        (by simp only [b,growth,Nat.cast_mul,mul_assoc]))
    have phys := resonant_sector_third E iso B (fun j => contact (penaltyEnergy H Kz ∘ label) ω j (A (owner j)))
      O _ contacts eq patch anchor packet (fun j => changedChecks H Kz (flip (owner j))) incident privatePacket
      multip w₀ d₀ width degree₀ multiplicity _ loc supported hh strength
    dsimp only at phys
    refine phys.trans ?_
    let a := ((1+d₀*w₀)*multip+1:ℕ)
    let w := (2+d₀*w₀:ℕ)
    calc
      _ = ((2*h*(a:ℝ))^3*(1+(a:ℝ)*w)^3)*(((s.biUnion patch).card:ℝ)^3)*‖O‖ := by ring
      _ ≤ C*(b*growth^k)^3*‖sh i k‖ := by
        gcongr
  · intro i hi k
    obtain ⟨s,n,localS⟩ := localShell i hi k
    have n' : (s.card:ℝ) ≤ b*growth^k := n.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [b]; exact_mod_cast Nat.le_mul_of_pos_left (max 1 seed.card) (zero_lt_one.trans_le wpos))
      (pow_nonneg (zero_le_one.trans hd) _))
    have base : 1 ≤ b*growth^k := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hd)
    exact (css_shell_generator_budget H Kz flip s (sh i k) localS β d q degree size base n').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (norm_nonneg _))

end
end MemoryProofs.CSSLogicalComparison

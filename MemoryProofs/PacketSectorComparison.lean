import MemoryProofs.CSSPacketComparison
import MemoryProofs.PacketContactGeometry

namespace MemoryProofs.PacketSectorComparison
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketSupport MemoryProofs.PacketRemainder MemoryProofs.LogisticSemigroup
open MemoryProofs.CSSPacketComparison MemoryProofs.LogisticLocal MemoryProofs.PrivatePacket
open MemoryProofs.Barrier
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option maxHeartbeats 4800000
set_option autoImplicit false

section Sector
variable {I N : Type*} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]

/-- A rectangular isometry bounds the restricted observable by the full operator norm. -/
private theorem sector_bound (E : Matrix I N ℂ) (iso : Eᴴ*E=1) (B : Mat I) (C : Mat N)
    (restricts : B*E=E*C) : ‖C‖ ≤ ‖B‖ := by
  have idNorm : ‖(1:Mat N)‖ ≤ 1 := by
    simpa only [Matrix.diagonal_one] using
      (Diagonal.diag_norm_le (fun _ : N => (1:ℂ)) zero_le_one (fun _ => by simp))
  have sq := Matrix.l2_opNorm_conjTranspose_mul_self E
  rw [iso] at sq
  have nE : ‖E‖ ≤ 1 := by nlinarith [norm_nonneg E]
  have nAdj : ‖Eᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using nE
  have eq : Eᴴ*B*E=C := by
    rw [Matrix.mul_assoc,restricts,← Matrix.mul_assoc,iso,Matrix.one_mul]
  rw [← eq]
  calc
    _ ≤ ‖Eᴴ*B‖*‖E‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Eᴴ*B‖ := mul_le_of_le_one_right (norm_nonneg _) nE
    _ ≤ ‖Eᴴ‖*‖B‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) nAdj

omit [DecidableEq I] [DecidableEq N] in
private theorem sector_commutator (E : Matrix I N ℂ) {B C : Mat I} {b c : Mat N}
    (sameB : B*E=E*b) (sameC : C*E=E*c) :
    commutator B C*E=E*commutator b c := by
  simp only [PacketRemainder.commutator,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,sameB,sameC]
  rw [← Matrix.mul_assoc B E,sameB,← Matrix.mul_assoc C E,sameC]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq N] in
/-- An exact energy match and the bare spin action intertwine each
frequency slice, also inside degenerate eigenspaces. -/
theorem sector_lowering (E : Matrix I N ℂ) (e : I → ℝ) (f : N → ℝ)
    (B : Mat I) (C : Mat N) (ω : ℝ)
    (energy : ∀ i j, E i j ≠ 0 → e i=f j) (action : B*E=E*C) :
    PacketExchangeSupport.lowering e ω B*E=E*PacketExchangeSupport.lowering f ω C := by
  ext i j
  have physical (k : I) :
      (if e k-e i=ω then B i k else 0)*E k j =
        if f j-e i=ω then B i k*E k j else 0 := by
    by_cases zero : E k j=0
    · simp [zero]
    · rw [energy k j zero]
      split_ifs <;> simp
  have restricted (k : N) :
      E i k*(if f j-f k=ω then C k j else 0) =
        if f j-e i=ω then E i k*C k j else 0 := by
    by_cases zero : E i k=0
    · simp [zero]
    · rw [← energy i k zero]
      split_ifs <;> simp
  simp only [Matrix.mul_apply,PacketExchangeSupport.lowering,physical,restricted]
  have entry := congrFun (congrFun action i) j
  by_cases gap : f j-e i=ω
  · simpa only [if_pos gap] using entry
  · simp [gap]

omit [Fintype I] [DecidableEq I] in
private theorem lowering_adjoint (e : I → ℝ) (B : Mat I) (ω : ℝ) :
    (PacketExchangeSupport.lowering e ω B)ᴴ=PacketExchangeSupport.lowering e (-ω) Bᴴ := by
  ext i j
  have same : e i-e j=ω ↔ e j-e i= -ω := by constructor <;> intro a <;> linarith
  simp only [PacketExchangeSupport.lowering,Matrix.conjTranspose_apply,same]
  split_ifs <;> simp

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq N] in
/-- The exact finite-angle contact, with a private spin and the zero-gap
normalization, restricts to the syndrome model on the same sector. -/
theorem sector_contact (E : Matrix I N ℂ) (e : I → ℝ) (f : N → ℝ)
    (B : Mat I) (C : Mat N) (ω : J → ℝ) (j : J)
    (energy : ∀ i k, E i k ≠ 0 → e i=f k)
    (action : B*E=E*C) (hermB : Bᴴ=B) (hermC : Cᴴ=C) :
    contact e ω j B * (E ⊗ₖ (1:Mat (J → Bool))) =
      (E ⊗ₖ (1:Mat (J → Bool))) * contact f ω j C := by
  have low := sector_lowering E e f B C (ω j) energy action
  have adj : (PacketExchangeSupport.lowering e (ω j) B)ᴴ*E =
      E*(PacketExchangeSupport.lowering f (ω j) C)ᴴ := by
    rw [lowering_adjoint,lowering_adjoint,hermB,hermC]
    exact sector_lowering E e f B C (-(ω j)) energy action
  simp only [contact,exchange,PacketCharge.transfer_slices,CarrierSwap.adj_tensor,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,low,adj]

omit [DecidableEq I] [Fintype N] in
theorem sector_tensor_isometry (E : Matrix I N ℂ) (iso : Eᴴ*E=1) :
    (E ⊗ₖ (1:Mat (J → Bool)))ᴴ*(E ⊗ₖ (1:Mat (J → Bool)))=1 := by
  have adj : (E ⊗ₖ (1:Mat (J → Bool)))ᴴ = Eᴴ ⊗ₖ (1:Mat (J → Bool)) := by
    ext ⟨n,p⟩ ⟨i,q⟩
    by_cases same : p=q <;> simp [Matrix.conjTranspose_apply,Matrix.kronecker_apply,
      Matrix.one_apply,same,Ne.symm]
  rw [adj,← Matrix.mul_kronecker_mul,iso,Matrix.one_mul,Matrix.one_kronecker_one]

/-- A sharp readout of the physical basis labels matches the corresponding
sector-diagonal observable and has no larger sup norm. -/
theorem sector_readout (E : Matrix I N ℂ) (read : I → N)
    (sector : ∀ i n, E i n ≠ 0 → read i=n) (f : N → ℝ) :
    Diagonal.realDiag (f ∘ read)*E=E*Diagonal.realDiag f ∧
      ‖Diagonal.realDiag (f ∘ read)‖ ≤ ‖f‖ := by
  refine ⟨?_,Diagonal.diag_norm_le _ (norm_nonneg f) (fun i => ?_)⟩
  · ext i n
    by_cases zero : E i n=0
    · simp [Diagonal.realDiag,zero]
    · simp [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,sector i n zero,mul_comm]
  · simpa only [Complex.norm_real,Function.comp_apply] using norm_le_pi_norm f (read i)

end Sector

section Local
variable {Y K N J : Type*} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
  [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]

/-- The third commutator on the comparison sector is bounded by local
physical contacts on the joint chip and packet tensor product. -/
theorem sector_local_third (E : Matrix (Y → K) N ℂ) (iso : Eᴴ*E=1)
    (B : J → Op Y K) (b : J → Mat N) (A : Op Y K) (a : Mat N)
    (contacts : ∀ j, B j*E=E*b j) (observable : A*E=E*a)
    (patch : J → Finset Y) (s : Finset Y)
    (supported : ∀ j, B j ∈ algebra K (patch j)) (localA : A ∈ algebra K s)
    (w d : ℕ) (size : ∀ j, (patch j).card ≤ w)
    (degree : ∀ y, (univ.filter fun j => y∈patch j).card ≤ d)
    {g : ℝ} (hg : 0 ≤ g) (strength : ∀ j, ‖B j‖ ≤ g) :
    let V := Complex.I • ∑ j, b j
    ‖commutator V (commutator V (commutator V a))‖ ≤
      (2*g*d*s.card)^3*(1+(d:ℝ)*w)^3*‖A‖ := by
  let W := Complex.I • ∑ j, B j
  let V := Complex.I • ∑ j, b j
  have generator : W*E=E*V := by
    simp only [W,V,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum,contacts]
  exact (sector_bound E iso _ _
    (sector_commutator E generator (sector_commutator E generator (sector_commutator E generator
      observable)))).trans (local_third B patch s A supported localA w d size degree hg strength)

/-- For a resonant contact patch, the geometry of the flipped checks
and private packet positions supplies both degree bounds. -/
theorem resonant_sector_third {D : Type*} [Fintype D]
    (E : Matrix (Y → K) N ℂ) (iso : Eᴴ*E=1)
    (B : J → Op Y K) (b : J → Mat N) (A : Op Y K) (a : Mat N)
    (contacts : ∀ j, B j*E=E*b j) (observable : A*E=E*a)
    (support : D → Finset Y) (anchor packet : J → Y) (flipped : J → Finset D)
    (incident : ∀ j c, c ∈ flipped j → anchor j ∈ support c)
    (privatePacket : Function.Injective packet) (z w d : ℕ)
    (width : ∀ c, (support c).card ≤ w)
    (degree : ∀ x, (univ.filter (fun c => x ∈ support c)).card ≤ d)
    (multiplicity : ∀ x, (univ.filter (fun j => anchor j=x)).card ≤ z)
    (s : Finset Y) (localA : A ∈ algebra K s)
    (supported : ∀ j, B j ∈ algebra K (PacketExchangeSupport.contactPatch
      (anchor j) (packet j) (flipped j) support))
    {g : ℝ} (hg : 0 ≤ g) (strength : ∀ j, ‖B j‖ ≤ g) :
    let V := Complex.I • ∑ j, b j
    let q := 2+d*w
    let n := (1+d*w)*z+1
    ‖commutator V (commutator V (commutator V a))‖ ≤
      (2*g*n*s.card)^3*(1+(n:ℝ)*q)^3*‖A‖ := by
  let patch j := PacketExchangeSupport.contactPatch (anchor j) (packet j) (flipped j) support
  have size (j : J) : (patch j).card ≤ 2+d*w := PacketExchangeSupport.contact_size
    (anchor j) (packet j) (flipped j) support d w
    (PacketContactGeometry.flipped_count support anchor flipped incident d degree j) (fun c _ => width c)
  have inc := PacketContactGeometry.resonant_incidence support anchor packet flipped
    incident privatePacket z w d width degree multiplicity
  exact sector_local_third E iso B b A a contacts observable patch s supported localA
    (2+d*w) ((1+d*w)*z+1) size inc hg strength

end Local

section CSS
variable {I X Z P J Y K : Type*} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
  [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
variable (H : Bits I →+ Bits X) (Kz : Bits I →+ Bits Z)
  [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]

/-- This form of the actual repeated-packet comparison derives both
generator envelopes from support incidence. A physical shell witness
intertwines the syndrome-diagonal observable on the comparison sector. -/
theorem physical_css_comparison_local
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
      (s.card:ℝ) ≤ b*growth^k ∧ Supported (checkBit H Kz) s (shell i k))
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
    (physicalShell : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ∃ (s : Finset Y) (O : Op Y K),
      (s.card:ℝ) ≤ b*growth^k ∧ O ∈ algebra K s ∧ ‖O‖ ≤ ‖shell i k‖ ∧
      O*E=E*Diagonal.realDiag (fun x : (H.range × Kz.range) × (J → Bool) => shell i k x.1)) :
    let V := ∑ j, contact (penaltyEnergy H Kz) ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare (penaltyEnergy H Kz) (energy ω))+(g:ℂ) • V) dt
    ∀ x : H.range × Kz.range, |((fun Z =>
        PacketThermalReturn.thermalCompress (energy ω) β (pull U (Z ⊗ₖ (1:Mat (J → Bool)))))^[⌈t/α^2⌉₊]
          (Diagonal.realDiag f) x x).re-clock (penaltyEnergy H Kz) (fun p a => a+flip p) β t f x| ≤
      (2*(t+1)*(C*b^3*hNorm*(1-growth^3*η)⁻¹)+‖generator (penaltyEnergy H Kz) (fun p a => a+flip p) β f‖)*α := by
  apply physical_css_comparison H Kz ω owner A flip herm gaps seed present β g dt α angle ha ha1
    f ht hb hd hH hη ratio d q degree size hC shell expand decay localShell
  intro i hi k
  obtain ⟨s,O,n,supp,hn,eq⟩ := physicalShell i hi k
  let w := 2+d₀*w₀
  let a := (1+d₀*w₀)*multip+1
  refine (resonant_sector_third E iso B (fun j => contact (penaltyEnergy H Kz) ω j (A (owner j))) O _
    contacts eq support anchor packet flipped incident privatePacket multip w₀ d₀ width degree₀
    multiplicity s supp supported hh strength).trans ?_
  have qC : (2*h*(a:ℝ))^3*(1+(a:ℝ)*w)^3 ≤ C := quantumConstant
  have c₀ : 0 ≤ C := (by positivity : 0 ≤ (2*h*(a:ℝ))^3*(1+(a:ℝ)*w)^3).trans qC
  have b₀ : 0 ≤ b*growth^k := mul_nonneg (zero_le_one.trans hb) (pow_nonneg (zero_le_one.trans hd) _)
  calc
    _ = ((2*h*(a:ℝ))^3*(1+(a:ℝ)*w)^3)*(s.card:ℝ)^3*‖O‖ := by ring
    _ ≤ C*(b*growth^k)^3*‖shell i k‖ := by gcongr

end CSS
end
end MemoryProofs.PacketSectorComparison

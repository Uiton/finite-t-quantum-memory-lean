import MemoryProofs.CSSNativeLogicalClock

namespace MemoryProofs.CSSPacketFrequencies
open Finset MemoryProofs.Barrier MemoryProofs.SafeSwap MemoryProofs.LogisticLocal
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSDecodedPauli MemoryProofs.CSSPhysicalContacts
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

section Gap
variable {I X Z : Type*} [Fintype X] [Fintype Z]
variable (H : Bits I →+ Bits X) (Kz : Bits I →+ Bits Z)

/-- The gap is the absolute clean penalty change of a single proposal. -/
def gap (δ x : H.range × Kz.range) : ℝ :=
  |penaltyEnergy H Kz (x+δ)-penaltyEnergy H Kz x|

/-- Among the flipped checks a violation becomes a satisfaction, and
vice versa. The gap is therefore determined by the smaller occupation
count on the two sides of the move. -/
theorem gap_parity_list (δ x : H.range × Kz.range) :
    let m := (changedChecks H Kz δ).card
    gap H Kz δ x ∈ (range (m/2+1)).image (fun k : ℕ => (m:ℝ)-2*(k:ℝ)) := by
  classical
  let s := changedChecks H Kz δ
  let m := s.card
  let n := (s.filter (fun c => checkBit H Kz x c ≠ 0)).card
  let k := min n (m-n)
  have nm : n ≤ m := card_le_card (filter_subset ..)
  have khalf : k ≤ m/2 := by omega
  have flip (c : X ⊕ Z) (hc : c ∈ s) :
      (checkBit H Kz (x+δ) c ≠ 0) ↔ checkBit H Kz x c = 0 := by
    have changed := (mem_filter.mp hc).2
    rw [checkBit_add]
    generalize checkBit H Kz δ c = b at changed ⊢
    generalize checkBit H Kz x c = a
    fin_cases b <;> fin_cases a <;> simp_all
    decide
  have part : s.filter (fun c => checkBit H Kz (x+δ) c ≠ 0) =
      s \ s.filter (fun c => checkBit H Kz x c ≠ 0) := by
    ext c
    by_cases hc : c ∈ s
    · simp [hc,flip c hc]
    · simp [hc]
  have countAfter : (s.filter (fun c => checkBit H Kz (x+δ) c ≠ 0)).card=m-n := by
    rw [part,Finset.card_sdiff (filter_subset ..)]
  have count (a : H.range × Kz.range) :
      incidentEnergy H Kz δ a=((s.filter (fun c => checkBit H Kz a c ≠ 0)).card:ℝ) := by
    simp only [incidentEnergy,← sum_filter,sum_const,nsmul_eq_mul,mul_one,s]
  refine mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le khalf),?_⟩
  change (m:ℝ)-2*(k:ℝ)=gap H Kz δ x
  rw [gap,← abs_neg,neg_sub,incident_drop, count,count,countAfter]
  change (m:ℝ)-2*(k:ℝ)=|(n:ℝ)-((m-n:ℕ):ℝ)|
  rcases le_total n (m-n) with le|ge
  · have leR : (n:ℝ) ≤ ((m-n:ℕ):ℝ) := by exact_mod_cast le
    rw [show k=n from min_eq_left le,abs_of_nonpos (sub_nonpos.mpr leR),Nat.cast_sub nm]
    ring
  · have geR : ((m-n:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast ge
    rw [show k=m-n from min_eq_right ge,abs_of_nonneg (sub_nonneg.mpr geR),Nat.cast_sub nm]
    ring

variable [Fintype H.range] [Fintype Kz.range]

/-- The table deduplicates the absolute gaps of realizable syndromes. -/
def frequencies (δ : H.range × Kz.range) : Finset ℝ :=
  univ.image (gap H Kz δ)

theorem gap_mem (δ x : H.range × Kz.range) :
    gap H Kz δ x ∈ frequencies H Kz δ :=
  mem_image.mpr ⟨x,mem_univ _,rfl⟩

theorem frequency_nonneg (δ : H.range × Kz.range) {v : ℝ}
    (mem : v ∈ frequencies H Kz δ) : 0 ≤ v := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp mem
  exact abs_nonneg _

/-- With unit half-penalties there are at most floor(m/2)+1 absolute gaps
for m flipped checks, including the zero-gap case. -/
theorem frequency_count (δ : H.range × Kz.range) :
    (frequencies H Kz δ).card ≤ (changedChecks H Kz δ).card/2+1 := by
  let m := (changedChecks H Kz δ).card
  have sub : frequencies H Kz δ ⊆ (range (m/2+1)).image (fun k : ℕ => (m:ℝ)-2*(k:ℝ)) := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact gap_parity_list H Kz δ x
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

end Gap

section PacketLabels
variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]

/-- There is exactly one private qubit for each pair of a physical
single-site Pauli and a realizable absolute gap of that Pauli. -/
abbrev Labels := Σ p : I × Axis, ↥(frequencies (rowMap rx) (rowMap rz) (shift rx rz p))

def owner (j : Labels rx rz) : I × Axis := j.1

def frequency (j : Labels rx rz) : ℝ := j.2.val

theorem label_nonneg (j : Labels rx rz) : 0 ≤ frequency rx rz j :=
  frequency_nonneg (rowMap rx) (rowMap rz) (shift rx rz j.1) j.2.property

theorem label_unique (p : I × Axis) (x : syndromeType rx rz) :
    ∃! j : Labels rx rz, owner rx rz j=p ∧ gap (rowMap rx) (rowMap rz) (shift rx rz p) x=frequency rx rz j := by
  let value := gap (rowMap rx) (rowMap rz) (shift rx rz p) x
  let j : Labels rx rz := ⟨p,⟨value,gap_mem _ _ _ x⟩⟩
  refine ⟨j,⟨rfl,rfl⟩,?_⟩
  rintro ⟨q,g⟩ ⟨own,h⟩
  change q=p at own
  subst q
  exact congrArg (Sigma.mk p) (Subtype.ext h.symm)

private def axisIndex : Axis ≃ Fin 3 := Fintype.equivFinOfCardEq (by decide)

/-- The packet multiplicity at any physical site follows from the
number of incident checks and the three Pauli axes. -/
theorem multiplicity (d : ℕ)
    (degree : ∀ p : I × Axis, (changedChecks (rowMap rx) (rowMap rz) (shift rx rz p)).card ≤ d)
    (y : I ⊕ Labels rx rz) :
    (univ.filter (fun j : Labels rx rz => Sum.inl (owner rx rz j).1=y)).card ≤ 3*(d/2+1) := by
  classical
  cases y with
  | inr j => simp
  | inl i =>
    simp only [Sum.inl.injEq]
    apply PacketContactGeometry.label_multiplicity
      (fun j : Labels rx rz => (owner rx rz j).1) (fun j => axisIndex (owner rx rz j).2)
      (frequency rx rz)
      (fun i a => frequencies (rowMap rx) (rowMap rz) (shift rx rz (i,axisIndex.symm a)))
      (d/2+1) _ _ _ i
    · intro j
      simpa only [Equiv.symm_apply_apply] using j.2.property
    · intro i a
      exact (frequency_count _ _ _).trans
        (Nat.add_le_add_right (Nat.div_le_div_right (degree (i,axisIndex.symm a))) 1)
    · rintro ⟨p,u⟩ ⟨q,v⟩ fst snd h
      have eq : p=q := Prod.ext fst (axisIndex.injective snd)
      subst q
      exact congrArg (Sigma.mk p) (Subtype.ext h)

/-- The global register uses at most the per-site bound times the chip
size. Every label already has a distinct physical site by construction. -/
theorem register_card (d : ℕ)
    (degree : ∀ p : I × Axis, (changedChecks (rowMap rx) (rowMap rz) (shift rx rz p)).card ≤ d) :
    Fintype.card (Labels rx rz) ≤ Fintype.card I*(3*(d/2+1)) := by
  classical
  calc
    _ = ∑ p : I × Axis, (frequencies (rowMap rx) (rowMap rz) (shift rx rz p)).card := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_coe]
    _ ≤ ∑ _p : I × Axis, (d/2+1) := sum_le_sum fun p _ =>
      (frequency_count _ _ _).trans
        (Nat.add_le_add_right (Nat.div_le_div_right (degree p)) 1)
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod]
      rw [show Fintype.card Axis=3 by decide]
      exact Nat.mul_assoc ..

end PacketLabels

section Comparison
open Matrix MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketCheckReadout MemoryProofs.CSSPhysicalReadout MemoryProofs.CSSJointBasis
open MemoryProofs.CSSNativeLogicalClock MemoryProofs.PacketOperatorClock MemoryProofs.LogisticSemigroup
open MemoryProofs.PacketLogicalClock (readout)
open MemoryProofs.PrivatePacket (contact)
open MemoryProofs.PacketSupport MemoryProofs.PacketContactConstruction
open scoped Matrix.L2OpNorm

variable {I X Z N : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
  [DecidableEq X] [DecidableEq Z] [Fintype N] [DecidableEq N]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Syn" => syndromeType rx rz
local notation "Sites" => I ⊕ Labels rx rz

private def checkSupport (c : X ⊕ Z) : Finset Sites :=
  patch (chip I (Labels rx rz)) (CSSPauliChecks.row rx rz c)

omit [DecidableEq X] [DecidableEq Z] in
private theorem physical_width (w₀ : ℕ)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (c : X ⊕ Z) : (checkSupport rx rz c).card ≤ w₀ := by
  simpa only [checkSupport,patch,card_map] using width c

omit [DecidableEq X] [DecidableEq Z] in
private theorem physical_degree (d₀ : ℕ)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀) (y : Sites) :
    (univ.filter (fun c => y ∈ checkSupport rx rz c)).card ≤ d₀ := by
  cases y with
  | inl i =>
    have mem (c : X ⊕ Z) : (Sum.inl i : Sites) ∈ checkSupport rx rz c ↔
        CSSPauliChecks.row rx rz c i ≠ 0 := chip_mem_patch (chip I (Labels rx rz)) _ i
    simpa only [mem] using degree i
  | inr j =>
    have none (c : X ⊕ Z) : (Sum.inr j : Sites) ∉ checkSupport rx rz c := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_map.mp h
      change (Sum.inl i : Sites)=Sum.inr j at hi
      cases hi
    simp [none]

omit [DecidableEq X] [DecidableEq Z] in
private theorem flips_of_degree (d₀ : ℕ)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (p : I × Axis) : (changedChecks (rowMap rx) (rowMap rz) (shift rx rz p)).card ≤ d₀ :=
  (CSSPauliComparison.changed_degree rx rz (chip I (Labels rx rz)) p).trans
    (physical_degree rx rz d₀ degree (.inl p.1))

/-- The private qubit, seed site, and flipped check patches specify the
support used by the contact graph. -/
def canonicalPatch (j : Labels rx rz) : Finset Sites :=
  PacketExchangeSupport.contactPatch (Sum.inl (owner rx rz j).1) (Sum.inr j)
    (changedChecks (rowMap rx) (rowMap rz) (shift rx rz (owner rx rz j))) (checkSupport rx rz)

omit [DecidableEq X] [DecidableEq Z] in
/-- The actual native interaction belongs to the local algebra on the
canonical contact graph patch. -/
theorem canonical_contact_local (j : Labels rx rz) :
    nativeContact rx rz (frequency rx rz) (owner rx rz) j ∈ algebra Bool (canonicalPatch rx rz j) := by
  let p := owner rx rz j
  let s := canonicalPatch rx rz j
  have hPauli : raw ((Sum.inl p.1 : Sites),p.2) ∈ algebra Bool s :=
    PacketSupport.site _ (mem_insert_self ..) _
  have hPacket : CSSContactBounds.unitPacket (Sum.inr j : Sites) (frequency rx rz j) ∈ algebra Bool s :=
    PacketSupport.site _ (mem_insert_of_mem (mem_insert_self ..)) _
  have hChecks := incident_hamiltonian_local (rowMap rx) (rowMap rz)
    (fun c => check (chip I (Labels rx rz)) (CSSPauliChecks.row rx rz c) (axis c))
    (shift rx rz p) (checkSupport rx rz) (.inl p.1) (.inr j)
    (fun c => check_local _ _ (axis c))
  exact physical_contact_local s _ _ _ _ _ hPauli hChecks hPacket

omit [DecidableEq X] [DecidableEq Z] in
/-- The graph counts actual frequency labels of the constructed register.
Its degree depends only on check width and check incidence. -/
theorem canonical_overlap_degree (w₀ d₀ : ℕ)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (j : Labels rx rz) :
    (PacketHamiltonianVolterra.overlapGraph (canonicalPatch rx rz) j).card ≤
      (2+d₀*w₀)*((1+d₀*w₀)*(3*(d₀/2+1))+1) := by
  exact PacketContactGeometry.resonant_overlap_degree (checkSupport rx rz)
    (fun k => (Sum.inl (owner rx rz k).1 : Sites)) Sum.inr
    (fun k => changedChecks (rowMap rx) (rowMap rz) (shift rx rz (owner rx rz k)))
    (fun k c hc => (chip_mem_patch (chip I (Labels rx rz)) _ _).mpr
      ((changed_iff rx rz (owner rx rz k) c).mp hc).1)
    Sum.inr_injective (3*(d₀/2+1)) w₀ d₀
    (physical_width rx rz w₀ width) (physical_degree rx rz d₀ degree)
    (multiplicity rx rz d₀ (flips_of_degree rx rz d₀ degree)) j

/-- The local clock constant is fixed by the check width and site
incidence, including the resulting number of private packet labels. -/
def clockConstant (w₀ d₀ : ℕ) : ℝ :=
  let d := (2*w₀:ℕ)
  let a := (1+d₀*w₀)*(3*(d₀/2+1))+1
  let w := 2+d₀*w₀
  max ((2*(d:ℝ))^2*(1+(d:ℝ)*d₀)) ((4*(a:ℝ))^3*(1+(a:ℝ)*w)^3)

/-- The physical comparison constructs the entire private packet
register directly from the two binary check families. The only
geometric inputs are the chip's row width and site incidence. -/
theorem canonical_native_clock
    (U : Matrix (I → Bool) N ℂ) (iso : Uᴴ*U=1) (onto : U*Uᴴ=1) (label : N → Syn)
    (checks : ∀ c, chipCheck rx rz c*U=U*Diagonal.realDiag
      (fun x => sign (bit (rowMap rx) (rowMap rz) (label x) c)))
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    (f : Syn → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (seed : Finset (X ⊕ Z)) (fLocal : Supported (checkBit (rowMap rx) (rowMap rz)) seed f)
    (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀) :
    let ω := frequency rx rz
    let owner := CSSPacketFrequencies.owner rx rz
    let C := clockConstant w₀ d₀
    let d := 2*w₀
    let q := d₀
    let growth := ((1+d*q:ℕ):ℝ)
    let μ := Real.log (growth^4)+1
    let η := growth*Real.exp (-μ)
    let cap := (2*(seed.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
    let hNorm := (1+2*(cap*t))*‖f‖
    let b := ((w₀*max 1 seed.card:ℕ):ℝ)
    let V := ∑ j, contact (penaltyEnergy (rowMap rx) (rowMap rz) ∘ label) ω j (decoded U (owner j))
    let evolutionU := evolution (Diagonal.realDiag (bare (penaltyEnergy (rowMap rx) (rowMap rz) ∘ label) (MemoryProofs.PrivatePacket.energy ω))+(g:ℂ) • V) dt
    let dest (p : I × Axis) (x : Syn) := x+shift rx rz p
    evolution (nativeHamiltonian rx rz ω owner g) dt=joint U*evolutionU*(joint U)ᴴ ∧
    ‖(packetStep evolutionU (MemoryProofs.PrivatePacket.energy ω) β)^[⌈t/α^2⌉₊] (readout label f) -
      readout label (clock (penaltyEnergy (rowMap rx) (rowMap rz)) dest β t f)‖ ≤
      (2*(t+1)*(C*b^3*hNorm*(1-growth^3*η)⁻¹)+‖LogisticSemigroup.generator (penaltyEnergy (rowMap rx) (rowMap rz)) dest β f‖)*α := by
  exact native_logical_clock rx rz U iso onto label checks orth (frequency rx rz)
    (owner rx rz) (label_nonneg rx rz) (label_unique rx rz)
    β g dt α angle ha ha1 f ht seed fLocal (3*(d₀/2+1)) w₀ d₀ wpos
    (physical_width rx rz w₀ width) (physical_degree rx rz d₀ degree)
    (multiplicity rx rz d₀ (flips_of_degree rx rz d₀ degree)) (le_max_left _ _) (le_max_right _ _)

end Comparison
end
end MemoryProofs.CSSPacketFrequencies

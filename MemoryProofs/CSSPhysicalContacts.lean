import MemoryProofs.PacketContactConstruction

namespace MemoryProofs.CSSPhysicalContacts
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketSupport MemoryProofs.PrivatePacket MemoryProofs.PacketCheckReadout
open MemoryProofs.LogisticLocal MemoryProofs.LogisticSemigroup MemoryProofs.Barrier
open MemoryProofs.CSSPhysicalReadout MemoryProofs.PacketContactConstruction
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

section Energy
variable {I X Z : Type*} [Fintype X] [Fintype Z]
variable (H : Bits I →+ Bits X) (Kz : Bits I →+ Bits Z)

def incidentEnergy (δ x : H.range × Kz.range) : ℝ :=
  ∑ i ∈ changedChecks H Kz δ, if checkBit H Kz x i ≠ 0 then 1 else 0

def dropValues (δ : H.range × Kz.range) : Finset ℝ := by
  classical
  exact PacketExchangeSupport.candidates (fun _ : changedChecks H Kz δ => 1)

/-- A Pauli collision changes only the incident check penalties. -/
theorem incident_drop (δ x : H.range × Kz.range) :
    penaltyEnergy H Kz x-penaltyEnergy H Kz (x+δ) =
      incidentEnergy H Kz δ x-incidentEnergy H Kz δ (x+δ) := by
  classical
  simp only [penalty_sum,incidentEnergy,← sum_sub_distrib]
  symm
  apply sum_subset (subset_univ _)
  intro i _ off
  have same := (css_local_moves H Kz (fun _ : Unit => δ)).outside () x i off
  simp only [same,sub_self]

/-- The signed drop belongs to the finite list obtained by assigning a
violation bit to each flipped check. -/
theorem incident_drop_mem (δ x : H.range × Kz.range) :
    incidentEnergy H Kz δ x-incidentEnergy H Kz δ (x+δ) ∈ dropValues H Kz δ := by
  classical
  unfold incidentEnergy dropValues
  rw [← sum_sub_distrib]
  let s := changedChecks H Kz δ
  change (∑ i ∈ s, ((if checkBit H Kz x i ≠ 0 then 1 else 0) -
    (if checkBit H Kz (x+δ) i ≠ 0 then 1 else 0))) ∈
      PacketExchangeSupport.candidates (fun _ : s => (1:ℝ))
  rw [← Finset.sum_attach s]
  let violated (i : s) := decide (checkBit H Kz x i ≠ 0)
  have term (i : s) : ((if checkBit H Kz x i ≠ 0 then 1 else 0) -
      (if checkBit H Kz (x+δ) i ≠ 0 then 1 else 0) : ℝ) =
      (if violated i then 1 else 0)-(if violated i then 0 else 1) := by
    have changed : checkBit H Kz δ i ≠ 0 := (mem_filter.mp i.property).2
    rw [checkBit_add]
    dsimp only [violated]
    generalize checkBit H Kz δ i = a at changed ⊢
    generalize checkBit H Kz x i = b
    fin_cases a <;> fin_cases b <;> simp_all
    decide
  simp_rw [term]
  exact PacketExchangeSupport.local_drop_values (fun _ : s => (1:ℝ)) violated

end Energy

section Physical
variable {I X Z Y K J : Type*} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
variable (H : Bits I →+ Bits X) (Kz : Bits I →+ Bits Z)
  [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]

local notation "Syn" => H.range × Kz.range
local notation "Joint" => Syn × (J → Bool)

/-- Sum of the actual half-penalties of precisely the checks flipped by
the proposal. -/
def incidentHamiltonian (Zcheck : (X ⊕ Z) → Op Y K) (δ : Syn) : Op Y K :=
  ∑ i ∈ changedChecks H Kz δ, PhysicalCNOT.penalty (Zcheck i)

omit [DecidableEq X] [DecidableEq Z] [Fintype H.range] [DecidableEq H.range]
  [Fintype Kz.range] [DecidableEq Kz.range] in
theorem incident_hamiltonian_local (Zcheck : (X ⊕ Z) → Op Y K) (δ : Syn)
    (checkPatch : (X ⊕ Z) → Finset Y) (anchor packet : Y)
    (localCheck : ∀ i, Zcheck i ∈ algebra K (checkPatch i)) :
    incidentHamiltonian H Kz Zcheck δ ∈ algebra K (PacketExchangeSupport.contactPatch
      anchor packet (changedChecks H Kz δ) checkPatch) := by
  apply PacketExchangeSupport.incident_on_contact
  intro i _
  exact (algebra K (checkPatch i)).smul_mem
    ((algebra K (checkPatch i)).sub_mem (algebra K (checkPatch i)).one_mem (localCheck i)) _

variable {L : Type*} [Fintype L] [DecidableEq L]

private theorem lift_diagonal (f : L → ℝ) :
    chipLift (B := J → Bool) (Diagonal.realDiag f) =
      Diagonal.realDiag (fun x : (L × (J → Bool)) => f x.1) := by
  rw [chipLift_apply]
  ext ⟨x,b⟩ ⟨y,c⟩
  by_cases h : x=y <;> by_cases h' : b=c <;>
    simp [Matrix.kronecker_apply,Matrix.one_apply,Diagonal.realDiag,Matrix.diagonal_apply,h,h']

omit [DecidableEq X] [DecidableEq Z] [DecidableEq H.range] [DecidableEq Kz.range]
  [Fintype H.range] [Fintype Kz.range] in
/-- The physical incident Hamiltonian has the CSS penalty eigenvalues
on the same sector used for the collision. -/
theorem incident_hamiltonian_action_labeled (label : L → Syn) (E : Matrix (Y → K) (L × (J → Bool)) ℂ)
    (Zcheck : (X ⊕ Z) → Op Y K) (δ : Syn)
    (sectorCheck : ∀ i, Zcheck i*E=E*Diagonal.realDiag
      (fun x : (L × (J → Bool)) => sign (bit H Kz (label x.1) i))) :
    incidentHamiltonian H Kz Zcheck δ*E=E*chipLift (Diagonal.realDiag (incidentEnergy H Kz δ ∘ label)) := by
  have raw (i : X ⊕ Z) : PhysicalCNOT.penalty (Zcheck i)*E =
      E*Diagonal.realDiag (fun x : (L × (J → Bool)) => if checkBit H Kz (label x.1) i ≠ 0 then 1 else 0) := by
    simpa only [checkProjector,if_true,bit,decide_eq_true_iff] using
      projector_action (Zcheck i) E (fun x => bit H Kz (label x.1) i) (sectorCheck i) true
  rw [lift_diagonal]
  simp only [incidentHamiltonian,Matrix.sum_mul,raw,← Matrix.mul_sum]
  congr 1
  ext x y
  by_cases eq : x=y <;> simp [Diagonal.realDiag,Matrix.diagonal_apply,Matrix.sum_apply,incidentEnergy,eq,Function.comp_apply]

private theorem lift_involutive (E : Matrix (Y → K) (L × (J → Bool)) ℂ) (iso : Eᴴ*E=1)
    (A : Op Y K) (a : Mat L) (square : A*A=1)
    (action : A*E=E*chipLift a) : a*a=1 := by
  have shifted : E*chipLift (a*a) = E := by
    calc
      _ = A*(A*E) := by rw [map_mul,action,← Matrix.mul_assoc A E,action,Matrix.mul_assoc]
      _ = E := by rw [← Matrix.mul_assoc,square,Matrix.one_mul]
  have one : chipLift (B := J → Bool) (a*a)=1 := by
    have h := congrArg (fun B => Eᴴ*B) shifted
    change Eᴴ*(E*chipLift (a*a))=Eᴴ*E at h
    rwa [← Matrix.mul_assoc,iso,Matrix.one_mul] at h
  rw [chipLift_apply,← Matrix.one_kronecker_one] at one
  ext x y
  let b : J → Bool := fun _ => false
  have h := congrFun (congrFun one (x,b)) (y,b)
  simpa only [Matrix.kronecker_apply,Matrix.one_apply_eq,mul_one] using h

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range] in
private theorem shift_twice (x δ : Syn) : (x+δ)+δ=x := by
  rw [add_assoc]
  have two : δ+δ=0 := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> exact CNOT.add_self_bit _
  rw [two,add_zero]

omit [DecidableEq X] [DecidableEq Z] [DecidableEq K] [DecidableEq H.range] [DecidableEq Kz.range]
  [Fintype H.range] [Fintype Kz.range] in
private theorem gap_action (label : L → Syn) (E : Matrix (Y → K) (L × (J → Bool)) ℂ)
    (A N : Op Y K) (a : Mat L) (δ : Syn)
    (dest : ∀ y x, a y x ≠ 0 → label y=label x+δ)
    (square : a*a=1)
    (actionA : A*E=E*chipLift a)
    (actionN : N*E=E*chipLift (Diagonal.realDiag (incidentEnergy H Kz δ ∘ label))) :
    (N-A*N*A)*E=E*chipLift (Diagonal.realDiag
      (fun x => incidentEnergy H Kz δ (label x)-incidentEnergy H Kz δ (label x+δ))) := by
  let e := incidentEnergy H Kz δ
  let near := Diagonal.realDiag (e ∘ label)
  let after := Diagonal.realDiag (fun x => e (label x+δ))
  have move : a*near=after*a := by
    ext y x
    by_cases h : a y x=0
    · simp [near,after,Diagonal.realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,h]
    · have same : label y+δ=label x := by rw [dest y x h,shift_twice]
      simp [near,after,Diagonal.realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,same,mul_comm,Function.comp_apply]
  have conjugate : a*near*a=after := by rw [move,Matrix.mul_assoc,square,Matrix.mul_one]
  have diff : near-after=Diagonal.realDiag (fun x => e (label x)-e (label x+δ)) := by
    ext x y
    by_cases eq : x=y <;> simp [near,after,Diagonal.realDiag,Matrix.diagonal_apply,eq,Function.comp_apply]
  change (N-A*N*A)*E=E*chipLift (Diagonal.realDiag (fun x => e (label x)-e (label x+δ)))
  rw [← diff,map_sub,Matrix.mul_sub,Matrix.sub_mul,actionN]
  congr 1
  rw [Matrix.mul_assoc (A*N),actionA,← Matrix.mul_assoc,Matrix.mul_assoc A N,
    actionN,← Matrix.mul_assoc A E,actionA,Matrix.mul_assoc,
    Matrix.mul_assoc,← map_mul,← map_mul,← Matrix.mul_assoc a near,conjugate]

/-- Construct the S15 contact directly from the chosen Pauli, the flipped
CSS checks, and the selected component of its private packet. -/
def cssContact (Zcheck : (X ⊕ Z) → Op Y K) (δ : Syn) (A R : Op Y K) (ω : ℝ) : Op Y K :=
  physicalContact A (incidentHamiltonian H Kz Zcheck δ) R (dropValues H Kz δ) ω

omit [DecidableEq X] [DecidableEq Z] [DecidableEq H.range] [DecidableEq Kz.range]
  [Fintype H.range] [Fintype Kz.range] in
/-- The same constructed contact has exact local support and intertwines
the syndrome collision on the given joint chip and packet sector. -/
theorem css_contact_spec_labeled (label : L → Syn) (E : Matrix (Y → K) (L × (J → Bool)) ℂ) (iso : Eᴴ*E=1)
    (Zcheck : (X ⊕ Z) → Op Y K) (δ : Syn)
    (A R : Op Y K) (a : Mat L) (ω : J → ℝ) (j : J) (gap₀ : 0 ≤ ω j)
    (hA : Aᴴ=A) (square : A*A=1) (ha : aᴴ=a)
    (dest : ∀ y x, a y x ≠ 0 → label y=label x+δ)
    (actionA : A*E=E*chipLift a)
    (actionR : R*E=E*((1:Mat L) ⊗ₖ packetComponent ω j))
    (adjR : Rᴴ*E=E*((1:Mat L) ⊗ₖ (packetComponent ω j)ᴴ))
    (hermCheck : ∀ i, (Zcheck i)ᴴ=Zcheck i)
    (sectorCheck : ∀ i, Zcheck i*E=E*Diagonal.realDiag
      (fun x : (L × (J → Bool)) => sign (bit H Kz (label x.1) i)))
    (checkPatch : (X ⊕ Z) → Finset Y) (anchor packet : Y)
    (localCheck : ∀ i, Zcheck i ∈ algebra K (checkPatch i))
    (localA : A ∈ algebra K {anchor}) (localR : R ∈ algebra K {packet}) :
    cssContact H Kz Zcheck δ A R (ω j)*E=E*contact (penaltyEnergy H Kz ∘ label) ω j a ∧
      cssContact H Kz Zcheck δ A R (ω j) ∈ algebra K (PacketExchangeSupport.contactPatch
        anchor packet (changedChecks H Kz δ) checkPatch) := by
  let N := incidentHamiltonian H Kz Zcheck δ
  have hN : Nᴴ=N := by
    simp only [N,incidentHamiltonian,Matrix.conjTranspose_sum,PhysicalCNOT.penalty_hermitian _ (hermCheck _)]
  have near := incident_hamiltonian_action_labeled H Kz label E Zcheck δ sectorCheck
  have hD := gap_action H Kz label E A N a δ dest (lift_involutive E iso A a square actionA) actionA near
  refine ⟨physical_contact_action E A N R a (penaltyEnergy H Kz ∘ label) _ ω j gap₀ _
    hA hN ha actionA hD actionR adjR (fun x => incident_drop_mem H Kz δ (label x)) ?_, ?_⟩
  · intro y x nonzero
    change penaltyEnergy H Kz (label x)-penaltyEnergy H Kz (label y)=_
    rw [dest y x nonzero,incident_drop]
  · apply physical_contact_local
    · exact PacketSupport.mono (Finset.singleton_subset_iff.mpr (mem_insert_self ..)) localA
    · exact incident_hamiltonian_local H Kz Zcheck δ checkPatch anchor packet localCheck
    · exact PacketSupport.mono (Finset.singleton_subset_iff.mpr
        (mem_insert_of_mem (mem_insert_self ..))) localR

omit [DecidableEq X] [DecidableEq Z] in
/-- The physical incident Hamiltonian has the CSS penalty eigenvalues
on the same sector used for the collision. -/
theorem incident_hamiltonian_action (E : Matrix (Y → K) Joint ℂ)
    (Zcheck : (X ⊕ Z) → Op Y K) (δ : Syn)
    (sectorCheck : ∀ i, Zcheck i*E=E*Diagonal.realDiag
      (fun x : Joint => sign (bit H Kz x.1 i))) :
    incidentHamiltonian H Kz Zcheck δ*E=E*chipLift (Diagonal.realDiag (incidentEnergy H Kz δ)) := incident_hamiltonian_action_labeled H Kz id E Zcheck δ sectorCheck

omit [DecidableEq X] [DecidableEq Z] in
/-- The same constructed contact has exact local support and intertwines
the syndrome collision on the given joint chip and packet sector. -/
theorem css_contact_spec (E : Matrix (Y → K) Joint ℂ) (iso : Eᴴ*E=1)
    (Zcheck : (X ⊕ Z) → Op Y K) (δ : Syn)
    (A R : Op Y K) (a : Mat Syn) (ω : J → ℝ) (j : J) (gap₀ : 0 ≤ ω j)
    (hA : Aᴴ=A) (square : A*A=1) (ha : aᴴ=a)
    (dest : ∀ y x, a y x ≠ 0 → y=x+δ)
    (actionA : A*E=E*chipLift a)
    (actionR : R*E=E*((1:Mat Syn) ⊗ₖ packetComponent ω j))
    (adjR : Rᴴ*E=E*((1:Mat Syn) ⊗ₖ (packetComponent ω j)ᴴ))
    (hermCheck : ∀ i, (Zcheck i)ᴴ=Zcheck i)
    (sectorCheck : ∀ i, Zcheck i*E=E*Diagonal.realDiag
      (fun x : Joint => sign (bit H Kz x.1 i)))
    (checkPatch : (X ⊕ Z) → Finset Y) (anchor packet : Y)
    (localCheck : ∀ i, Zcheck i ∈ algebra K (checkPatch i))
    (localA : A ∈ algebra K {anchor}) (localR : R ∈ algebra K {packet}) :
    cssContact H Kz Zcheck δ A R (ω j)*E=E*contact (penaltyEnergy H Kz) ω j a ∧
      cssContact H Kz Zcheck δ A R (ω j) ∈ algebra K (PacketExchangeSupport.contactPatch
        anchor packet (changedChecks H Kz δ) checkPatch) :=
  css_contact_spec_labeled H Kz id E iso Zcheck δ A R a ω j gap₀ hA square ha dest
    actionA actionR adjR hermCheck sectorCheck checkPatch anchor packet localCheck localA localR

end Physical

section Comparison
variable {I X Z P J Y K : Type*} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
  [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
variable (H : Bits I →+ Bits X) (Kz : Bits I →+ Bits Z)
  [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]

/-- The CSS clock comparison constructs the physical contacts and local
readouts on a common sector from the underlying check and spin operators. -/
theorem physical_css_comparison_of_local_contacts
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
    (Zcheck : (X ⊕ Z) → Op Y K) (checkPatch : (X ⊕ Z) → Finset Y)
    (hermCheck : ∀ i, (Zcheck i)ᴴ=Zcheck i)
    (squareCheck : ∀ i, Zcheck i*Zcheck i=1)
    (commCheck : ∀ i j, Commute (Zcheck i) (Zcheck j))
    (localCheck : ∀ i, Zcheck i ∈ algebra K (checkPatch i))
    (sectorCheck : ∀ i, Zcheck i*E=E*Diagonal.realDiag
      (fun x : (H.range × Kz.range) × (J → Bool) => sign (bit H Kz x.1 i)))
    (Pauli : P → Op Y K) (R : J → Op Y K) (anchor : P → Y) (packet : J → Y)
    (hermPauli : ∀ p, (Pauli p)ᴴ=Pauli p) (squarePauli : ∀ p, Pauli p*Pauli p=1)
    (shiftPauli : ∀ p, Pauli p*E=E*chipLift (A p))
    (packetAction : ∀ j, R j*E=E*((1:Mat (H.range × Kz.range)) ⊗ₖ packetComponent ω j))
    (packetAdjoint : ∀ j, (R j)ᴴ*E=E*((1:Mat (H.range × Kz.range)) ⊗ₖ (packetComponent ω j)ᴴ))
    (localPauli : ∀ p, Pauli p ∈ algebra K {anchor p})
    (localPacket : ∀ j, R j ∈ algebra K {packet j})
    (incident : ∀ p i, i ∈ changedChecks H Kz (flip p) → anchor p ∈ checkPatch i)
    (privatePacket : Function.Injective packet) (multip w₀ d₀ : ℕ)
    (hWidth : 1 ≤ w₀) (width : ∀ c, (checkPatch c).card ≤ w₀)
    (degree₀ : ∀ x, (univ.filter (fun c => x ∈ checkPatch c)).card ≤ d₀)
    (multiplicity : ∀ x, (univ.filter (fun j => anchor (owner j)=x)).card ≤ multip)
    {h : ℝ} (hh : 0 ≤ h)
    (strength : ∀ j, ‖cssContact H Kz Zcheck (flip (owner j)) (Pauli (owner j)) (R j) (ω j)‖ ≤ h)
    (quantumConstant :
      let w := 2+d₀*w₀
      let a := (1+d₀*w₀)*multip+1
      (2*h*(a:ℝ))^3*(1+(a:ℝ)*w)^3 ≤ C) :
    let growth := ((1+d*q:ℕ):ℝ)
    let μ := Real.log (growth^4)+1
    let η := growth*Real.exp (-μ)
    let cap := (2*(seedPatch.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
    let hNorm := (1+2*(cap*t))*‖f‖
    let b := ((w₀*max 1 seedPatch.card:ℕ):ℝ)
    let V := ∑ j, contact (penaltyEnergy H Kz) ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare (penaltyEnergy H Kz) (energy ω))+(g:ℂ) • V) dt
    ∀ x : H.range × Kz.range, |((fun Z =>
        PacketThermalReturn.thermalCompress (energy ω) β (pull U (Z ⊗ₖ (1:Mat (J → Bool)))))^[⌈t/α^2⌉₊]
          (Diagonal.realDiag f) x x).re-clock (penaltyEnergy H Kz) (fun p a => a+flip p) β t f x| ≤
      (2*(t+1)*(C*b^3*hNorm*(1-growth^3*η)⁻¹)+‖generator (penaltyEnergy H Kz) (fun p a => a+flip p) β f‖)*α := by
  let B (j : J) := cssContact H Kz Zcheck (flip (owner j)) (Pauli (owner j)) (R j) (ω j)
  have dest (p : P) (y x : H.range × Kz.range) (nz : A p y x ≠ 0) : y=x+flip p := by
    by_contra off
    have hn : ‖A p y x‖^2=0 := (seed p x y).trans (if_neg off)
    exact nz (norm_eq_zero.mp (pow_eq_zero hn))
  have spec (j : J) := css_contact_spec H Kz E iso Zcheck (flip (owner j))
    (Pauli (owner j)) (R j) (A (owner j)) ω j (gaps j)
    (hermPauli (owner j)) (squarePauli (owner j)) (herm (owner j)) (dest (owner j))
    (shiftPauli (owner j)) (packetAction j) (packetAdjoint j) hermCheck sectorCheck
    checkPatch (anchor (owner j)) (packet j) localCheck (localPauli (owner j)) (localPacket j)
  exact physical_css_comparison_of_checks H Kz ω owner A flip herm gaps seed present β g dt α
    angle ha ha1 f ht seedPatch fLocal d q degree size hC E iso B (fun j => (spec j).1) checkPatch
    (anchor ∘ owner) packet (fun j => changedChecks H Kz (flip (owner j)))
    (fun j => incident (owner j)) privatePacket multip w₀ d₀ width degree₀ multiplicity
    (fun j => (spec j).2) hh strength quantumConstant
    w₀ hWidth Zcheck checkPatch hermCheck squareCheck commCheck localCheck width sectorCheck

end Comparison
end
end MemoryProofs.CSSPhysicalContacts

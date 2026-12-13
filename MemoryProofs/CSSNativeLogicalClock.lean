import MemoryProofs.CSSDecodedPauli

namespace MemoryProofs.CSSNativeLogicalClock
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketSupport MemoryProofs.PrivatePacket MemoryProofs.PacketCheckReadout
open MemoryProofs.LogisticLocal MemoryProofs.LogisticSemigroup MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPhysicalReadout MemoryProofs.PacketContactConstruction MemoryProofs.CSSPhysicalContacts
open MemoryProofs.CSSContactBounds MemoryProofs.CSSPauliChecks MemoryProofs.CSSJointBasis
open MemoryProofs.CSSDecodedPauli MemoryProofs.CSSLogicalComparison MemoryProofs.PacketOperatorClock
open MemoryProofs.PacketLogicalClock (readout)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {I X Z J N : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Syn" => syndromeType rx rz

/-- The clean chip Hamiltonian is the sum of the actual check penalties,
and the packet Hamiltonian sums the on-site number costs. -/
def nativeBare (ω : J → ℝ) : Op (I ⊕ J) Bool :=
  (∑ i : X ⊕ Z, PhysicalCNOT.penalty (check (chip I J) (CSSPauliChecks.row rx rz i) (axis i))) +
    ∑ j, ModeTensor.localOp (Sum.inr j : I ⊕ J) (Diagonal.realDiag (spinEnergy (ω j)))

/-- One physical frequency label uses its source Pauli, its incident
checks and the selected component of its private qubit. -/
def nativeContact (ω : J → ℝ) (owner : J → I × Axis) (j : J) : Op (I ⊕ J) Bool :=
  cssContact (rowMap rx) (rowMap rz)
    (fun c => check (chip I J) (CSSPauliChecks.row rx rz c) (axis c))
    (shift rx rz (owner j)) (raw ((Sum.inl (owner j).1 : I ⊕ J),(owner j).2))
    (unitPacket (Sum.inr j : I ⊕ J) (ω j)) (ω j)

def nativeHamiltonian (ω : J → ℝ) (owner : J → I × Axis) (g : ℝ) : Op (I ⊕ J) Bool :=
  nativeBare rx rz ω+(g:ℂ) • ∑ j, nativeContact rx rz ω owner j

private theorem packet_number (ω : J → ℝ) (j : J) :
    ModeTensor.localOp j (Diagonal.realDiag (spinEnergy (ω j))) =
      Diagonal.realDiag (fun b : J → Bool => spinEnergy (ω j) (b j)) := by
  ext x y
  by_cases eq : x=y
  · subst y
    simp only [ModeTensor.diag_local,Diagonal.realDiag,Matrix.diagonal_apply_eq]
  · obtain ⟨k,ne⟩ := Function.ne_iff.mp eq
    unfold ModeTensor.localOp ModeTensor.tensor Diagonal.realDiag
    rw [Matrix.diagonal_apply_ne _ eq]
    apply prod_eq_zero (mem_univ k)
    by_cases same : j=k <;> simp [same,Matrix.diagonal_apply,Matrix.one_apply,ne]

omit [DecidableEq X] [DecidableEq Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
/-- The actual physical bare energies are diagonal in the same full
joint basis used for the frequency-selective contacts. -/
theorem native_bare_action (U : Matrix (I → Bool) N ℂ) (label : N → Syn) (ω : J → ℝ)
    (checks : ∀ c, let Q := check (chip I J) (CSSPauliChecks.row rx rz c) (axis c)
      Q*joint U=joint U*Diagonal.realDiag
        (fun x : N × (J → Bool) => sign (bit (rowMap rx) (rowMap rz) (label x.1) c))) :
    nativeBare rx rz ω*joint U=joint U*
      Diagonal.realDiag (bare (penaltyEnergy (rowMap rx) (rowMap rz) ∘ label) (energy ω)) := by
  let E := joint (J := J) U
  let Q (c : X ⊕ Z) := check (chip I J) (CSSPauliChecks.row rx rz c) (axis c)
  let M (j : J) := Diagonal.realDiag (spinEnergy (ω j))
  let a (c : X ⊕ Z) (x : N × (J → Bool)) : ℝ :=
    if checkBit (rowMap rx) (rowMap rz) (label x.1) c ≠ 0 then 1 else 0
  let b (j : J) (x : N × (J → Bool)) := spinEnergy (ω j) (x.2 j)
  have hQ (c : X ⊕ Z) : PhysicalCNOT.penalty (Q c)*E=E*Diagonal.realDiag (a c) := by
    simpa only [checkProjector,if_true,a,bit,decide_eq_true_iff] using
      projector_action (Q c) E (fun x => bit (rowMap rx) (rowMap rz) (label x.1) c) (checks c) true
  have hM (j : J) : ModeTensor.localOp (Sum.inr j : I ⊕ J) (M j)*E=E*Diagonal.realDiag (b j) := by
    have act := packet_action U (ModeTensor.localOp (Sum.inr j : I ⊕ J) (M j)) _
      (lift_packet_site (I := I) j (M j))
    rw [show ModeTensor.localOp j (M j)=Diagonal.realDiag
      (fun x : J → Bool => spinEnergy (ω j) (x j)) from packet_number ω j] at act
    have tensor : (1:Mat N) ⊗ₖ Diagonal.realDiag (fun x : J → Bool => spinEnergy (ω j) (x j)) =
        Diagonal.realDiag (b j) := by
      ext ⟨x,p⟩ ⟨y,q⟩
      by_cases h : x=y <;> by_cases k : p=q <;>
        simp [b,Matrix.kronecker_apply,Matrix.one_apply,Diagonal.realDiag,Matrix.diagonal_apply,h,k]
    rw [tensor] at act
    exact act
  change ((∑ c, PhysicalCNOT.penalty (Q c))+
    ∑ j, ModeTensor.localOp (Sum.inr j : I ⊕ J) (M j))*E=_
  simp only [Matrix.add_mul,Matrix.sum_mul,hQ,hM,← Matrix.mul_sum,← Matrix.mul_add]
  congr 1
  ext x y
  by_cases same : x=y
  · subst y
    simp only [Matrix.add_apply,Matrix.sum_apply,Diagonal.realDiag,Matrix.diagonal_apply_eq,
      ← Complex.ofReal_sum,← Complex.ofReal_add]
    congr 1
    simp [a,b,bare,PrivatePacket.energy,penalty_sum]
  · simp [Matrix.add_apply,Matrix.sum_apply,Diagonal.realDiag,Matrix.diagonal_apply,same]

/-- On distinct chip and private-packet qubits the CSS comparison
constructs all Pauli and contact actions from a complete labeled check
eigenbasis. The Pauli matrices can mix logical states within a shift. -/
theorem native_logical_clock
    (U : Matrix (I → Bool) N ℂ) (iso : Uᴴ*U=1) (onto : U*Uᴴ=1) (label : N → Syn)
    (checks : ∀ c, chipCheck rx rz c*U=U*Diagonal.realDiag
      (fun x => sign (bit (rowMap rx) (rowMap rz) (label x) c)))
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (ω : J → ℝ) (owner : J → I × Axis) (gaps : ∀ j, 0 ≤ ω j)
    (present : ∀ p x, ∃! j, owner j=p ∧
      |penaltyEnergy (rowMap rx) (rowMap rz) (x+shift rx rz p)-penaltyEnergy (rowMap rx) (rowMap rz) x|=ω j)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    (f : Syn → ℝ) {t C : ℝ} (ht : 0 ≤ t)
    (seed : Finset (X ⊕ Z)) (fLocal : Supported (checkBit (rowMap rx) (rowMap rz)) seed f)
    (multip w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (patch (chip I J) (CSSPauliChecks.row rx rz c)).card ≤ w₀)
    (degree₀ : ∀ y, (univ.filter (fun c => y ∈ patch (chip I J) (CSSPauliChecks.row rx rz c))).card ≤ d₀)
    (multiplicity : ∀ y : I ⊕ J, (univ.filter (fun j => Sum.inl (owner j).1=y)).card ≤ multip)
    (hC : ((2*((2*w₀:ℕ):ℝ))^2*(1+((2*w₀:ℕ):ℝ)*d₀)) ≤ C)
    (quantumConstant :
      let w := 2+d₀*w₀
      let a := (1+d₀*w₀)*multip+1
      (4*(a:ℝ))^3*(1+(a:ℝ)*w)^3 ≤ C) :
    let d := 2*w₀
    let q := d₀
    let growth := ((1+d*q:ℕ):ℝ)
    let μ := Real.log (growth^4)+1
    let η := growth*Real.exp (-μ)
    let cap := (2*(seed.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
    let hNorm := (1+2*(cap*t))*‖f‖
    let b := ((w₀*max 1 seed.card:ℕ):ℝ)
    let V := ∑ j, contact (penaltyEnergy (rowMap rx) (rowMap rz) ∘ label) ω j (decoded U (owner j))
    let evolutionU := evolution (Diagonal.realDiag (bare (penaltyEnergy (rowMap rx) (rowMap rz) ∘ label) (energy ω))+(g:ℂ) • V) dt
    let dest (p : I × Axis) (x : Syn) := x+shift rx rz p
    evolution (nativeHamiltonian rx rz ω owner g) dt=joint U*evolutionU*(joint U)ᴴ ∧
    ‖(packetStep evolutionU (energy ω) β)^[⌈t/α^2⌉₊] (readout label f) -
      readout label (clock (penaltyEnergy (rowMap rx) (rowMap rz)) dest β t f)‖ ≤
      (2*(t+1)*(C*b^3*hNorm*(1-growth^3*η)⁻¹)+‖generator (penaltyEnergy (rowMap rx) (rowMap rz)) dest β f‖)*α := by
  let H := rowMap rx
  let K := rowMap rz
  let E := joint (J := J) U
  let chk (c : X ⊕ Z) := check (chip I J) (CSSPauliChecks.row rx rz c) (axis c)
  let supp (c : X ⊕ Z) := patch (chip I J) (CSSPauliChecks.row rx rz c)
  let PA (p : I × Axis) := raw ((Sum.inl p.1 : I ⊕ J),p.2)
  let R (j : J) := unitPacket (Sum.inr j : I ⊕ J) (ω j)
  let δ := shift rx rz
  let a := decoded U
  let B (j : J) := nativeContact rx rz ω owner j
  have hPA (p : I × Axis) : (PA p)ᴴ=PA p := raw_herm _
  have sqPA (p : I × Axis) : PA p*PA p=1 := raw_square _
  have checkHerm (c : X ⊕ Z) : (chk c)ᴴ=chk c := check_herm _ _ _
  have checkSquare (c : X ⊕ Z) : chk c*chk c=1 := check_square _ _ _
  have checkLocal (c : X ⊕ Z) : chk c ∈ algebra Bool (supp c) := check_local _ _ _
  have checkComm (c b : X ⊕ Z) : Commute (chk c) (chk b) := checks_comm _ rx rz orth c b
  have signs (c : X ⊕ Z) : chk c*E=E*Diagonal.realDiag
      (fun x : N × (J → Bool) => sign (bit H K (label x.1) c)) := by
    rw [← lift_realDiag (B := J → Bool) (fun x : N => sign (bit H K (label x) c))]
    exact chip_action U (chk c) (chipCheck rx rz c) _
      (lift_check (J := J) (CSSPauliChecks.row rx rz c) (axis c)) (checks c)
  have pauliAction (p : I × Axis) : PA p*E=E*chipLift (a p) :=
    chip_action U (PA p) (raw p) (a p) (lift_chip_site p.1 (spin p.2)) (decoded_action U onto p)
  have packetAction (j : J) : R j*E=E*((1:Mat N) ⊗ₖ packetComponent ω j) :=
    packet_action U (R j) _ (lift_packet_site j (if ω j=0 then PrivatePacket.flip else raising))
  have packetAdj (j : J) : (R j)ᴴ*E=E*((1:Mat N) ⊗ₖ (packetComponent ω j)ᴴ) := by
    apply packet_action
    let r : Mat Bool := if ω j=0 then PrivatePacket.flip else raising
    change ((ModeTensor.localOp (Sum.inr j : I ⊕ J) r)ᴴ).submatrix (split I J).symm (split I J).symm = _
    rw [ModeTensor.local_adjoint,lift_packet_site]
    change _=(1:Mat (I → Bool)) ⊗ₖ (ModeTensor.localOp j r)ᴴ
    rw [ModeTensor.local_adjoint]
  have localPA (p : I × Axis) : PA p ∈ algebra Bool {(Sum.inl p.1 : I ⊕ J)} :=
    PacketSupport.site _ (mem_singleton_self _) _
  have localR (j : J) : R j ∈ algebra Bool {(Sum.inr j : I ⊕ J)} :=
    PacketSupport.site _ (mem_singleton_self _) _
  have move := decoded_shift rx rz U label checks
  have jointIso : Eᴴ*E=1 := joint_iso U iso
  have spec (j : J) := css_contact_spec_labeled H K label E jointIso chk (δ (owner j)) (PA (owner j))
    (R j) (a (owner j)) ω j (gaps j) (hPA _) (sqPA _) (decoded_herm U _) (move _) (pauliAction _)
    (packetAction j) (packetAdj j) checkHerm signs supp (Sum.inl (owner j).1) (Sum.inr j)
    checkLocal (localPA _) (localR j)
  have anti (p : I × Axis) (c : X ⊕ Z) (changed : c ∈ changedChecks H K (δ p)) :
      PA p*chk c= -(chk c*PA p) :=
    PacketContactNorm.tensor_anticommute_at _ _ _
      (flipped_factor_anticommute (chip I J) rx rz p c changed)
  have strength (j : J) : ‖B j‖ ≤ 2 :=
    (css_contact_norm H K chk (δ (owner j)) (PA (owner j)) (R j) (ω j)
      checkHerm checkSquare checkComm (hPA _) (sqPA _) (anti _)
      (PacketContactNorm.packet_component_norm (fun _ : I ⊕ J => ω j) (.inr j))).trans
      (PacketContactNorm.twice_coupling_scale_le (ω j))
  have degree (c : X ⊕ Z) := (CSSPauliComparison.proposal_degree rx rz (chip I J) c).le.trans
    (Nat.mul_le_mul_left 2 (width c))
  have size (p : I × Axis) := (CSSPauliComparison.changed_degree rx rz (chip I J) p).trans
    (degree₀ (.inl p.1))
  constructor
  · let Hdiag := Diagonal.realDiag (bare (penaltyEnergy H K ∘ label) (energy ω))+
        (g:ℂ) • ∑ j, contact (penaltyEnergy H K ∘ label) ω j (a (owner j))
    have bareActs : nativeBare rx rz ω*E=E*Diagonal.realDiag
        (bare (penaltyEnergy H K ∘ label) (energy ω)) := native_bare_action rx rz U label ω signs
    have ham : nativeHamiltonian rx rz ω owner g*E=E*Hdiag := by
      change (nativeBare rx rz ω+(g:ℂ) • ∑ j, B j)*E=E*Hdiag
      simp only [Hdiag,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,
        Matrix.mul_sum,bareActs,show ∀ j, B j*E=E*contact (penaltyEnergy H K ∘ label) ω j (a (owner j))
          from fun j => (spec j).1]
    have through := evolution_action E _ _ ham dt
    have full : E*Eᴴ=1 := joint_onto U onto
    change evolution (nativeHamiltonian rx rz ω owner g) dt=E*evolution Hdiag dt*Eᴴ
    rw [← through,Matrix.mul_assoc,full,Matrix.mul_one]
  · exact physical_css_operator_comparison H K label ω owner a δ
      (decoded_herm U) (decoded_unitary U iso onto) move gaps present
      β g dt α angle ha ha1 f ht seed fLocal (2*w₀) d₀ degree size hC E jointIso B
      (fun j => (spec j).1) chk supp checkHerm checkSquare checkComm checkLocal signs
      (fun j => Sum.inl (owner j).1) Sum.inr Sum.inr_injective
      (fun j c hc => (chip_mem_patch (chip I J) _ _).mpr ((changed_iff rx rz (owner j) c).mp hc).1)
      multip w₀ d₀ wpos width degree₀ multiplicity (fun j => (spec j).2) (by norm_num) strength
      (by simpa only [show (2:ℝ)*2=4 by norm_num] using quantumConstant)

end
end MemoryProofs.CSSNativeLogicalClock

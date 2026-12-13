import MemoryProofs.CSSPhysicalReadout

namespace MemoryProofs.PacketContactConstruction
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketSupport
open MemoryProofs.PrivatePacket MemoryProofs.ResonantPackets MemoryProofs.PacketExchangeSupport
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

section Transport
variable {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]

/-- Polynomial evaluation preserves an intertwining relation for rectangular
matrices, including the scalar identity term. -/
theorem aeval_action (E : Matrix I S ℂ) {D : Mat I} {d : Mat S}
    (same : D*E=E*d) (p : Polynomial ℂ) :
    Polynomial.aeval D p*E=E*Polynomial.aeval d p := by
  have powers (n : ℕ) : D^n*E=E*d^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',Matrix.mul_assoc,ih,← Matrix.mul_assoc D E,same,Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,Matrix.add_mul,Matrix.mul_add,hp,hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,powers]

private theorem aeval_action_right (E : Matrix S I ℂ) {D : Mat I} {d : Mat S}
    (same : E*D=d*E) (p : Polynomial ℂ) :
    E*Polynomial.aeval D p=Polynomial.aeval d p*E := by
  have powers (n : ℕ) : E*D^n=d^n*E := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,← Matrix.mul_assoc E,ih,Matrix.mul_assoc,same,← Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,Matrix.mul_add,Matrix.add_mul,hp,hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,powers]

omit [DecidableEq I] [DecidableEq S] in
private theorem adjoint_action_of_herm (E : Matrix I S ℂ) {A : Mat I} {a : Mat S}
    (same : A*E=E*a) (hA : Aᴴ=A) (ha : aᴴ=a) : Eᴴ*A=a*Eᴴ := by
  simpa only [Matrix.conjTranspose_mul,hA,ha] using congrArg Matrix.conjTranspose same

omit [DecidableEq I] [DecidableEq S] in
private theorem transfer_action (E : Matrix I S ℂ) {A R : Mat I} {a r : Mat S}
    (sameA : A*E=E*a) (sameR : R*E=E*r) : (A*R)*E=E*(a*r) := by
  rw [Matrix.mul_assoc,sameR,← Matrix.mul_assoc A E,sameA,Matrix.mul_assoc]

/-- Lift a chip operator through the identity of the packet register. -/
def chipLift {B : Type*} [Fintype B] [DecidableEq B] : Mat S →ₐ[ℂ] Mat (S × B) :=
  { toFun := fun M => M ⊗ₖ (1:Mat B)
    map_one' := Matrix.one_kronecker_one
    map_mul' := fun M N => by rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    map_zero' := Matrix.zero_kronecker _
    map_add' := fun M N => Matrix.add_kronecker M N _
    commutes' := fun c => by
      simp only [Algebra.algebraMap_eq_smul_one,Matrix.smul_kronecker,Matrix.one_kronecker_one] }

theorem chipLift_apply {B : Type*} [Fintype B] [DecidableEq B] (M : Mat S) :
    chipLift M=M ⊗ₖ (1:Mat B) := rfl

/-- The physical polynomial selector and its adjoint act as the exact
syndrome lowering slice on the same joint sector. -/
theorem polynomial_slice_action {J : Type*} [Fintype J] [DecidableEq J]
    (E : Matrix I (S × (J → Bool)) ℂ) (A N : Mat I)
    (a : Mat S) (e drop : S → ℝ) (values : Finset ℝ) (ω : ℝ)
    (hA : Aᴴ=A) (hN : Nᴴ=N) (ha : aᴴ=a)
    (actionA : A*E=E*(a ⊗ₖ (1:Mat (J → Bool))))
    (actionD : (N-A*N*A)*E=E*(Diagonal.realDiag drop ⊗ₖ (1:Mat (J → Bool))))
    (all : ∀ x, drop x ∈ values)
    (gap : ∀ y x, a y x ≠ 0 → e x-e y=drop x) :
    let P := A*Polynomial.aeval (N-A*N*A) (gapPolynomial values ω)
    let L := lowering e ω a ⊗ₖ (1:Mat (J → Bool))
    P*E=E*L ∧ Pᴴ*E=E*Lᴴ := by
  let B := Mat (J → Bool)
  have dh : (N-A*N*A)ᴴ=N-A*N*A := by
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hA,hN,Matrix.mul_assoc]
  have hd : (Diagonal.realDiag drop)ᴴ=Diagonal.realDiag drop := by
    ext x y
    by_cases h : x=y <;> simp [Diagonal.realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,Ne.symm]
  have lh : (Diagonal.realDiag drop ⊗ₖ (1:B))ᴴ=Diagonal.realDiag drop ⊗ₖ (1:B) := by
    rw [CarrierSwap.adj_tensor,Matrix.conjTranspose_one,hd]
  have ah : (a ⊗ₖ (1:B))ᴴ=a ⊗ₖ (1:B) := by rw [CarrierSwap.adj_tensor,Matrix.conjTranspose_one,ha]
  have poly := aeval_action E actionD (gapPolynomial values ω)
  have polyRight := aeval_action_right Eᴴ (adjoint_action_of_herm E actionD dh lh) (gapPolynomial values ω)
  have matchSlice : (a ⊗ₖ (1:B))*Polynomial.aeval (Diagonal.realDiag drop ⊗ₖ (1:B)) (gapPolynomial values ω) =
      lowering e ω a ⊗ₖ (1:B) := by
    rw [← chipLift_apply,← chipLift_apply,Polynomial.aeval_algHom_apply,← map_mul]
    exact congrArg (chipLift (B := J → Bool)) (lowering_eq e drop ω a values all gap).symm
  constructor
  · rw [Matrix.mul_assoc,poly,← Matrix.mul_assoc A E,actionA,Matrix.mul_assoc,matchSlice]
  · have right := adjoint_action_of_herm E actionA hA ah
    have h : Eᴴ*(A*Polynomial.aeval (N-A*N*A) (gapPolynomial values ω)) =
        (lowering e ω a ⊗ₖ (1:B))*Eᴴ := by
      rw [← Matrix.mul_assoc,right,Matrix.mul_assoc,polyRight,← Matrix.mul_assoc,matchSlice]
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose h

end Transport

section Contacts
variable {Y K S J : Type*} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
  [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

/-- A positive packet gap selects its raising component. A zero gap
selects the full private spin flip. -/
def packetComponent (ω : J → ℝ) (j : J) : Mat (J → Bool) :=
  ModeTensor.localOp j (if ω j=0 then PrivatePacket.flip else raising)

/-- Physical contact built from the local check-energy polynomial and
one private packet component, with the same zero-gap scale as the exchange. -/
def physicalContact (A N R : Op Y K) (values : Finset ℝ) (ω : ℝ) : Op Y K :=
  let P := A*Polynomial.aeval (N-A*N*A) (gapPolynomial values ω)
  (couplingScale ω:ℂ) • (P*R+(P*R)ᴴ)

theorem physical_contact_local (s : Finset Y) (A N R : Op Y K) (values : Finset ℝ) (ω : ℝ)
    (localA : A ∈ algebra K s) (localN : N ∈ algebra K s) (localR : R ∈ algebra K s) :
    physicalContact A N R values ω ∈ algebra K s :=
  (algebra K s).smul_mem (contact_on_patch s A N R localA localN localR values ω) _

/-- The constructed physical contact restricts to the joint collision
operator, with the adjoint summand and zero-frequency prefactor included. -/
theorem physical_contact_action (E : Matrix (Y → K) (S × (J → Bool)) ℂ)
    (A N R : Op Y K) (a : Mat S) (e drop : S → ℝ)
    (ω : J → ℝ) (j : J) (gaps : 0 ≤ ω j) (values : Finset ℝ)
    (hA : Aᴴ=A) (hN : Nᴴ=N) (ha : aᴴ=a)
    (actionA : A*E=E*(a ⊗ₖ (1:Mat (J → Bool))))
    (actionD : (N-A*N*A)*E=E*(Diagonal.realDiag drop ⊗ₖ (1:Mat (J → Bool))))
    (actionR : R*E=E*((1:Mat S) ⊗ₖ packetComponent ω j))
    (adjR : Rᴴ*E=E*((1:Mat S) ⊗ₖ (packetComponent ω j)ᴴ))
    (all : ∀ x, drop x ∈ values)
    (gap : ∀ y x, a y x ≠ 0 → e x-e y=drop x) :
    physicalContact A N R values (ω j)*E=E*contact e ω j a := by
  have ⟨low,adj⟩ := polynomial_slice_action E A N a e drop values (ω j) hA hN ha actionA actionD all gap
  have base : lowering (fun x => -energy ω x) (ω j) (ModeTensor.localOp j PrivatePacket.flip) =
      packetComponent ω j := by
    obtain eq|pos := gaps.eq_or_lt
    · simp [packetComponent,eq.symm,zero_packet_slice ω j eq.symm]
    · simp [packetComponent,pos.ne',positive_packet_slice ω j pos]
  let P := A*Polynomial.aeval (N-A*N*A) (gapPolynomial values (ω j))
  let L := lowering e (ω j) a
  let r := packetComponent ω j
  rw [contact,exchange,PacketCharge.transfer_slices,base]
  change ((couplingScale (ω j):ℂ) • (P*R+(P*R)ᴴ))*E =
    E*((couplingScale (ω j):ℂ) • (L ⊗ₖ r + (L ⊗ₖ r)ᴴ))
  rw [Matrix.conjTranspose_mul P R]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add]
  have left : (P*R)*E=E*(L ⊗ₖ r) := by
    rw [transfer_action E low actionR,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have right : (Rᴴ*Pᴴ)*E=E*(L ⊗ₖ r)ᴴ := by
    rw [transfer_action E adjR adj]
    simp only [CarrierSwap.adj_tensor,Matrix.conjTranspose_one]
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [left,right]

end Contacts
end
end MemoryProofs.PacketContactConstruction

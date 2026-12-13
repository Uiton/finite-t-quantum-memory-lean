import MemoryProofs.PacketOperatorClock

namespace MemoryProofs.FreshPacketStream
open Matrix Finset MemoryProofs.Thermal MemoryProofs.ResonantPackets
open MemoryProofs.PacketThermalReturn MemoryProofs.PacketOperatorClock
open MemoryProofs.PacketContactConstruction (chipLift chipLift_apply)
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

section Composition
variable {S B R : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R]

def pairEnergy (b : B → ℝ) (r : R → ℝ) (p : B × R) : ℝ := b p.1+r p.2

omit [DecidableEq B] [DecidableEq R] in
theorem product_probability (b : B → ℝ) (r : R → ℝ) (β : ℝ) (p : B × R) :
    probability (pairEnergy b r) β p=probability b β p.1*probability r β p.2 := by
  have expand (x : B × R) : Real.exp (-β*pairEnergy b r x)=
      Real.exp (-β*b x.1)*Real.exp (-β*r x.2) := by
    rw [pairEnergy,mul_add,Real.exp_add]
  unfold probability
  simp only [expand,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,div_mul_div_comm]

def firstChart : (S × (B × R)) ≃ ((S × B) × R) := (Equiv.prodAssoc S B R).symm

def laterChart : (S × (B × R)) ≃ ((S × R) × B) where
  toFun x := ((x.1,x.2.2),x.2.1)
  invFun x := (x.1.1,x.2,x.1.2)
  left_inv := by rintro ⟨s,b,r⟩; rfl
  right_inv := by rintro ⟨⟨s,r⟩,b⟩; rfl

/-- The chip first meets the first packet and then the remaining stream.
The first packet is kept as an idle register in the second operation. -/
def compose (U : Mat (S × B)) (V : Mat (S × R)) : Mat (S × (B × R)) :=
  (chipLift (B := B) V).submatrix laterChart laterChart *
    (chipLift (B := R) U).submatrix firstChart firstChart

omit [DecidableEq S] [DecidableEq B] [DecidableEq R] in
private theorem pull_reindex {A C : Type*} [Fintype A] [Fintype C] (U O : Mat A) (f : C ≃ A) :
    pull (U.submatrix f f) (O.submatrix f f)=(pull U O).submatrix f f := by
  simp only [pull,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]

private theorem lift_pull {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    (U O : Mat A) : pull (chipLift (B := C) U) (chipLift O)=chipLift (pull U O) := by
  simp only [chipLift_apply,pull,CarrierSwap.adj_tensor,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]

private theorem lift_first (O : Mat S) :
    chipLift (B := B × R) O =
      (chipLift (B := R) (chipLift (B := B) O)).submatrix firstChart firstChart := by
  ext ⟨x,b,r⟩ ⟨y,c,q⟩
  by_cases h : b=c <;> by_cases k : r=q <;>
    simp [chipLift_apply,Matrix.kronecker_apply,Matrix.one_apply,firstChart,h,k]

private theorem lift_later (O : Mat S) :
    chipLift (B := B × R) O =
      (chipLift (B := B) (chipLift (B := R) O)).submatrix laterChart laterChart := by
  ext ⟨x,b,r⟩ ⟨y,c,q⟩
  by_cases h : b=c <;> by_cases k : r=q <;>
    simp [chipLift_apply,Matrix.kronecker_apply,Matrix.one_apply,laterChart,h,k]

omit [Fintype S] [DecidableEq S] [DecidableEq B] [DecidableEq R] in
private theorem compress_pair (b : B → ℝ) (r : R → ℝ) (β : ℝ) (Z : Mat (S × (B × R))) :
    thermalCompress (pairEnergy b r) β Z =
      thermalCompress b β
        (thermalCompress r β (Z.submatrix firstChart.symm firstChart.symm)) := by
  ext x y
  simp only [thermalCompress,Fintype.sum_prod_type,product_probability,Complex.ofReal_mul,
    mul_sum,mul_assoc,Matrix.submatrix_apply,firstChart,Equiv.symm_symm,Equiv.prodAssoc_apply]

private theorem compress_right (r : R → ℝ) (β : ℝ) (A : Mat (S × B)) (Z : Mat ((S × B) × R)) :
    thermalCompress r β (Z*chipLift A)=thermalCompress r β Z*A := by
  ext x y
  have step (v : R) (k : S × B) :
      (∑ q : R, Z (x,v) (k,q) * (A ⊗ₖ (1:Mat R)) (k,q) (y,v))=Z (x,v) (k,v)*A k y := by
    simp only [Matrix.kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',mem_univ,if_true]
  have product (v : R) : (Z*chipLift (B := R) A) (x,v) (y,v)=
      ∑ k : S × B, Z (x,v) (k,v)*A k y := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [chipLift_apply,step]
  change (∑ v : R, (probability r β v : ℂ) * (Z*chipLift (B := R) A) (x,v) (y,v)) = _
  rw [Matrix.mul_apply]
  simp only [thermalCompress,product,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

private theorem compress_left (r : R → ℝ) (β : ℝ) (A : Mat (S × B)) (Z : Mat ((S × B) × R)) :
    thermalCompress r β (chipLift A*Z)=A*thermalCompress r β Z := by
  have adj (X : Mat ((S × B) × R)) :
      (thermalCompress r β X)ᴴ=thermalCompress r β Xᴴ := by
    ext i j
    simp only [thermalCompress,Matrix.conjTranspose_apply,map_sum,map_mul,Complex.star_def,
      Complex.conj_ofReal,mul_comm]
  have liftAdj : (chipLift (B := R) A)ᴴ=chipLift Aᴴ := by
    simp only [chipLift_apply,CarrierSwap.adj_tensor,Matrix.conjTranspose_one]
  have h := congrArg Matrix.conjTranspose (compress_right r β Aᴴ Zᴴ)
  rw [adj,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,← liftAdj,Matrix.conjTranspose_conjTranspose,← adj,
    Matrix.conjTranspose_conjTranspose] at h
  simpa only [Matrix.conjTranspose_conjTranspose] using h

private theorem compress_pull (r : R → ℝ) (β : ℝ) (U : Mat (S × B)) (Z : Mat ((S × B) × R)) :
    thermalCompress r β (pull (chipLift U) Z)=pull U (thermalCompress r β Z) := by
  simp only [pull,chipLift_apply,CarrierSwap.adj_tensor,Matrix.conjTranspose_one]
  change thermalCompress r β (chipLift Uᴴ*Z*chipLift U)=Uᴴ*thermalCompress r β Z*U
  rw [compress_right,compress_left]

private theorem later_block (r : R → ℝ) (β : ℝ) (P : Mat (S × R)) :
    thermalCompress r β
      (((chipLift (B := B) P).submatrix laterChart laterChart).submatrix firstChart.symm firstChart.symm) =
      chipLift (B := B) (thermalCompress r β P) := by
  ext ⟨x,b⟩ ⟨y,c⟩
  by_cases h : b=c <;> simp [thermalCompress,chipLift_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Matrix.submatrix_apply,firstChart,laterChart,h]

/-- Thermal compression of the exact chronological joint unitary agrees
with the composition of the reduced Heisenberg steps. -/
theorem two_packet_step (U : Mat (S × B)) (V : Mat (S × R))
    (b : B → ℝ) (r : R → ℝ) (β : ℝ) (O : Mat S) :
    packetStep (compose U V) (pairEnergy b r) β O =
      packetStep U b β (packetStep V r β O) := by
  let U₁ := (chipLift (B := R) U).submatrix firstChart firstChart
  let V₁ := (chipLift (B := B) V).submatrix laterChart laterChart
  let F := chipLift (B := B × R) O
  have nested : pull (V₁*U₁) F=pull U₁ (pull V₁ F) := by
    simp only [pull,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have second : pull V₁ F=
      (chipLift (B := B) (pull V (chipLift O))).submatrix laterChart laterChart := by
    change pull ((chipLift (B := B) V).submatrix laterChart laterChart) (chipLift O)=_
    rw [lift_later,pull_reindex,lift_pull]
  have first (Z : Mat (S × (B × R))) :
      (pull U₁ Z).submatrix firstChart.symm firstChart.symm =
        pull (chipLift U) (Z.submatrix firstChart.symm firstChart.symm) := by
    rw [← pull_reindex]
    congr 1
  change thermalCompress (pairEnergy b r) β (pull (V₁*U₁) F) = _
  rw [nested,compress_pair,first,compress_pull,second,later_block]
  rfl

private theorem lift_reindex_unitary {A C J : Type*}
    [Fintype A] [Fintype C] [Fintype J] [DecidableEq A] [DecidableEq C] [DecidableEq J]
    (U : Mat A) (h : Uᴴ*U=1) (f : J ≃ A × C) :
    let W := (chipLift (B := C) U).submatrix f f
    Wᴴ*W=1 := by
  have hLift : (chipLift (B := C) U)ᴴ*chipLift U=1 := by
    simp only [chipLift_apply,CarrierSwap.adj_tensor,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,h,Matrix.one_kronecker_one]
  dsimp only
  rw [Matrix.conjTranspose_submatrix]
  calc
    _ = (((chipLift (B := C) U)ᴴ)*chipLift U).submatrix f f :=
      Matrix.submatrix_mul_equiv _ _ f f f
    _ = (1 : Mat J) := by rw [hLift,Matrix.submatrix_one_equiv]

/-- The chronological composition on the shared chip and disjoint packets
is unitary whenever the two collision matrices are unitary. -/
theorem compose_unitary (U : Mat (S × B)) (V : Mat (S × R)) (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) :
    (compose U V)ᴴ*compose U V=1 := by
  let A := (chipLift (B := B) V).submatrix laterChart laterChart
  let D := (chipLift (B := R) U).submatrix firstChart firstChart
  have ha : Aᴴ*A=1 := lift_reindex_unitary V hv laterChart
  have hd : Dᴴ*D=1 := lift_reindex_unitary U hu firstChart
  change (A*D)ᴴ*(A*D)=1
  calc
    _ = Dᴴ*(Aᴴ*A)*D := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha,Matrix.mul_one,hd]

end Composition

section Stream
variable {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

universe u

/-- Fresh packet registers in chronological order. The empty register has one state. -/

def Registers (B : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => B × Registers B n

instance registerFintype (n : ℕ) : Fintype (Registers B n) :=
  match n with
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => by
    letI := registerFintype n
    exact inferInstanceAs (Fintype (B × Registers B n))

instance registerDecidableEq (n : ℕ) : DecidableEq (Registers B n) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n+1 => @instDecidableEqProd B (Registers B n) _ (registerDecidableEq n)

instance registerNonempty [Nonempty B] (n : ℕ) : Nonempty (Registers B n) :=
  match n with
  | 0 => ⟨PUnit.unit⟩
  | n+1 => by
    letI := registerNonempty n
    exact inferInstanceAs (Nonempty (B × Registers B n))

/-- Sum of the bare energies of the independent, initially fresh packets. -/
def streamEnergy (b : B → ℝ) : (n : ℕ) → Registers B n → ℝ
  | 0 => fun _ => 0
  | n+1 => pairEnergy b (streamEnergy b n)

/-- Chronological product of the collisions on a joint space retaining every packet. -/
def stream (U : Mat (S × B)) : (n : ℕ) → Mat (S × Registers B n)
  | 0 => 1
  | n+1 => compose U (stream U n)

/-- Loading every packet into the thermal state of the sum of their bare
energies gives exactly the iterated reduced collision on chip observables. -/
theorem stream_step (U : Mat (S × B)) (b : B → ℝ) (β : ℝ) (O : Mat S) (n : ℕ) :
    packetStep (stream U n) (streamEnergy b n) β O = (packetStep U b β)^[n] O := by
  induction n with
  | zero =>
    change packetStep (1 : Mat (S × Registers B 0)) (fun _ => 0) β O = O
    have h : Fintype.card (Registers B 0) = 1 := by
      change Fintype.card PUnit = 1
      exact Fintype.card_punit
    ext x y
    simp [h, packetStep_apply, pull, thermalCompress, chipLift_apply, probability,
      Matrix.kronecker_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact two_packet_step U (stream U n) b (streamEnergy b n) β O

/-- The full stream is unitary on the chip and all initially loaded packets. -/
theorem stream_unitary (U : Mat (S × B)) (h : Uᴴ*U=1) (n : ℕ) :
    (stream U n)ᴴ*stream U n=1 := by
  induction n with
  | zero =>
    change (1 : Mat (S × Registers B 0))ᴴ*1=1
    simp
  | succ n ih => exact compose_unitary U (stream U n) h ih

/-- The mean measured on the chip after the full joint collision circuit
is exactly the expectation of the iterated reduced collision observable. -/
theorem stream_expect (U : Mat (S × B)) (b : B → ℝ) (β : ℝ) (ρ O : Mat S) (n : ℕ) :
    expect (push (stream U n) (withPacket ρ (streamEnergy b n) β)) (chipLift O) =
      expect ρ ((packetStep U b β)^[n] O) := by
  rw [← stream_step, Thermal.transport, thermal_trace, packetStep_apply]

end Stream
end
end MemoryProofs.FreshPacketStream

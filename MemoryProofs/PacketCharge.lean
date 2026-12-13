import MemoryProofs.PacketThermalReturn
import MemoryProofs.PacketExchangeSupport

namespace MemoryProofs.PacketCharge
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketExchangeSupport
open MemoryProofs.PacketThermalReturn MemoryProofs.PacketMeshClosure
open MemoryProofs.PacketProtocolPath MemoryProofs.PacketProtocolSubdivision
open scoped Kronecker BigOperators Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 3000000

variable {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

private theorem energy_projection_comm (e : S → ℝ) (C : Mat S)
    (co : Commute C (Diagonal.realDiag e)) (a : ℝ) :
    Commute C (energyProjection e a) := by
  show C*energyProjection e a=energyProjection e a*C
  ext i j
  simp only [energyProjection,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : C i j=0
  · simp [h]
  · have v := congrFun (congrFun co.eq i) j
    simp only [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal] at v
    have eq : (e j:ℂ)=(e i:ℂ) := mul_left_cancel₀ h (v.trans (mul_comm _ _))
    rw [show e j=e i by exact_mod_cast eq, mul_comm]

/-- A CSS sign of a Pauli is retained by the actual frequency slice,
including on energy eigenspaces of dimension greater than one. -/
theorem lowering_sign (e : S → ℝ) (ω : ℝ) (C A : Mat S) (s : ℂ)
    (co : Commute C (Diagonal.realDiag e)) (parity : C*A=s • (A*C)) :
    C*lowering e ω A=s • (lowering e ω A*C) := by
  rw [spectral_slice,Matrix.mul_sum,Matrix.sum_mul,smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let Q := energyProjection e (a-ω)
  let P := energyProjection e a
  change C*(Q*A*P)=s • ((Q*A*P)*C)
  calc
    _ = Q*(C*A)*P := by
      rw [← Matrix.mul_assoc C,← Matrix.mul_assoc C Q,
        show C*Q=Q*C from (energy_projection_comm e C co (a-ω)).eq]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [parity, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [Matrix.mul_assoc,show C*P=P*C from (energy_projection_comm e C co a).eq]

omit [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] in
/-- The packet gains exactly the energy lost by the chip. Setting the
packet argument to minus its energy makes both factors lowering slices. -/
theorem transfer_slices (e : S → ℝ) (b : B → ℝ) (ω : ℝ) (A : Mat S) (R : Mat B) :
    ResonantPackets.transfer e b ω A R = lowering e ω A ⊗ₖ lowering (fun k => -b k) ω R := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [ResonantPackets.transfer,lowering,Matrix.kronecker_apply,neg_sub_neg]
  split_ifs <;> simp_all

omit [DecidableEq S] [DecidableEq B] in
private theorem charge_adjoint {D M : Mat (S × B)} (herm : Dᴴ=D) (co : Commute D M) :
    Commute D Mᴴ := by
  show D*Mᴴ=Mᴴ*D
  simpa only [Matrix.conjTranspose_mul,herm] using (congrArg Matrix.conjTranspose co.eq).symm

/-- The matched spin and packet signs cancel on a resonant exchange and
on its adjoint. The two charge matrices can act nontrivially within a
degenerate energy eigenspace. -/
theorem exchange_charge (e : S → ℝ) (b : B → ℝ) (ω : ℝ)
    (C A : Mat S) (P R : Mat B) (s : ℂ) (sq : s*s=1) (hc : Cᴴ=C) (hp : Pᴴ=P)
    (ec : Commute C (Diagonal.realDiag e)) (ep : Commute P (Diagonal.realDiag b))
    (sc : C*A=s • (A*C)) (sp : P*R=s • (R*P)) :
    Commute (C ⊗ₖ P) (ResonantPackets.exchange e b ω A R) := by
  let Z := ResonantPackets.transfer e b ω A R
  have tensor : Z=lowering e ω A ⊗ₖ lowering (fun k => -b k) ω R := transfer_slices e b ω A R
  have pm : Commute P (Diagonal.realDiag (fun k => -b k)) := by
    have eq : Diagonal.realDiag (fun k => -b k) = -Diagonal.realDiag b := by
      ext i j
      by_cases h : i=j <;> simp [Diagonal.realDiag,Matrix.diagonal_apply,h]
    rw [eq]
    exact ep.neg_right
  have co : Commute (C ⊗ₖ P) Z := by
    show (C ⊗ₖ P)*Z=Z*(C ⊗ₖ P)
    rw [tensor,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      lowering_sign e ω C A s ec sc,lowering_sign _ ω P R s pm sp,
      Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,sq,one_smul]
  have herm : (C ⊗ₖ P)ᴴ=C ⊗ₖ P := by rw [CarrierSwap.adj_tensor,hc,hp]
  exact co.add_right (charge_adjoint herm co)

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A private packet spin receives Z precisely for the labels with the
negative spin sign. -/
def packetSign (odd : J → Bool) (x : J → Bool) : ℝ :=
  ∏ j, if odd j && x j then -1 else 1

def contactSign (odd : J → Bool) (j : J) : ℝ := if odd j then -1 else 1

omit [DecidableEq J] in
theorem packet_sign_ne_zero (odd : J → Bool) (x : J → Bool) : packetSign odd x ≠ 0 := by
  unfold packetSign
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => by split <;> norm_num)

omit [Fintype J] [DecidableEq J] in
theorem contact_sign_sq (odd : J → Bool) (j : J) :
    (contactSign odd j:ℂ)*(contactSign odd j:ℂ)=1 := by
  cases h : odd j <;> simp [contactSign,h]

private theorem packet_sign_change (odd : J → Bool) (j : J) (x y : J → Bool)
    (off : ∀ k, k≠j → x k=y k) (flip : x j≠y j) :
    packetSign odd x=contactSign odd j*packetSign odd y := by
  unfold packetSign
  rw [← Finset.mul_prod_erase _ _ (mem_univ j),← Finset.mul_prod_erase _ _ (mem_univ j)]
  have eq : (∏ k ∈ (univ : Finset J).erase j, (if odd k && x k then (-1:ℝ) else 1)) =
      ∏ k ∈ (univ : Finset J).erase j, (if odd k && y k then (-1:ℝ) else 1) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [off k (Finset.mem_erase.mp hk).1]
  rw [eq,← mul_assoc]
  congr 1
  cases ho : odd j <;> cases hx : x j <;> cases hy : y j <;>
    simp_all [contactSign]

/-- Any off-diagonal matrix on the private spin has exactly its assigned
sign under the full packet charge. This includes both ladder directions
and the zero-gap X coupling. -/
theorem private_spin_sign (odd : J → Bool) (j : J) (R : Mat Bool)
    (offdiag : ∀ i, R i i=0) :
    Diagonal.realDiag (packetSign odd)*ModeTensor.localOp j R =
      (contactSign odd j:ℂ) • (ModeTensor.localOp j R*Diagonal.realDiag (packetSign odd)) := by
  ext x y
  simp only [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases h : ModeTensor.localOp j R x y=0
  · simp [h]
  · have nz (k : J) :
        (if j=k then R else (1:Mat Bool)) (x k) (y k) ≠ 0 := by
      exact fun zero => h (Finset.prod_eq_zero (Finset.mem_univ k) zero)
    have off (k : J) (ne : k≠j) : x k=y k := by
      by_contra bad
      exact nz k (by simp [Ne.symm ne,Matrix.one_apply,bad])
    have flip : x j≠y j := fun eq => nz j (by simp [eq,offdiag])
    rw [packet_sign_change odd j x y off flip, Complex.ofReal_mul]
    ring

/-- Instantiate joint charge conservation with the private spin of this
physical contact. The chip sign can be a Pauli centralizer element. -/
theorem private_exchange_charge (e : S → ℝ) (b : (J → Bool) → ℝ) (ω : ℝ)
    (C A : Mat S) (odd : J → Bool) (j : J) (R : Mat Bool)
    (hc : Cᴴ=C) (ec : Commute C (Diagonal.realDiag e))
    (spin : C*A=(contactSign odd j:ℂ) • (A*C)) (offdiag : ∀ k, R k k=0) :
    Commute (C ⊗ₖ Diagonal.realDiag (packetSign odd))
      (ResonantPackets.exchange e b ω A (ModeTensor.localOp j R)) := by
  let P := Diagonal.realDiag (packetSign odd)
  have ph : Pᴴ=P := by simp [P,Diagonal.realDiag,Matrix.diagonal_conjTranspose]
  have pc : Commute P (Diagonal.realDiag b) := by
    show P*Diagonal.realDiag b=Diagonal.realDiag b*P
    simp only [P,Diagonal.realDiag,Matrix.diagonal_mul_diagonal,mul_comm]
  exact exchange_charge e b ω C A P _ _ (contact_sign_sq odd j) hc ph ec pc spin
    (private_spin_sign odd j R offdiag)

omit [DecidableEq S] in
/-- Compression preserves a conserved joint charge even when its chip
factor is not diagonal in the chosen check basis. -/
theorem compress_centralizer (b : B → ℝ) (β : ℝ) (C : Mat S) (Z : Mat (S × B))
    (spin : B → ℝ) (nonzero : ∀ k, spin k ≠ 0)
    (comm : Commute (C ⊗ₖ Diagonal.realDiag spin) Z) :
    Commute C (thermalCompress b β Z) := by
  show C*thermalCompress b β Z=thermalCompress b β Z*C
  ext i j
  let p (k : B) := (ResonantPackets.probability b β k : ℂ)
  have block (k : B) :
      (∑ l, C i l*Z (l,k) (j,k)) = ∑ l, Z (i,k) (l,k)*C l j := by
    have h := congrFun (congrFun comm.eq (i,k)) (j,k)
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Diagonal.realDiag,
      Matrix.diagonal_apply,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] at h
    apply mul_right_cancel₀ (show (spin k:ℂ) ≠ 0 by exact_mod_cast nonzero k)
    rw [Finset.sum_mul,Finset.sum_mul]
    calc
      _ = ∑ l, (C i l*(spin k:ℂ))*Z (l,k) (j,k) := by
        apply sum_congr rfl
        intro l _
        ring
      _ = _ := by simpa only [mul_assoc] using h
  calc
    _ = ∑ k, p k*(∑ l, C i l*Z (l,k) (j,k)) := by
      simp only [Matrix.mul_apply,thermalCompress,Finset.mul_sum,p]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro l _
      ring
    _ = ∑ k, p k*(∑ l, Z (i,k) (l,k)*C l j) := by simp only [block]
    _ = _ := by
      simp only [Matrix.mul_apply,thermalCompress,Finset.mul_sum,Finset.sum_mul,p]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro k _
      ring

/-- The exact mesh comparison preserves the compressed chip charge.
The charge can be a Hermitian logical Pauli within each syndrome. -/
theorem mesh_compress_centralizer {K : Type*}
    (H : K → Mat (S × B)) (mesh : Mesh K) (b : B → ℝ) (β : ℝ) (Z : Mat (S × B))
    (C : Mat S) (hc : Cᴴ=C) (spin : B → ℝ) (nonzero : ∀ k, spin k ≠ 0)
    (contact : ∀ k, Commute (C ⊗ₖ Diagonal.realDiag spin) (H k))
    (readout : Commute (C ⊗ₖ Diagonal.realDiag spin) Z) :
    Commute C (thermalCompress b β (pull (meshProduct H mesh) Z)) := by
  let D := C ⊗ₖ Diagonal.realDiag spin
  have herm : Dᴴ=D := by
    change (C ⊗ₖ Diagonal.realDiag spin)ᴴ = C ⊗ₖ Diagonal.realDiag spin
    have h : (Diagonal.realDiag spin)ᴴ = Diagonal.realDiag spin := by
      rw [Diagonal.realDiag,Matrix.diagonal_conjTranspose]
      apply congrArg Matrix.diagonal
      funext k
      exact Complex.conj_ofReal (spin k)
    rw [CarrierSwap.adj_tensor,hc,h]
  have co := mesh_charge H mesh D contact
  exact compress_centralizer b β C _ spin nonzero
    (((charge_adjoint herm co).mul_right readout).mul_right co)

private theorem joint_diagonal_comm (C : Mat S) (p : B → ℝ) (f : S × B → ℝ)
    (blocks : ∀ k, Commute C (Diagonal.realDiag fun i => f (i,k))) :
    Commute (C ⊗ₖ Diagonal.realDiag p) (Diagonal.realDiag f) := by
  show _*_=_*_
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.kronecker_apply,
    Matrix.diagonal_apply]
  by_cases h : k=l
  · subst l
    rw [if_pos rfl]
    have eq := congrFun (congrFun (blocks k).eq i) j
    simp only [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal] at eq
    calc
      _ = (C i j*(f (j,k):ℂ))*(p k:ℂ) := by ring
      _ = _ := by rw [eq]; ring
  · simp [h]

/-- Charge preservation for the clean mesh with actual private resonant
exchanges. The free diagonals and readout may be sector dependent. -/
theorem private_mesh_loaded_centralizer {K : Type*}
    (e : S → ℝ) (b : (J → Bool) → ℝ) (ω : J → ℝ) (g : J → ℝ)
    (A : J → Mat S) (R : J → Mat Bool) (free : K → S × (J → Bool) → ℝ)
    (odd : J → Bool) (C : Mat S) (herm : Cᴴ=C) (energy : Commute C (Diagonal.realDiag e))
    (seed : ∀ j, C*A j=(contactSign odd j:ℂ) • (A j*C))
    (offdiag : ∀ j k, R j k k=0)
    (freeComm : ∀ l k, Commute C (Diagonal.realDiag fun i => free l (i,k)))
    (mesh : Mesh (J ⊕ K)) (β : ℝ) (f : S × (J → Bool) → ℝ)
    (readout : ∀ k, Commute C (Diagonal.realDiag fun i => f (i,k))) :
    let H : J ⊕ K → Mat (S × (J → Bool)) := Sum.elim
      (fun j => (g j:ℂ) • ResonantPackets.exchange e b (ω j) (A j) (ModeTensor.localOp j (R j)))
      (fun k => Diagonal.realDiag (free k))
    Commute C (thermalCompress b β (pull (meshProduct H mesh) (Diagonal.realDiag f))) := by
  dsimp only
  apply mesh_compress_centralizer _ _ _ _ _ C herm (packetSign odd) (packet_sign_ne_zero odd)
    _ (joint_diagonal_comm C _ _ readout)
  intro l
  cases l with
  | inl j =>
    exact (private_exchange_charge e b (ω j) C (A j) odd j (R j) herm energy (seed j)
      (offdiag j)).smul_right _
  | inr k =>
    exact joint_diagonal_comm C _ _ (freeComm k)

/-- Products of the sign projections give exactly the syndrome mask used
on the entrance band. The list may include redundant checks. -/
theorem syndrome_mask_factors {G : Type*} (checks : List G) (observed : S → G → Bool)
    (target : G → Bool) :
    let sign (x : Bool) : ℝ := if x then -1 else 1
    Diagonal.realDiag (fun i => if ∀ q ∈ checks, observed i q=target q then 1 else 0) =
      (checks.map fun q => (1/2:ℂ) • (1+(sign (target q):ℂ) •
        Diagonal.realDiag (fun i => sign (observed i q)))).prod := by
  classical
  let sign (x : Bool) : ℝ := if x then -1 else 1
  dsimp only
  induction checks with
  | nil =>
    ext i j
    by_cases h : i=j <;> simp [Diagonal.realDiag,Matrix.diagonal_apply,Matrix.one_apply,h]
  | cons q qs ih =>
    have oneCheck :
        (1/2:ℂ) • (1+(sign (target q):ℂ) • Diagonal.realDiag (fun i => sign (observed i q))) =
          Diagonal.realDiag (fun i => if observed i q=target q then 1 else 0) := by
      ext i j
      by_cases h : i=j
      · subst j
        cases x : observed i q <;> cases y : target q <;>
          norm_num [sign,x,y,Diagonal.realDiag,Matrix.one_apply]
      · cases y : target q <;>
          simp [sign,y,Diagonal.realDiag,Matrix.diagonal_apply,Matrix.one_apply,h]
    change _ = (1/2:ℂ) • (1+(sign (target q):ℂ) •
      Diagonal.realDiag (fun i => sign (observed i q))) *
        (qs.map fun q => (1/2:ℂ) • (1+(sign (target q):ℂ) •
          Diagonal.realDiag (fun i => sign (observed i q)))).prod
    rw [oneCheck,← ih]
    simp only [Diagonal.realDiag,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    simp only [List.forall_mem_cons]
    by_cases h : observed i q=target q <;> by_cases t : ∀ a ∈ qs, observed i a=target a <;>
      simp [h,t]

end
end MemoryProofs.PacketCharge

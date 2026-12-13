import MemoryProofs.PacketStreamSchedule
import MemoryProofs.CSSJointBasis

namespace MemoryProofs.PacketQubitStream
open Matrix Finset MemoryProofs.Thermal
open MemoryProofs.PacketSupport MemoryProofs.FreshPacketStream MemoryProofs.PacketStreamSchedule
open MemoryProofs.PacketContactConstruction (chipLift chipLift_apply)
open MemoryProofs.Gibbs MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolPath
open MemoryProofs.PacketProtocolSubdivision MemoryProofs.PacketHamiltonianVolterra
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Flatten the recursively grouped packet registers into their
chronological array. -/
def registerChart (B : Type*) : (n : ℕ) → Registers B n ≃ (Fin n → B)
  | 0 =>
    { toFun := fun _ k => Fin.elim0 k
      invFun := fun _ => PUnit.unit
      left_inv := by
        intro x
        change PUnit at x
        cases x
        rfl
      right_inv := by
        intro f
        funext k
        exact Fin.elim0 k }
  | n+1 =>
    { toFun := fun x => Fin.cons x.1 (registerChart B n x.2)
      invFun := fun f => (f 0,(registerChart B n).symm (Fin.tail f))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }

private theorem register_head {B : Type*} {n : ℕ} (x : Registers B (n+1)) :
    registerChart B (n+1) x 0=x.1 := by
  simp only [registerChart,Equiv.coe_fn_mk,Fin.cons_zero]

private theorem register_tail {B : Type*} {n : ℕ} (x : Registers B (n+1)) (i : Fin n) :
    registerChart B (n+1) x i.succ=registerChart B n x.2 i := by
  simp only [registerChart,Equiv.coe_fn_mk,Fin.cons_succ]

private theorem spectators_zero {B : Type*} {n : ℕ} (x y : Registers B (n+1)) :
    (∀ l : Fin (n+1), l ≠ 0 → registerChart B (n+1) x l = registerChart B (n+1) y l)
      ↔ x.2=y.2 := by
  constructor
  · intro h
    apply (registerChart B n).injective
    funext i
    simpa only [registerChart,Equiv.coe_fn_mk,Fin.cons_succ] using h i.succ (Fin.succ_ne_zero i)
  · intro h l
    refine Fin.cases (fun hn => (hn rfl).elim) (fun i _ => ?_) l
    simp only [registerChart,Equiv.coe_fn_mk,Fin.cons_succ,h]

private theorem spectators_succ {B : Type*} {n : ℕ} (x y : Registers B (n+1)) (k : Fin n) :
    (∀ l : Fin (n+1), l ≠ k.succ → registerChart B (n+1) x l = registerChart B (n+1) y l) ↔
      x.1=y.1 ∧ (∀ l : Fin n, l ≠ k → registerChart B n x.2 l = registerChart B n y.2 l) := by
  constructor
  · intro h
    constructor
    · exact h 0 (Fin.succ_ne_zero k).symm
    · intro i hi
      exact h i.succ (fun eq => hi (Fin.succ_injective _ eq))
  · rintro ⟨head,tail⟩ l
    refine Fin.cases (fun _ => head) (fun i hi => ?_) l
    exact tail i (fun eq => hi (congrArg Fin.succ eq))

section Entries
variable {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

/-- The lifted operator is supported on its selected packet and shared
chip. Its matrix entries contain one identity on the untouched registers. -/
theorem liftPhase_entry (A : Mat (S × B)) (n : ℕ) (k : Fin n)
    (x y : S × Registers B n) :
    liftPhase n k A x y =
      A (x.1,registerChart B n x.2 k) (y.1,registerChart B n y.2 k) *
        if ∀ j : Fin n, j ≠ k → registerChart B n x.2 j=registerChart B n y.2 j then 1 else 0 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [liftPhase_zero,liftFirst_apply,chipLift_apply]
      simp [Matrix.submatrix_apply,Matrix.kronecker_apply,firstChart,register_head,
        spectators_zero,Matrix.one_apply]
    · rw [liftPhase_succ,liftTail_apply,chipLift_apply]
      simp only [Matrix.submatrix_apply,Matrix.kronecker_apply,laterChart,Equiv.coe_fn_mk]
      rw [ih k (x.1,x.2.2) (y.1,y.2.2)]
      simp only [spectators_succ,register_tail,Matrix.one_apply]
      split_ifs <;> simp_all

/-- Lifting a chip-only matrix to the active pair and then the stream
agrees with lifting it to the entire packet space at once. -/
theorem liftPhase_chip (A : Mat S) (n : ℕ) (k : Fin n) :
    liftPhase n k (chipLift (B := B) A)=chipLift (B := Registers B n) A := by
  ext x y
  rw [liftPhase_entry]
  simp only [chipLift_apply,Matrix.kronecker_apply,Matrix.one_apply]
  have eq : (registerChart B n x.2 k=registerChart B n y.2 k ∧
      (∀ j : Fin n, j ≠ k → registerChart B n x.2 j=registerChart B n y.2 j)) ↔ x.2=y.2 := by
    constructor
    · rintro ⟨atK,away⟩
      apply (registerChart B n).injective
      funext j
      by_cases h : j=k
      · simpa only [h] using atK
      · exact away j h
    · intro h
      exact ⟨by rw [h],fun _ _ => by rw [h]⟩
  by_cases h : x.2=y.2
  · simp [h,Matrix.one_apply]
  · have away : ¬(registerChart B n x.2 k=registerChart B n y.2 k ∧
        (∀ j : Fin n, j ≠ k → registerChart B n x.2 j=registerChart B n y.2 j)) :=
      fun both => h (eq.mp both)
    split_ifs <;> simp_all

/-- A fixed chip basis change applies once to the whole stream. -/
theorem stream_chip_conj (U : Mat (S × B)) (C : Mat S) (iso : Cᴴ*C=1) (n : ℕ) :
    stream (chipLift C*U*chipLift Cᴴ) n=chipLift C*stream U n*chipLift Cᴴ := by
  let F : Mat S →ₐ[ℂ] Mat (S × Registers B n) := chipLift
  have cancel : F Cᴴ*F C=1 := by rw [← map_mul,iso,map_one]
  have prod (xs : List (Mat (S × Registers B n))) :
      (xs.map fun x => F C*x*F Cᴴ).prod = F C*xs.prod*F Cᴴ := by
    induction xs with
    | nil => simp [mul_eq_one_comm.mp cancel]
    | cons x xs ih =>
      simp only [List.map_cons,List.prod_cons,ih]
      calc
        _ = F C*x*(F Cᴴ*F C)*xs.prod*F Cᴴ := by noncomm_ring
        _ = _ := by simp only [cancel,Matrix.mul_one,Matrix.mul_assoc]
  rw [stream_eq_product,stream_eq_product]
  have ident (k : Fin n) :
      liftPhase n k (chipLift C*U*chipLift Cᴴ)=F C*liftPhase n k U*F Cᴴ := by
    simp only [map_mul,liftPhase_chip,F]
  simp_rw [ident]
  let f (k : Fin n) := liftPhase n k U
  change (List.ofFn ((fun x => F C*x*F Cᴴ) ∘ f)).reverse.prod = _
  rw [← List.map_ofFn,← List.map_reverse,prod]

end Entries

section Qubits
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Sites (I J : Type*) (n : ℕ) := I ⊕ (Fin n × J)

/-- The chip sites are shared and each packet site is tagged by its phase. -/
def phaseSite {n : ℕ} (k : Fin n) : (I ⊕ J) ↪ Sites I J n :=
  ⟨Sum.map id (fun j => (k,j)),by
    intro x y h
    cases x <;> cases y <;> simp_all⟩

def qubitChart (I J : Type*) (n : ℕ) :
    (Sites I J n → Bool) ≃ ((I → Bool) × Registers (J → Bool) n) :=
  (Equiv.sumArrowEquivProdArrow I (Fin n × J) Bool).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.curry (Fin n) J Bool).trans (registerChart (J → Bool) n).symm))

def qubitReindex (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (n : ℕ) :
    Mat ((I → Bool) × Registers (J → Bool) n) ≃ₐ[ℂ] Op (Sites I J n) Bool :=
  Matrix.reindexAlgEquiv ℂ ℂ (qubitChart I J n).symm

def splitOperator : Op (I ⊕ J) Bool ≃ₐ[ℂ] Mat ((I → Bool) × (J → Bool)) :=
  Matrix.reindexAlgEquiv ℂ ℂ (CSSJointBasis.split I J)

def nativeLift {n : ℕ} (k : Fin n) : Op (I ⊕ J) Bool →ₐ[ℂ] Op (Sites I J n) Bool :=
  (qubitReindex I J n).toAlgHom.comp ((liftPhase n k).comp splitOperator.toAlgHom)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem qubit_get {n : ℕ} (x : Sites I J n → Bool) (k : Fin n) :
    registerChart (J → Bool) n (qubitChart I J n x).2 k = fun j => x (.inr (k,j)) := by
  change registerChart (J → Bool) n ((registerChart (J → Bool) n).symm
      (fun k j => x (.inr (k,j)))) k=_
  rw [Equiv.apply_symm_apply]

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- A local matrix entry consists of its active entry times the identity
constraints at all other sites. -/
private theorem local_entry {X : Type*} [Fintype X] [DecidableEq X]
    (i : X) (A : Mat Bool) (x y : X → Bool) :
    ModeTensor.localOp i A x y =
      A (x i) (y i) * if ∀ j, j ≠ i → x j=y j then 1 else 0 := by
  classical
  by_cases same : ∀ j, j ≠ i → x j=y j
  · simp only [if_pos same,mul_one,ModeTensor.localOp,ModeTensor.tensor]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj,Matrix.one_apply,same j hj]
    · simp
  · push_neg at same
    obtain ⟨j,hji,hxy⟩ := same
    have hz : ¬∀ k, k ≠ i → x k=y k := fun h => hxy (h j hji)
    simp only [if_neg hz,mul_zero,ModeTensor.localOp,ModeTensor.tensor]
    apply Finset.prod_eq_zero (mem_univ j)
    simp [Ne.symm hji,Matrix.one_apply,hxy]

/-- Extending a one-site term to all packets changes only its site label
and leaves the same one-qubit matrix on that site. -/
theorem nativeLift_site {n : ℕ} (k : Fin n) (i : I ⊕ J) (A : Mat Bool) :
    nativeLift k (ModeTensor.localOp i A)=ModeTensor.localOp (phaseSite k i) A := by
  ext x y
  change liftPhase n k (splitOperator (ModeTensor.localOp i A))
      (qubitChart I J n x) (qubitChart I J n y)=_
  rw [liftPhase_entry,qubit_get,qubit_get]
  have active (v : Sites I J n → Bool) :
      (CSSJointBasis.split I J).symm ((qubitChart I J n v).1,fun j => v (.inr (k,j))) =
        fun a => v (phaseSite k a) := by
    funext a
    cases a <;> rfl
  change ModeTensor.localOp i A
        ((CSSJointBasis.split I J).symm ((qubitChart I J n x).1,fun j => x (.inr (k,j))))
        ((CSSJointBasis.split I J).symm ((qubitChart I J n y).1,fun j => y (.inr (k,j)))) *
      (if ∀ j : Fin n, j ≠ k → registerChart (J → Bool) n (qubitChart I J n x).2 j =
        registerChart (J → Bool) n (qubitChart I J n y).2 j then 1 else 0) = _
  simp only [active,local_entry,qubit_get]
  have combined :
      (∀ a, a ≠ i → x (phaseSite k a)=y (phaseSite k a)) ∧
        (∀ l : Fin n, l ≠ k → (fun j : J => x (.inr (l,j)))=(fun j => y (.inr (l,j)))) ↔
        ∀ a, a ≠ phaseSite k i → x a=y a := by
    constructor
    · rintro ⟨active,others⟩ (a | ⟨l,j⟩) h
      · exact active (.inl a) (fun e => h (congrArg (phaseSite k) e))
      · by_cases eq : l=k
        · subst l
          exact active (.inr j) (fun e => h (congrArg (phaseSite k) e))
        · exact congrFun (others l eq) j
    · intro h
      refine ⟨fun a ha => h _ (fun eq => ha ((phaseSite k).injective eq)),fun l hl => ?_⟩
      funext j
      apply h
      cases i with
      | inl i => simp [phaseSite]
      | inr i => exact fun eq => hl (congrArg Prod.fst (Sum.inr.inj eq))
  simp only [← combined]
  split_ifs <;> simp_all

/-- The physical support of a term embeds into the full native qubit
tensor with the packet index attached to every bath site. -/
theorem nativeLift_local {n : ℕ} (k : Fin n) (p : Finset (I ⊕ J))
    {A : Op (I ⊕ J) Bool} (hA : A ∈ algebra Bool p) :
    nativeLift k A ∈ algebra Bool (p.map (phaseSite k)) := by
  let L := nativeLift (I := I) (J := J) k
  have h : algebra Bool p ≤ (algebra Bool (p.map (phaseSite k))).comap L := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,hi,M,rfl⟩
    change nativeLift k (ModeTensor.localOp i M) ∈ algebra Bool (p.map (phaseSite k))
    rw [nativeLift_site]
    exact site _ (mem_map.mpr ⟨i,hi,rfl⟩) _
  exact h hA

/-- The full native generators retain the physical qubit labels of the
chip and attach the phase number to every packet label. -/
def nativeTerms {L : Type*} (H : L → Op (I ⊕ J) Bool) (n : ℕ) (j : Fin n × L) :
    Op (Sites I J n) Bool := nativeLift j.1 (H j.2)

/-- The localized, site-indexed physical schedule is the reindexed
exact stream on the chip and fresh register. -/
theorem native_physical_endpoint {L : Type*} [Fintype L] [DecidableEq L]
    (H : L → Op (I ⊕ J) Bool) (blocks : List (Finset L)) (cover : usedContacts blocks=univ)
    (dt : ℝ) (hdt : 0 ≤ dt) (n : ℕ) :
    let P := packets blocks dt n
    propagate (physicalSchedule (physicalPhase (nativeTerms H n) 0) P) (duration P) =
      qubitReindex I J n (stream (splitOperator (evolution (∑ j, H j) dt)) n) := by
  dsimp only
  let F := (qubitReindex I J n).toAlgHom
  let D := splitOperator (I := I) (J := J)
  let G := fun j => D (H j)
  have align : nativeTerms H n=F ∘ terms G n := rfl
  rw [align,← map_zero F,← map_physicalEndpoint F]
  change F _ = F _
  rw [physical_endpoint G blocks cover dt hdt n]
  change F (stream (evolution (∑ j, D (H j)) dt) n)=
    F (stream (D.toAlgHom (evolution (∑ j,H j) dt)) n)
  rw [map_evolution, map_sum]
  rfl

/-- The native comparison circuit has the same register ordering as the
exact endpoint, with the synchronized block product in each phase. -/
theorem native_mesh_endpoint {L : Type*}
    (H : L → Op (I ⊕ J) Bool) (blocks : List (Finset L)) (dt : ℝ) (n r : ℕ) :
    meshProduct (nativeTerms H n) (packetMesh r (packets blocks dt n)) =
      qubitReindex I J n (stream (splitOperator (step H blocks (dt/(r+1:ℝ))^(r+1))) n) := by
  let F := (qubitReindex I J n).toAlgHom
  let D := splitOperator (I := I) (J := J)
  let G := fun j => D (H j)
  have align : nativeTerms H n=F ∘ terms G n := rfl
  rw [align,← map_meshProduct F, mesh_endpoint G, map_pow]
  change F (stream (step (D.toAlgHom ∘ H) blocks (dt/(r+1:ℝ))^(r+1)) n) =
    F (stream (D.toAlgHom (step H blocks (dt/(r+1:ℝ)))^(r+1)) n)
  rw [map_step]

/-- Relabeling the joint computational basis preserves its adjoint. -/
theorem qubitReindex_adjoint (n : ℕ) (A : Mat ((I → Bool) × Registers (J → Bool) n)) :
    (qubitReindex I J n A)ᴴ=qubitReindex I J n Aᴴ := by
  ext x y
  rfl

/-- Native reindexing preserves full joint expectation values. -/
theorem qubitReindex_expect (n : ℕ) (ρ O : Mat ((I → Bool) × Registers (J → Bool) n)) :
    Thermal.expect (qubitReindex I J n ρ) (qubitReindex I J n O)=Thermal.expect ρ O := by
  unfold Thermal.expect
  let F := (qubitReindex I J n).toAlgHom
  change (F ρ*F O).trace.re=(ρ*O).trace.re
  rw [← map_mul]
  apply congrArg Complex.re
  exact Fintype.sum_equiv (qubitChart I J n) _ _ (fun _ => rfl)

end Qubits
end
end MemoryProofs.PacketQubitStream

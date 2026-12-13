import MemoryProofs.FreshPacketStream

namespace MemoryProofs.PacketStreamSchedule
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PacketContactConstruction (chipLift chipLift_apply)
open MemoryProofs.FreshPacketStream
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolPath
open MemoryProofs.PacketProtocolSubdivision MemoryProofs.PacketHamiltonianVolterra
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

section Lift
variable {S B R : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
    [Fintype R] [DecidableEq R]

def liftFirst : Mat (S × B) →ₐ[ℂ] Mat (S × (B × R)) :=
  (Matrix.reindexAlgEquiv ℂ ℂ firstChart.symm).toAlgHom.comp chipLift

def liftTail : Mat (S × R) →ₐ[ℂ] Mat (S × (B × R)) :=
  (Matrix.reindexAlgEquiv ℂ ℂ laterChart.symm).toAlgHom.comp chipLift

theorem liftFirst_apply (A : Mat (S × B)) :
    liftFirst (R := R) A=(chipLift (B := R) A).submatrix firstChart firstChart := rfl

theorem liftTail_apply (A : Mat (S × R)) :
    liftTail (B := B) A=(chipLift (B := B) A).submatrix laterChart laterChart := rfl

theorem compose_eq (U : Mat (S × B)) (V : Mat (S × R)) :
    compose U V=liftTail V*liftFirst U := rfl

end Lift

section Transport
variable {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

theorem map_evolution (f : Mat A →ₐ[ℂ] Mat D) (H : Mat A) (t : ℝ) :
    f (evolution H t)=evolution (f H) t := by
  unfold evolution
  rw [NormedSpace.map_exp ℂ f f.toLinearMap.continuous_of_finiteDimensional,map_smul]

theorem map_propagate (f : Mat A →ₐ[ℂ] Mat D) (Q : List (ℝ × Mat A)) (t : ℝ) :
    f (propagate Q t)=propagate (Q.map fun l => (l.1,f l.2)) t := by
  induction Q generalizing t with
  | nil => simp [propagate]
  | cons l Q ih =>
    obtain ⟨u,H⟩ := l
    by_cases h : u ≤ t
    · simp only [propagate,List.map_cons,if_pos h,map_mul,map_evolution,ih]
    · simp only [propagate,List.map_cons,if_neg h,map_evolution]

theorem map_physicalEndpoint {J : Type*} [Fintype J] [DecidableEq J]
    (f : Mat A →ₐ[ℂ] Mat D) (H : J → Mat A) (V : Mat A) (Q : Mesh J) (t : ℝ) :
    f (propagate (physicalSchedule (physicalPhase H V) Q) t) =
      propagate (physicalSchedule (physicalPhase (f ∘ H) (f V)) Q) t := by
  rw [map_propagate]
  simp only [physicalSchedule,List.map_map]
  apply congrArg (fun Q => propagate Q t)
  apply List.map_congr_left
  intro l _
  apply congrArg (Prod.mk l.1)
  simp only [physicalPhase,map_add,map_sum]
  apply congrArg (fun M => M + f V)
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ usedContacts l.2 <;> simp [activeContact,hj]

theorem map_step {J : Type*} (f : Mat A →ₐ[ℂ] Mat D) (H : J → Mat A)
    (blocks : List (Finset J)) (t : ℝ) :
    f (step H blocks t)=step (f ∘ H) blocks t := by
  simp only [step,PacketDefect.layers,map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro b _
  simp [map_evolution,map_sum,Function.comp_apply]

theorem map_meshProduct {J : Type*} (f : Mat A →ₐ[ℂ] Mat D) (H : J → Mat A) (Q : Mesh J) :
    f (meshProduct H Q)=meshProduct (f ∘ H) Q := by
  simp only [meshProduct,map_list_prod,List.map_reverse,List.map_map]
  congr 2
  apply List.map_congr_left
  intro l _
  exact map_step f H l.2 l.1

end Transport

section Chronology
variable {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

/-- Insert an operator on the chip and its selected packet, with identity
on every preceding and subsequent packet. -/
def liftPhase : (n : ℕ) → Fin n → Mat (S × B) →ₐ[ℂ] Mat (S × Registers B n)
  | 0,k => Fin.elim0 k
  | n+1,k => Fin.cases liftFirst (fun i => liftTail.comp (liftPhase n i)) k

theorem liftPhase_zero (n : ℕ) (A : Mat (S × B)) :
    liftPhase (n+1) 0 A=liftFirst (R := Registers B n) A := by
  simp only [liftPhase,Fin.cases_zero]
  rfl

theorem liftPhase_succ (n : ℕ) (k : Fin n) (A : Mat (S × B)) :
    liftPhase (n+1) k.succ A=liftTail (B := B) (liftPhase n k A) := by
  simp only [liftPhase,Fin.cases_succ,AlgHom.comp_apply]
  rfl

/-- The chronological matrix product on the complete register is the
product of the independently embedded one-packet unitaries. -/
theorem stream_eq_product (U : Mat (S × B)) (n : ℕ) :
    stream U n=((List.ofFn fun k : Fin n => liftPhase n k U).reverse).prod := by
  induction n with
  | zero => simp [stream]
  | succ n ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append]
    simp only [List.prod_cons,List.prod_nil,mul_one,liftPhase_zero,liftPhase_succ]
    change compose U (stream U n)=_
    rw [compose_eq,ih]
    congr 1
    let L := liftTail (S := S) (B := B) (R := Registers B n)
    let f (k : Fin n) := liftPhase n k U
    change L (List.ofFn f).reverse.prod=(List.ofFn (L ∘ f)).reverse.prod
    rw [← List.map_ofFn,← List.map_reverse,map_list_prod]

/-- The simultaneous one-packet Hamiltonian embedded at each active
slice yields the same full unitary as the explicit fresh-packet stream. -/
theorem propagate_phases (H : Mat (S × B)) (dt : ℝ) (hdt : 0 ≤ dt) (n : ℕ) :
    let P := List.ofFn fun k : Fin n => (dt,liftPhase n k H)
    propagate P (duration P)=stream (evolution H dt) n := by
  dsimp only
  rw [propagate_complete _ (fun l hl => by
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hl
    exact hdt) le_rfl,stream_eq_product,List.map_ofFn]
  congr 2
  exact congrArg List.ofFn (funext fun k => (map_evolution (liftPhase n k) H dt).symm)

end Chronology

section Blocks
variable {S B J : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
  [Fintype J] [DecidableEq J]

/-- A contact label retains the index of its active fresh packet. -/
def phaseLabel {n : ℕ} (k : Fin n) : J ↪ Fin n × J :=
  ⟨fun j => (k,j),fun _ _ h => congrArg Prod.snd h⟩

/-- The scheduled comparison uses the same block order on every packet,
with the labels attached to the selected packet. -/
def packets (blocks : List (Finset J)) (dt : ℝ) (n : ℕ) : Mesh (Fin n × J) :=
  List.ofFn fun k => (dt,blocks.map (Finset.map (phaseLabel k)))

def terms (H : J → Mat (S × B)) (n : ℕ) (j : Fin n × J) : Mat (S × Registers B n) :=
  liftPhase n j.1 (H j.2)

omit [Fintype J] in
private theorem used_map {n : ℕ} (b : List (Finset J)) (k : Fin n) :
    usedContacts (b.map (Finset.map (phaseLabel k)))=(usedContacts b).map (phaseLabel k) := by
  induction b with
  | nil => simp [usedContacts]
  | cons l b ih => simp only [List.map_cons,usedContacts,ih,Finset.map_union]

omit [Fintype J] [DecidableEq J] in
theorem duration_packets (blocks : List (Finset J)) (dt : ℝ) (n : ℕ) :
    duration (packets blocks dt n)=(n:ℝ)*dt := by
  rw [duration,packets,List.map_ofFn]
  change (List.ofFn (fun _ : Fin n => dt)).sum = _
  simp [List.sum_replicate,nsmul_eq_mul]

omit [Fintype J] in
private theorem distinct_map (blocks : List (Finset J)) (h : distinctBlocks blocks)
    {n : ℕ} (k : Fin n) :
    distinctBlocks (blocks.map (Finset.map (phaseLabel k))) := by
  induction blocks with
  | nil => trivial
  | cons b blocks ih =>
    have h' : Disjoint b (usedContacts blocks) ∧ distinctBlocks blocks := h
    change Disjoint (b.map (phaseLabel k)) (usedContacts (blocks.map (Finset.map (phaseLabel k)))) ∧ _
    rw [used_map]
    exact ⟨(Finset.disjoint_map _).mpr h'.1, ih h'.2⟩

omit [Fintype J] in
/-- Each realized phase has the specified duration and block count, and
inherits the within-step partition property from the one-packet list. -/
theorem packets_phase (blocks : List (Finset J)) (partition : distinctBlocks blocks)
    (dt : ℝ) (n : ℕ) (l : ℝ × List (Finset (Fin n × J))) (hl : l ∈ packets blocks dt n) :
    l.1=dt ∧ l.2.length=blocks.length ∧ distinctBlocks l.2 := by
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hl
  exact ⟨rfl,List.length_map _,distinct_map blocks partition k⟩

/-- Every phase activates exactly the lifted one-packet generator when
its list covers all term labels. -/
theorem active_sum (H : J → Mat (S × B)) (blocks : List (Finset J))
    (cover : usedContacts blocks=univ) (n : ℕ) (k : Fin n) (dt : ℝ) :
    physicalPhase (terms H n) 0 (dt,blocks.map (Finset.map (phaseLabel k))) =
      liftPhase n k (∑ j, H j) := by
  simp only [physicalPhase, activeContact, used_map, cover, add_zero]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_map,terms,
    phaseLabel,Function.Embedding.coeFn_mk,map_sum]

/-- The physical schedule used by the product-formula comparison
recovers the exact stream for the clean simultaneously acting terms. -/
theorem physical_endpoint (H : J → Mat (S × B)) (blocks : List (Finset J))
    (cover : usedContacts blocks=univ) (dt : ℝ) (hdt : 0 ≤ dt) (n : ℕ) :
    let P := packets blocks dt n
    propagate (physicalSchedule (physicalPhase (terms H n) 0) P) (duration P) =
      stream (evolution (∑ j, H j) dt) n := by
  dsimp only
  have phases :
      physicalSchedule (physicalPhase (terms H n) 0) (packets blocks dt n) =
        List.ofFn fun k : Fin n => (dt,liftPhase n k (∑ j, H j)) := by
    simp only [physicalSchedule,packets,List.map_ofFn]
    apply congrArg List.ofFn
    funext k
    change (dt,physicalPhase (terms H n) 0 (dt,blocks.map (Finset.map (phaseLabel k))))=_
    rw [active_sum H blocks cover]
  have time : duration (physicalSchedule (physicalPhase (terms H n) 0) (packets blocks dt n)) =
      duration (packets blocks dt n) := by
    simp [duration,physicalSchedule,List.map_map,Function.comp_def]
  rw [← time,phases]
  exact propagate_phases _ dt hdt n

omit [Fintype J] [DecidableEq J] in
private theorem step_eq_lift (H : J → Mat (S × B)) (blocks : List (Finset J))
    {n : ℕ} (k : Fin n) (t : ℝ) :
    step (terms H n) (blocks.map (Finset.map (phaseLabel k))) t =
      liftPhase n k (step H blocks t) := by
  let L := liftPhase n k (S := S) (B := B)
  have block (b : Finset J) : (∑ j ∈ b.map (phaseLabel k), terms H n j)=L (∑ j ∈ b,H j) := by
    simp only [Finset.sum_map,terms,phaseLabel,Function.Embedding.coeFn_mk,map_sum,L]
  simp only [step,PacketDefect.layers,List.map_map,map_list_prod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply,block,map_evolution,L]

omit [Fintype J] [DecidableEq J] in
private theorem meshProduct_repeated (H : J → Mat (S × B))
    (P : Mesh J) (r : ℕ) :
    meshProduct H (packetMesh r P)=
      (P.map (fun l => step H l.2 (l.1/(r+1:ℝ))^(r+1))).reverse.prod := by
  induction P with
  | nil => rfl
  | cons l P ih =>
    simp only [packetMesh,List.flatMap_cons,meshProduct_append,List.map_cons,
      List.reverse_cons,List.prod_append,List.prod_cons,List.prod_nil,mul_one]
    rw [show P.flatMap (fun l => List.replicate (r+1) (l.1/(r+1:ℝ),l.2)) =
          packetMesh r P from rfl,ih]
    simp [meshProduct]

omit [Fintype J] [DecidableEq J] in
/-- The refined comparison endpoint is also a fresh-packet stream, with
one packet operator given by the synchronized block steps. -/
theorem mesh_endpoint (H : J → Mat (S × B)) (blocks : List (Finset J)) (dt : ℝ) (n r : ℕ) :
    meshProduct (terms H n) (packetMesh r (packets blocks dt n)) =
      stream (step H blocks (dt/(r+1:ℝ))^(r+1)) n := by
  rw [meshProduct_repeated,stream_eq_product,packets,List.map_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext k
  change step (terms H n) (blocks.map (Finset.map (phaseLabel k))) (dt/(r+1:ℝ))^(r+1)=_
  rw [step_eq_lift, map_pow]

end Blocks
end
end MemoryProofs.PacketStreamSchedule

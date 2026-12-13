import MemoryProofs.PacketProductCones

namespace MemoryProofs.PacketMeshCones
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.PacketSupport
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolPath
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {X R J : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

private theorem evolution_add (A B : Op X R) (comm : Commute A B) (t : ℝ) :
    evolution (A+B) t=evolution A t*evolution B t := by
  unfold evolution
  rw [smul_add,Matrix.exp_add_of_commute ℂ _ _ ((comm.smul_left _).smul_right _)]

omit [DecidableEq R] in
private theorem pull_mul (U V A : Op X R) : pull (U*V) A=pull V (pull U A) := by
  simp only [pull,Matrix.conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype J] [DecidableEq J] in
/-- A clean layer of pairwise disjoint terms advances a backward
observable only to the next neighborhood, even if the layer has
extensively many gates. -/
theorem pull_layer (H : J → Op X R) (patch : J → Finset X) (b : Finset J)
    (herm : ∀ j, (H j)ᴴ=H j) (localH : ∀ j, H j ∈ algebra R (patch j))
    (dis : (↑b : Set J).Pairwise (fun i j => Disjoint (patch i) (patch j)))
    (near : X → Finset X) (self : ∀ i, i ∈ near i)
    (range_one : ∀ j, ∀ i ∈ patch j, patch j ⊆ near i)
    (s : Finset X) (A : Op X R) (localA : A ∈ algebra R s) (t : ℝ) :
    pull (evolution (∑ j ∈ b,H j) t) A ∈ algebra R (neighbors near s) := by
  let touch := b.filter fun j => ¬Disjoint s (patch j)
  let far := b.filter fun j => Disjoint s (patch j)
  let H₁ := ∑ j ∈ touch, H j
  let H₂ := ∑ j ∈ far, H j
  have split : H₁+H₂=∑ j ∈ b,H j := by
    simpa only [H₁,H₂,touch,far,not_not] using
      Finset.sum_filter_add_sum_filter_not b (fun j => ¬Disjoint s (patch j)) H
  have h12 : Commute H₂ H₁ := by
    refine Commute.sum_left _ _ _ (fun j hj => Commute.sum_right _ _ _ (fun k hk => ?_))
    have hjb : j ∈ b := (mem_filter.mp hj).1
    have hkb : k ∈ b := (mem_filter.mp hk).1
    have neq : j≠k := fun eq => (mem_filter.mp hk).2 (eq ▸ (mem_filter.mp hj).2)
    exact disjoint_comm (dis hjb hkb neq) (localH j) (localH k)
  have hA : Commute H₂ A := by
    refine Commute.sum_left _ _ _ (fun j hj => ?_)
    exact disjoint_comm (mem_filter.mp hj).2.symm (localH j) localA
  have u : evolution H₂ t * (evolution H₂ t)ᴴ=1 :=
    evolution_unitary H₂ (by simp [H₂,Matrix.conjTranspose_sum,herm]) t
  have far_pull : pull (evolution H₂ t) A=A := by
    unfold pull
    have co : Commute (evolution H₂ t) A := (hA.smul_left _).exp_left ℂ
    rw [Matrix.mul_assoc,co.symm.eq,← Matrix.mul_assoc,mul_eq_one_comm.mp u,Matrix.one_mul]
  have domain : s ⊆ neighbors near s := fun i hi => mem_biUnion.mpr ⟨i,hi,self i⟩
  have hlocal : H₁ ∈ algebra R (neighbors near s) := by
    apply (algebra R _).sum_mem
    intro j hj
    obtain ⟨i,hi,hp⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hj).2
    exact PacketSupport.mono (fun a ha => mem_biUnion.mpr ⟨i,hi,range_one j i hp ha⟩) (localH j)
  have f := evolution_local (neighbors near s) hlocal t
  have adj : (evolution H₁ t)ᴴ ∈ algebra R (neighbors near s) := by
    have herm₁ : H₁ᴴ=H₁ := by simp [H₁,Matrix.conjTranspose_sum,herm]
    have e : (evolution H₁ t)ᴴ=evolution H₁ (-t) := by
      unfold evolution
      rw [← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,herm₁]
      congr 2
      simp [Complex.star_def]
    rw [e]
    exact evolution_local (neighbors near s) hlocal _
  rw [← split,add_comm,evolution_add H₂ H₁ h12,pull_mul,far_pull]
  exact (algebra R _).mul_mem ((algebra R _).mul_mem adj (PacketSupport.mono domain localA)) f

/-- Layers in the order in which the final observable first meets
their conjugations. -/
def layers (S : Mesh J) : List (ℝ × Finset J) :=
  S.reverse.flatMap fun l => l.2.map fun b => (l.1,b)

omit [Fintype J] [DecidableEq J] in
theorem meshProduct_layers (H : J → Op X R) (S : Mesh J) :
    meshProduct H S=((layers S).map fun l => evolution (∑ j ∈ l.2,H j) l.1).prod := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [show meshProduct H (a::S)=meshProduct H S*step H a.2 a.1 by
      simp [meshProduct],ih,layers,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.map_append,List.prod_append,step,PacketDefect.layers,List.map_map]
    rfl

omit [Fintype J] [DecidableEq J] in
/-- A backward mesh outcome effect is local in a ball whose radius is
the number of disjoint layers, independent of the layer populations. -/
theorem pull_mesh_support (H : J → Op X R) (patch : J → Finset X) (S : Mesh J)
    (herm : ∀ j, (H j)ᴴ=H j) (localH : ∀ j, H j ∈ algebra R (patch j))
    (dis : ∀ l ∈ S, ∀ b ∈ l.2, (↑b : Set J).Pairwise (fun i j => Disjoint (patch i) (patch j)))
    (near : X → Finset X) (self : ∀ i, i ∈ near i)
    (range_one : ∀ j, ∀ i ∈ patch j, patch j ⊆ near i)
    (s : Finset X) (A : Op X R) (localA : A ∈ algebra R s) :
    pull (meshProduct H S) A ∈ algebra R ((neighbors near)^[(layers S).length] s) := by
  rw [meshProduct_layers]
  have hd (l : ℝ × Finset J) (hl : l ∈ layers S) :
      (↑l.2 : Set J).Pairwise (fun i j => Disjoint (patch i) (patch j)) := by
    obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact dis q (List.mem_reverse.mp hq) b hb
  generalize layers S=Q at hd ⊢
  induction Q generalizing s A with
  | nil => simpa [pull] using localA
  | cons l Q ih =>
    rw [List.map_cons,List.prod_cons,pull_mul,List.length_cons,Function.iterate_succ_apply]
    exact ih _ _ (pull_layer H patch l.2 herm localH (hd l List.mem_cons_self)
      near self range_one s A localA l.1) (fun x hx => hd x (List.mem_cons_of_mem _ hx))

end
end MemoryProofs.PacketMeshCones

import MemoryProofs.CSSHoldClosure
import MemoryProofs.PacketColoring

namespace MemoryProofs.CSSPacketGeometry
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSPacketFrequencies MemoryProofs.CSSPacketSchedule
open MemoryProofs.CSSJointBasis (chip)
open MemoryProofs.LogisticLocal MemoryProofs.PacketColoring MemoryProofs.PacketQubitStream
open MemoryProofs.PacketStreamSchedule MemoryProofs.PacketMeshClosure
open MemoryProofs.PacketContactGeometry MemoryProofs.PacketExchangeSupport
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

section Coloring
variable {K X : Type*} [Fintype K] [DecidableEq K] [DecidableEq X]

omit [Fintype K] in
private theorem mem_used (B : List (Finset K)) (k : K) :
    k ∈ usedContacts B ↔ ∃ b ∈ B, k ∈ b := by
  induction B with
  | nil => simp [usedContacts]
  | cons b B ih => simp [usedContacts,ih,or_and_right,exists_or]

private theorem partition_of_colors {p : ℕ} (color : K → Fin p) :
    ∀ (ks : List (Fin p)), ks.Nodup →
      distinctBlocks (ks.map (fun z => univ.filter (fun k => color k=z))) := by
  intro ks
  induction ks with
  | nil => simp [distinctBlocks]
  | cons a ks ih =>
    intro nodup
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nodup
    refine ⟨Finset.disjoint_left.mpr ?_,ih rest⟩
    intro j hj hrest
    obtain ⟨b,hb,hjb⟩ := (mem_used _ _).mp hrest
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
    exact fresh (((mem_filter.mp hj).2.symm.trans (mem_filter.mp hjb).2) ▸ hz)

/-- The overlap coloring produces a partition of the simultaneously
applied physical terms. Empty colors can occur, and all labels occur exactly
once. -/
theorem color_blocks (P : K → Finset X) (q d : ℕ)
    (width : ∀ k, (P k).card≤q)
    (degree : ∀ x, (univ.filter (fun k => x ∈ P k)).card≤d) :
    ∃ B : List (Finset K), B.length=q*d+1 ∧ usedContacts B=univ ∧
      distinctBlocks B ∧ ∀ b ∈ B, (↑b : Set K).Pairwise (fun i j => Disjoint (P i) (P j)) := by
  obtain ⟨color,hc⟩ := disjoint_colors P q d width degree
  let colors := List.finRange (q*d+1)
  let B := colors.map (fun z => univ.filter (fun k => color k=z))
  refine ⟨B,by simp [B,colors],?_,partition_of_colors color _ (List.nodup_finRange _),?_⟩
  · ext k
    rw [mem_used]
    refine iff_true_intro ⟨_,List.mem_map.mpr ⟨color k,by simp [colors],rfl⟩,by simp⟩ |>.trans
      (iff_true_intro (mem_univ k)).symm
  · intro b hb i hi j hj neq
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
    exact hc i j neq ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
end Coloring

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
  [DecidableEq X] [DecidableEq Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "One" => I ⊕ Freq
local notation "C" => X ⊕ Z
local instance eqTerm : DecidableEq (Term rx rz) := Classical.decEq _

private def checkPatch (c : C) : Finset One := CSSPauliChecks.patch (chip I Freq) (CSSPauliChecks.row rx rz c)

omit [DecidableEq X] [DecidableEq Z] in
private theorem check_mem (x : I) (c : C) :
    (Sum.inl x : One) ∈ checkPatch rx rz c ↔ CSSPauliChecks.row rx rz c x ≠ 0 :=
  chip_mem_patch (chip I Freq) _ x

omit [DecidableEq X] [DecidableEq Z] in
private theorem private_not_check (j : Freq) (c : C) : (Sum.inr j : One) ∉ checkPatch rx rz c := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  change (Sum.inl i : One)=Sum.inr j at hi
  cases hi

omit [DecidableEq X] [DecidableEq Z] in
private theorem incidence_checks (d : ℕ)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i ≠ 0)).card≤d)
    (x : One) : (univ.filter (fun c => x ∈ checkPatch rx rz c)).card≤d := by
  cases x with
  | inl i => simpa only [check_mem] using degree i
  | inr j => simp [private_not_check]

omit [DecidableEq X] [DecidableEq Z] in
private theorem changed_le (d : ℕ)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i ≠ 0)).card≤d)
    (p : I × Axis) : (changedChecks (rowMap rx) (rowMap rz) (shift rx rz p)).card≤d :=
  (CSSPauliComparison.changed_degree rx rz (chip I Freq) p).trans (incidence_checks rx rz d degree (.inl p.1))

private theorem card_sum_filter {K H : Type*} [Fintype K] [Fintype H]
    (P : K ⊕ H → Prop) [DecidablePred P]
    [DecidablePred (P ∘ Sum.inl)] [DecidablePred (P ∘ Sum.inr)] :
    (univ.filter P).card=(univ.filter (P ∘ Sum.inl)).card+(univ.filter (P ∘ Sum.inr)).card := by
  classical
  rw [← card_disjSum]
  congr 1
  ext z
  cases z <;> simp [Finset.mem_disjSum,Function.comp_def]

omit [DecidableEq X] [DecidableEq Z] in
/-- Both free families and the resonant terms fit a bounded-width,
bounded-incidence tensor geometry on the actual one-packet register. -/
theorem one_packet_geometry (w d : ℕ)
    (width : ∀ c, (univ.filter (fun i => CSSPauliChecks.row rx rz c i ≠ 0)).card≤w)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i ≠ 0)).card≤d) :
    let q := max w (2+d*w)
    let u := d+(1+d*w)*(3*(d/2+1))+2
    (∀ j, (termPatch rx rz j).card≤q) ∧
    (∀ x : One, (univ.filter (fun j => x ∈ termPatch rx rz j)).card≤u) ∧
    (Fintype.card Freq≤Fintype.card I*(3*(d/2+1))) := by
  intro q u
  have row (c : C) : (checkPatch rx rz c).card≤w := by
    simpa only [checkPatch,CSSPauliChecks.patch,Finset.card_map] using width c
  have incident (j : Freq) (c : C)
      (h : c ∈ changedChecks (rowMap rx) (rowMap rz) (shift rx rz (owner rx rz j))) :
      (Sum.inl (owner rx rz j).1 : One) ∈ checkPatch rx rz c :=
    (check_mem rx rz _ _).mpr ((changed_iff rx rz (owner rx rz j) c).mp h).1
  have hw (j : Freq) : (canonicalPatch rx rz j).card≤2+d*w :=
    contact_size _ _ _ (checkPatch rx rz) d w (changed_le rx rz d degree _) (fun c _ => row c)
  have inc (x : One) : (univ.filter (fun j => x ∈ canonicalPatch rx rz j)).card≤
      (1+d*w)*(3*(d/2+1))+1 :=
    resonant_incidence (checkPatch rx rz) (fun j : Freq => (Sum.inl (owner rx rz j).1 : One))
      Sum.inr (fun j => changedChecks (rowMap rx) (rowMap rz) (shift rx rz (owner rx rz j)))
      incident Sum.inr_injective (3*(d/2+1)) w d row (incidence_checks rx rz d degree)
      (multiplicity rx rz d (changed_le rx rz d degree)) x
  refine ⟨?_,?_,register_card rx rz d (changed_le rx rz d degree)⟩
  · rintro (c|j|j)
    · exact (row c).trans (le_max_left _ _)
    · exact ((card_singleton _).le.trans (by omega : (1:ℕ)≤2+d*w)).trans (le_max_right _ _)
    · exact (hw j).trans (le_max_right _ _)
  · intro x
    have aux : (univ.filter (fun j : Freq => x ∈ ({Sum.inr j} : Finset One))).card≤1 := by
      apply card_le_one.mpr
      intro j hj k hk
      exact Sum.inr_injective ((mem_singleton.mp (mem_filter.mp hj).2).symm.trans
        (mem_singleton.mp (mem_filter.mp hk).2))
    rw [card_sum_filter (fun j : Term rx rz => x ∈ termPatch rx rz j)]
    change (univ.filter (fun j => x ∈ checkPatch rx rz j)).card+
      (univ.filter (fun j : Freq ⊕ Freq => x ∈ termPatch rx rz (.inr j))).card ≤ u
    rw [card_sum_filter (fun j : Freq ⊕ Freq => x ∈ termPatch rx rz (.inr j))]
    change (univ.filter (fun j => x ∈ checkPatch rx rz j)).card+
      ((univ.filter (fun j : Freq => x ∈ ({Sum.inr j} : Finset One))).card+
       (univ.filter (fun j => x ∈ canonicalPatch rx rz j)).card) ≤ u
    exact (add_le_add (incidence_checks rx rz d degree x) (add_le_add aux (inc x))).trans_eq (by unfold u; omega)

omit [DecidableEq X] [DecidableEq Z] in
/-- Phase tagging replicates a contact at most once per packet. On a chip
site, summing the incidence over phases costs only the fixed packet count. -/
theorem phase_incidence (n d : ℕ)
    (degree : ∀ x : One, (univ.filter (fun j => x ∈ termPatch rx rz j)).card≤d)
    (s : Sites I Freq n) :
    (@Finset.filter (Fin n × Term rx rz) (fun j => s ∈ (termPatch rx rz j.2).map (phaseSite j.1)) (Classical.decPred _) univ).card≤n*d := by
  classical
  let x : One := s.elim Sum.inl (fun a => Sum.inr a.2)
  let T₀ := univ.filter (fun j => x ∈ termPatch rx rz j)
  have sub : (@Finset.filter (Fin n × Term rx rz) (fun j => s ∈ (termPatch rx rz j.2).map (phaseSite j.1)) (Classical.decPred _) univ) ⊆
      (univ : Finset (Fin n)) ×ˢ T₀ := by
    intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_map.mp ((mem_filter.mp hj).2)
    have same : x=y := by
      cases y <;> rfl
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,same.symm ▸ hy⟩⟩
  exact (card_le_card sub).trans (by
    rw [Finset.card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (degree x))

omit [DecidableEq X] [DecidableEq Z] in
/-- The derived coloring is independent of code length, and its partition
property is retained in every packed simultaneous phase. -/
theorem canonical_blocks (w d : ℕ)
    (width : ∀ c, (univ.filter (fun i => CSSPauliChecks.row rx rz c i ≠ 0)).card≤w)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i ≠ 0)).card≤d) :
    let q := max w (2+d*w)
    let u := d+(1+d*w)*(3*(d/2+1))+2
    ∃ B : List (Finset (Term rx rz)),
      B.length=q*u+1 ∧ usedContacts B=univ ∧
      (∀ b ∈ B, (↑b : Set (Term rx rz)).Pairwise (fun i j => Disjoint (termPatch rx rz i) (termPatch rx rz j))) ∧
      ∀ dt n l, l ∈ packets B dt n → distinctBlocks l.2 := by
  intro q u
  obtain ⟨w',d',_⟩ := one_packet_geometry rx rz w d width degree
  obtain ⟨B,len,cover,partition,dis⟩ := color_blocks (termPatch rx rz) q u w' d'
  exact ⟨B,len,cover,dis,fun dt n l hl => (packets_phase B partition dt n l hl).2.2⟩

omit [DecidableEq X] [DecidableEq Z] in
/-- The enlarged collision register has one shared chip and a private
packet register per physical collision. -/
theorem site_count (n d : ℕ)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i ≠ 0)).card≤d) :
    Fintype.card (Sites I Freq n) ≤ (1+n*(3*(d/2+1)))*Fintype.card I := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have h := Nat.mul_le_mul_left n (register_card rx rz d (changed_le rx rz d degree))
  exact (Nat.add_le_add_left h _).trans_eq (by ring)

omit [DecidableEq X] [DecidableEq Z] in
/-- Check widths and site degrees lift to the exact phase-tagged terms.
For a fixed phase, the check incidence is still bounded by the chip
check degree; there is no multiplication by the number of phases. -/
theorem fixed_phase_checks {n : ℕ} (k : Fin n) (d : ℕ)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i ≠ 0)).card≤d)
    (x : Sites I Freq n) :
    (@Finset.filter C (fun c => x ∈ (termPatch rx rz (.inl c)).map (phaseSite k))
      (Classical.decPred _) univ).card≤d := by
  classical
  let y : One := x.elim Sum.inl (fun a => Sum.inr a.2)
  apply (card_le_card (t := univ.filter (fun c => y ∈ checkPatch rx rz c)) ?_).trans
    (incidence_checks rx rz d degree y)
  intro c hc
  obtain ⟨z,hz,rfl⟩ := mem_map.mp ((mem_filter.mp hc).2)
  have eq : y=z := by cases z <;> rfl
  exact mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hz⟩

omit [DecidableEq X] [DecidableEq Z] in
/-- A nonzero chip-check row and the two explicit contact sites guarantee
nonempty support for the incidence sum used in the mesh bound. -/
theorem phase_nonempty (rows : ∀ c : C, ∃ i, CSSPauliChecks.row rx rz c i ≠ 0)
    {n : ℕ} (k : Fin n) (j : Term rx rz) :
    ((termPatch rx rz j).map (phaseSite k)).Nonempty := by
  apply Finset.Nonempty.map
  rcases j with c|f|f
  · obtain ⟨i,hi⟩ := rows c
    exact ⟨.inl i,(check_mem rx rz i c).mpr hi⟩
  · exact singleton_nonempty _
  · exact ⟨.inl (owner rx rz f).1,mem_insert_self ..⟩

omit [DecidableEq X] [DecidableEq Z] in
/-- The raw generator seed is bounded uniformly even after the real
contact list is phase-tagged and the field acts on every chip site. -/
theorem phase_raw_seed (q d p n : ℕ)
    (width : ∀ j, (termPatch rx rz j).card≤q)
    (degree : ∀ x : One, (univ.filter (fun j => x ∈ termPatch rx rz j)).card≤d)
    (z : (Fin n × Term rx rz) ⊕ (Sites I Freq n ⊕ Empty)) :
    let P := fun j : Fin n × Term rx rz => (termPatch rx rz j.2).map (phaseSite j.1)
    (rawSeed P p (fun e : Empty => nomatch e) z).card≤max 1 (q*(1+n*d*q)^p) := by
  classical
  intro P
  rcases z with j|x|e
  · change (siteBall P (P j) p).card≤_
    have size (i : Fin n × Term rx rz) : (P i).card≤q := by simpa only [P,Finset.card_map] using width i.2
    refine (site_ball_size P (P j) q (n*d) p size ?_).trans
      ((Nat.mul_le_mul_right _ (size j)).trans (le_max_right _ _))
    intro s
    have bound := phase_incidence rx rz n d degree s
    refine le_trans ?_ bound
    apply card_le_card
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact hi
  · exact (card_singleton _).le.trans (le_max_left _ _)
  · exact isEmptyElim e
end
end MemoryProofs.CSSPacketGeometry

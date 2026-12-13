import MemoryProofs.CSSResonantCoordinates
import MemoryProofs.PacketColoring
import MemoryProofs.PacketMeshCones
import MemoryProofs.PacketContactGeometry

namespace MemoryProofs.CSSHoldCones
open Matrix Finset MemoryProofs.Thermal
open MemoryProofs.Barrier MemoryProofs.CSSPauliChecks MemoryProofs.CSSSyndromeBasis
open MemoryProofs.CSSPacketFrequencies MemoryProofs.CSSPacketSchedule MemoryProofs.CSSMeshCharge
open MemoryProofs.CSSResonantCoordinates MemoryProofs.FreshPacketStream
open MemoryProofs.PacketStreamSchedule MemoryProofs.PacketQubitStream MemoryProofs.PacketMeshClosure
open MemoryProofs.PacketSupport MemoryProofs.PacketProtocolSubdivision MemoryProofs.PacketMeshCones
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
  [DecidableEq X] [DecidableEq Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Joint" n => (I → Bool) × Registers (Freq → Bool) n
local instance termDecidableEq : DecidableEq (Term rx rz) := Classical.decEq _

omit [DecidableEq X] [DecidableEq Z] in
/-- The native generators are Hermitian, including zero-frequency
contacts and free packet-spin terms. -/
theorem native_term_hermitian (C : LabeledBasis rx rz) (g : ℝ) (n : ℕ)
    (j : Fin n × Term rx rz) :
    (nativeTerms (term rx rz g) n j)ᴴ=nativeTerms (term rx rz g) n j := by
  rw [← native_basis_term rx rz C g n j,basisToNative_adjoint]
  apply congrArg (basisToNative rx rz C n)
  have h : (termInBasis rx rz C g j.2)ᴴ=termInBasis rx rz C g j.2 := by
    rcases j.2 with a | a | a <;>
      simp [termInBasis,Diagonal.realDiag,Matrix.diagonal_conjTranspose,
        Matrix.conjTranspose_smul,Complex.star_def,PrivatePacket.contact_hermitian]
  ext x y
  simp only [Matrix.conjTranspose_apply,terms,liftPhase_entry]
  by_cases eq : ∀ i : Fin n, i ≠ j.1 → registerChart _ n x.2 i=registerChart _ n y.2 i
  · have sym : ∀ i : Fin n, i ≠ j.1 → registerChart _ n y.2 i=registerChart _ n x.2 i :=
      fun i hi => (eq i hi).symm
    simpa only [if_pos eq,if_pos sym,mul_one,Matrix.conjTranspose_apply] using
      congrFun (congrFun h (x.1,registerChart _ n x.2 j.1)) (y.1,registerChart _ n y.2 j.1)
  · have sym : ¬∀ i : Fin n, i ≠ j.1 → registerChart _ n y.2 i=registerChart _ n x.2 i :=
      fun f => eq (fun i hi => (f i hi).symm)
    simp [eq,sym]

/-- The binary outcome is the exact spectral effect of the measured
CSS check in the common check eigenbasis. -/
def readEffect (C : LabeledBasis rx rz) (n : ℕ) (c : X ⊕ Z) (b : Bool) : Mat (Joint n) :=
  Diagonal.realDiag (fun i => if CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label i.1) c=b
    then 1 else 0)

omit [DecidableEq X] [DecidableEq Z] in
theorem native_effect_local (C : LabeledBasis rx rz) (g : ℝ) (n : ℕ)
    (k : Fin n) (c : X ⊕ Z) (b : Bool) :
    basisToNative rx rz C n (readEffect rx rz C n c b) ∈
      algebra Bool ((termPatch rx rz (.inl c)).map (phaseSite k)) := by
  have ht : basisToNative rx rz C n (readEffect rx rz C n c true) ∈
      algebra Bool ((termPatch rx rz (.inl c)).map (phaseSite k)) :=
    native_check_local rx rz C g n k c
  cases b
  · have complement : readEffect rx rz C n c false=1-readEffect rx rz C n c true := by
      ext i j
      by_cases same : i=j
      · subst j
        cases h : CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label i.1) c <;>
          simp [readEffect,Diagonal.realDiag,h]
      · simp [readEffect,Diagonal.realDiag,Matrix.diagonal_apply,Matrix.one_apply,same]
    rw [complement,map_sub]
    let A := algebra Bool ((termPatch rx rz (.inl c)).map (phaseSite k))
    have one : basisToNative rx rz C n 1 ∈ A := by
      have ident : basisToNative rx rz C n 1 = (1 : Op (Sites I Freq n) Bool) := by
        convert (basisToNative rx rz C n).map_one using 1
      exact ident.symm ▸ A.one_mem
    exact A.sub_mem one ht
  · exact ht

/-- Every check's actual backward effect is supported in its backward
cone, and one coloring separates all these supports. The depth in the
color count is the number of layers on the refined collision schedule. -/
theorem colored_effects (C : LabeledBasis rx rz) (g dt : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ) (k : Fin n)
    (dis : ∀ b ∈ blocks, (↑b : Set (Term rx rz)).Pairwise
      (fun i j => Disjoint (termPatch rx rz i) (termPatch rx rz j)))
    (near : Sites I Freq n → Finset (Sites I Freq n)) (self : ∀ i, i ∈ near i)
    (symm : ∀ {i j}, i ∈ near j → j ∈ near i)
    (rangeOne : ∀ j : Fin n × Term rx rz,
      ∀ i ∈ (termPatch rx rz j.2).map (phaseSite j.1),
        (termPatch rx rz j.2).map (phaseSite j.1) ⊆ near i)
    (v b d : ℕ)
    (size : ∀ c : X ⊕ Z, ((termPatch rx rz (.inl c)).map (phaseSite k)).card ≤ v)
    (degree : ∀ x, (@Finset.filter (X ⊕ Z) (fun c =>
      x ∈ (termPatch rx rz (.inl c)).map (phaseSite k)) (Classical.decPred _) univ).card ≤ b)
    (nearSize : ∀ x, (near x).card ≤ d) :
    let S := packetMesh r (packets blocks dt n)
    let depth := (layers S).length
    let cone (c : X ⊕ Z) := (neighbors near)^[depth] ((termPatch rx rz (.inl c)).map (phaseSite k))
    let W := meshProduct (nativeTerms (term rx rz g) n) S
    ∃ color : X ⊕ Z → Fin ((v*d^depth)*(d^depth*b)+1),
      (∀ i j, i≠j → color i=color j → Disjoint (cone i) (cone j)) ∧
      ∀ c b, pull W (basisToNative rx rz C n (readEffect rx rz C n c b)) ∈ algebra Bool (cone c) := by
  intro S depth cone W
  classical
  let checkPatch (c : X ⊕ Z) := (termPatch rx rz (.inl c)).map (phaseSite k)
  have deg (x : Sites I Freq n) : (univ.filter fun c => x ∈ checkPatch c).card ≤ b := by
    exact degree x
  have chooseColor := PacketColoring.color_neighborhoods near symm checkPatch v b d depth size
  have hcoloring := chooseColor (by
    intro x
    convert deg x using 1
    congr 1
    ext c
    simp only [mem_filter,mem_univ,true_and]) nearSize
  obtain ⟨color,hcolor⟩ := hcoloring
  refine ⟨color,hcolor,fun c value => ?_⟩
  apply pull_mesh_support (nativeTerms (term rx rz g) n)
    (fun j => (termPatch rx rz j.2).map (phaseSite j.1)) S
    (native_term_hermitian rx rz C g n) (native_term_local rx rz g n)
    _ near self rangeOne _ _ (native_effect_local rx rz C g n k c value)
  intro l hl block hb
  obtain ⟨p,hp,rfl⟩ := packet_mesh_steps r (packets blocks dt n) l hl
  exact schedule_blocks_disjoint rx rz blocks dis dt n p hp block hb

/-- The graph for the cone is generated by the actual supports, including
the packet phase tags. Its degree is bounded by support size and incidence. -/
theorem native_colored_cones (C : LabeledBasis rx rz) (g dt : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ) (k : Fin n)
    (dis : ∀ b ∈ blocks, (↑b : Set (Term rx rz)).Pairwise
      (fun i j => Disjoint (termPatch rx rz i) (termPatch rx rz j)))
    (q d : ℕ)
    (size : ∀ j : Fin n × Term rx rz, ((termPatch rx rz j.2).map (phaseSite j.1)).card ≤ q)
    (degree : ∀ x : Sites I Freq n,
      (@Finset.filter (Fin n × Term rx rz) (fun j =>
        x ∈ (termPatch rx rz j.2).map (phaseSite j.1)) (Classical.decPred _) univ).card ≤ d) :
    let patch := fun j : Fin n × Term rx rz => (termPatch rx rz j.2).map (phaseSite j.1)
    let S := packetMesh r (packets blocks dt n)
    let depth := (layers S).length
    let cone (c : X ⊕ Z) := PacketContactGeometry.siteBall patch (patch (k,.inl c)) depth
    let W := meshProduct (nativeTerms (term rx rz g) n) S
    let m := (1+d*q)^depth
    ∃ color : X ⊕ Z → Fin ((q*m)*(m*d)+1),
      (∀ i j, i≠j → color i=color j → Disjoint (cone i) (cone j)) ∧
      (∀ c, (cone c).card ≤ q*m) ∧
      ∀ c b, pull W (basisToNative rx rz C n (readEffect rx rz C n c b)) ∈ algebra Bool (cone c) := by
  intro patch S depth cone W m
  letI siteEq : DecidableEq (Sites I Freq n) := inferInstance
  let near := PacketContactGeometry.siteNeighbors patch
  have bound (x : Sites I Freq n) : (univ.filter fun j : Fin n × Term rx rz => x ∈ patch j).card ≤ d := by
    have eq : (univ.filter fun j : Fin n × Term rx rz => x ∈ patch j) =
        @Finset.filter (Fin n × Term rx rz) (fun j => x ∈ patch j) (Classical.decPred _) univ := by
      ext j
      simp
    rw [eq]
    exact degree x
  have checks (x : Sites I Freq n) :
      (@Finset.filter (X ⊕ Z) (fun c =>
        x ∈ (termPatch rx rz (.inl c)).map (phaseSite k)) (Classical.decPred _) univ).card ≤ d := by
    let embed : (X ⊕ Z) ↪ Fin n × Term rx rz :=
      ⟨fun c => (k,.inl c),fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)⟩
    let u := @Finset.filter (X ⊕ Z) (fun c => x ∈ patch (embed c)) (Classical.decPred _) univ
    have sub : u.map embed ⊆ univ.filter (fun j : Fin n × Term rx rz => x ∈ patch j) := by
      rintro j hj
      obtain ⟨c,hc,rfl⟩ := mem_map.mp hj
      have h : x ∈ patch (embed c) := (@Finset.mem_filter _ (fun c => x ∈ patch (embed c))
        (Classical.decPred _) univ c).mp hc |>.2
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    have count := (Finset.card_map embed (s := u)).symm.trans_le ((card_le_card sub).trans (bound x))
    exact count
  have self (x : Sites I Freq n) : x ∈ near x := mem_insert_self _ _
  have sym {x y : Sites I Freq n} (h : x ∈ near y) : y ∈ near x := by
    rcases mem_insert.mp h with eq|hit
    · subst y
      exact self x
    · obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hit
      have hy : y ∈ patch j := (@Finset.mem_filter _ _ (fun i => Finset.decidableMem y (patch i)) _ _).mp hj |>.2
      exact PacketContactGeometry.patch_in_neighbors patch hx hy
  obtain ⟨color,separate,localA⟩ := colored_effects rx rz C g dt blocks n r k dis
    near self sym (fun _ _ hi => PacketContactGeometry.patch_in_neighbors patch hi)
    q d (1+d*q) (fun c => size (k,.inl c)) checks
    (PacketContactGeometry.site_neighbors_size patch q d size bound)
  refine ⟨color,separate,?_,localA⟩
  intro c
  exact (PacketContactGeometry.site_ball_size patch (patch (k,.inl c)) q d depth size bound).trans
    (Nat.mul_le_mul_right m (size (k,.inl c)))

end
end MemoryProofs.CSSHoldCones

import MemoryProofs.PacketHamiltonianVolterra
import MemoryProofs.PacketExchangeSupport

namespace MemoryProofs.PacketContactGeometry
open Finset MemoryProofs.PacketSupport MemoryProofs.PacketBoundaryPaths
open MemoryProofs.PacketHamiltonianVolterra MemoryProofs.PacketIncidence
open scoped BigOperators Matrix.L2OpNorm

noncomputable section
variable {J X : Type*} [Fintype J] [DecidableEq J] [DecidableEq X]

theorem overlap_eq_touching (patch : J → Finset X) (j : J) :
    overlapGraph patch j = touching (patch j) patch := by
  ext k
  simp only [overlapGraph,mem_filter,mem_univ,true_and,mem_touching]
  exact Finset.not_disjoint_iff

theorem overlap_degree (patch : J → Finset X) (s d : ℕ)
    (size : ∀ j, (patch j).card ≤ s)
    (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d) (j : J) :
    (overlapGraph patch j).card ≤ s*d := by
  rw [overlap_eq_touching]
  exact (PacketIncidence.cardinal (patch j) patch d (fun x _ => inc x)).trans
    (Nat.mul_le_mul_right d (size j))

/-- Sites in a common contact patch are neighbors. The original site is
retained even if it belongs to no Hamiltonian term. -/
def siteNeighbors (patch : J → Finset X) (x : X) : Finset X :=
  insert x ((univ.filter (fun j => x ∈ patch j)).biUnion patch)

def siteBall (patch : J → Finset X) (seed : Finset X) (r : ℕ) : Finset X :=
  (neighbors (siteNeighbors patch))^[r] seed

omit [DecidableEq J] in
theorem patch_in_neighbors (patch : J → Finset X) {x : X} {j : J} (hx : x ∈ patch j) :
    patch j ⊆ siteNeighbors patch x := by
  intro y hy
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hx⟩,hy⟩)

omit [DecidableEq J] in
theorem site_neighbors_size (patch : J → Finset X) (s d : ℕ)
    (size : ∀ j, (patch j).card ≤ s)
    (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d) (x : X) :
    (siteNeighbors patch x).card ≤ 1+d*s := by
  have h := (card_biUnion_le_card_mul (univ.filter (fun j => x ∈ patch j)) patch s
    (fun j _ => size j)).trans (Nat.mul_le_mul_right s (inc x))
  exact (card_insert_le _ _).trans (by omega)

omit [DecidableEq J] in
theorem site_ball_size (patch : J → Finset X) (seed : Finset X) (s d r : ℕ)
    (size : ∀ j, (patch j).card ≤ s)
    (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d) :
    (siteBall patch seed r).card ≤ seed.card*(1+d*s)^r :=
  ball_size (siteNeighbors patch) seed _ _ (site_neighbors_size patch s d size inc)

omit [DecidableEq J] in
theorem site_ball_succ (patch : J → Finset X) (seed : Finset X) (r : ℕ) :
    siteBall patch seed (r+1) = neighbors (siteNeighbors patch) (siteBall patch seed r) := by
  unfold siteBall
  rw [Function.iterate_succ_apply']

omit [DecidableEq J] in
theorem site_ball_mono (patch : J → Finset X) (seed : Finset X) :
    Monotone (siteBall patch seed) := by
  apply monotone_nat_of_le_succ
  intro r
  rw [site_ball_succ]
  intro x hx
  exact mem_biUnion.mpr ⟨x,hx,mem_insert_self _ _⟩

omit [DecidableEq J] in
/-- An overlap path of length n from the seed reaches a patch that is wholly
inside the site ball of radius n+1. The first step includes the seed contact. -/
theorem path_patch_in_ball (patch : J → Finset X) (seed : Finset X) :
    ∀ n j, reaches (overlapGraph patch) (fun i => ¬Disjoint (patch i) seed) n j →
      patch j ⊆ siteBall patch seed (n+1)
  | 0,j,h => by
    obtain ⟨x,hj,hs⟩ := Finset.not_disjoint_iff.mp h
    rw [site_ball_succ]
    intro y hy
    exact mem_biUnion.mpr ⟨x,hs,patch_in_neighbors patch hj hy⟩
  | n+1,j,⟨k,hjk,hk⟩ => by
    obtain ⟨x,hj,hk'⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hjk).2
    rw [site_ball_succ]
    intro y hy
    exact mem_biUnion.mpr ⟨x,path_patch_in_ball patch seed n k hk hk',patch_in_neighbors patch hj hy⟩

def omitted (patch : J → Finset X) (seed : Finset X) (r : ℕ) : Finset J :=
  univ.filter fun j => ¬patch j ⊆ siteBall patch seed r

omit [DecidableEq J] in
theorem omitted_distance (patch : J → Finset X) (seed : Finset X) (r : ℕ)
    (j : J) (hj : j ∈ omitted patch seed r) (n : ℕ) (hn : n < r) :
    ¬reaches (overlapGraph patch) (fun i => ¬Disjoint (patch i) seed) n j := by
  intro h
  exact (mem_filter.mp hj).2 ((path_patch_in_ball patch seed n j h).trans
    (site_ball_mono patch seed (Nat.succ_le_of_lt hn)))

omit [DecidableEq J] in
/-- Counting each allowed gap once per axis bounds the number of labels
at a site. With the spectral candidate bound m = 2^d this gives 3*2^d. -/
theorem label_multiplicity (anchor : J → X) (axis : J → Fin 3) (gap : J → ℝ)
    (allowed : X → Fin 3 → Finset ℝ) (m : ℕ)
    (listed : ∀ j, gap j ∈ allowed (anchor j) (axis j))
    (limit : ∀ x a, (allowed x a).card ≤ m)
    (unique : ∀ i j, anchor i=anchor j → axis i=axis j → gap i=gap j → i=j) (x : X) :
    (univ.filter (fun j => anchor j=x)).card ≤ 3*m := by
  classical
  let fiber := univ.filter (fun j => anchor j=x)
  let f (j : ↥fiber) : Σ a : Fin 3, ↥(allowed x a) :=
    ⟨axis j.val,⟨gap j.val,(mem_filter.mp j.property).2 ▸ listed j.val⟩⟩
  have inj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    have ha : axis i.val=axis j.val := congrArg Sigma.fst h
    have hg : gap i.val=gap j.val := congrArg (fun p : Σ a : Fin 3, ↥(allowed x a) => p.2.val) h
    exact unique _ _ ((mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm) ha hg
  calc
    _ = Fintype.card ↥fiber := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Σ a : Fin 3, ↥(allowed x a)) := Fintype.card_le_of_injective f inj
    _ = ∑ a : Fin 3, (allowed x a).card := by rw [Fintype.card_sigma]; simp only [Fintype.card_coe]
    _ ≤ _ := (sum_le_sum fun a _ => limit x a).trans_eq (by simp)

section Resonant
open MemoryProofs.PacketExchangeSupport
variable {C : Type*} [Fintype C] [DecidableEq C]

omit [DecidableEq J] in
/-- The actual gap selector admits at most 2^d distinct drops per axis.
The contact labels therefore contribute at most 3*2^d per Pauli site. -/
theorem candidate_label_multiplicity (anchor : J → X) (axis : J → Fin 3) (gap : J → ℝ)
    {L : X → Fin 3 → Type*} [∀ x a, Fintype (L x a)] [∀ x a, DecidableEq (L x a)]
    (weight : ∀ x a, L x a → ℝ) (d : ℕ)
    (dimension : ∀ x a, Fintype.card (L x a) ≤ d)
    (listed : ∀ j, gap j ∈ candidates (weight (anchor j) (axis j)))
    (unique : ∀ i j, anchor i=anchor j → axis i=axis j → gap i=gap j → i=j) (x : X) :
    (univ.filter (fun j => anchor j=x)).card ≤ 3*2^d := by
  apply label_multiplicity anchor axis gap (fun y a => candidates (weight y a)) (2^d)
    listed _ unique x
  intro y a
  refine (candidate_count (weight y a)).trans ?_
  exact Nat.pow_le_pow_right (by decide) (dimension y a)

omit [Fintype J] [DecidableEq J] [DecidableEq C] in
/-- All flipped checks of a contact touch its Pauli seed. The bound is
the check incidence at that site. -/
theorem flipped_count (support : C → Finset X) (anchor : J → X) (flipped : J → Finset C)
    (incident : ∀ j c, c ∈ flipped j → anchor j ∈ support c) (d : ℕ)
    (degree : ∀ x, (univ.filter (fun c => x ∈ support c)).card ≤ d) (j : J) :
    (flipped j).card ≤ d := by
  exact (card_le_card (fun c hc => mem_filter.mpr ⟨mem_univ c,incident j c hc⟩)).trans (degree _)

omit [DecidableEq C] in
/-- A contact covering x is seeded in x's check neighborhood or has x
as its private packet. Counting the two possibilities gives a volume-free
site incidence bound for the enlarged tensor lattice. -/
theorem resonant_incidence (support : C → Finset X) (anchor packet : J → X)
    (flipped : J → Finset C) (incident : ∀ j c, c ∈ flipped j → anchor j ∈ support c)
    (privatePacket : Function.Injective packet) (z w d : ℕ)
    (width : ∀ c, (support c).card ≤ w)
    (degree : ∀ x, (univ.filter (fun c => x ∈ support c)).card ≤ d)
    (multiplicity : ∀ x, (univ.filter (fun j => anchor j=x)).card ≤ z) (x : X) :
    (univ.filter (fun j => x ∈ contactPatch (anchor j) (packet j) (flipped j) support)).card ≤
      (1+d*w)*z+1 := by
  let near := siteNeighbors support x
  let seeds := near.biUnion (fun y => univ.filter (fun j => anchor j=y))
  let packets := univ.filter (fun j => packet j=x)
  have seedCount : seeds.card ≤ (1+d*w)*z :=
    (card_biUnion_le_card_mul _ _ _ (fun y _ => multiplicity y)).trans
      (Nat.mul_le_mul_right _ (site_neighbors_size support w d width degree x))
  have packetCount : packets.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    exact privatePacket ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
  have cover : (univ.filter (fun j => x ∈ contactPatch (anchor j) (packet j) (flipped j) support)) ⊆
      seeds ∪ packets := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simp only [contactPatch,mem_insert,mem_biUnion] at h
    rcases h with h|h|⟨c,hc,hx⟩
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨x,mem_insert_self _ _,mem_filter.mpr ⟨mem_univ _,h.symm⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨anchor j,patch_in_neighbors support hx (incident j c hc),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add seedCount packetCount))

omit [DecidableEq C] in
/-- The bound specializes to the resonant selector's actual two added
sites and the union of its incident checks. The multiplicity is the number
of contacts per Pauli site, including its axes and candidate gaps. -/
theorem resonant_overlap_degree (support : C → Finset X) (anchor packet : J → X)
    (flipped : J → Finset C) (incident : ∀ j c, c ∈ flipped j → anchor j ∈ support c)
    (privatePacket : Function.Injective packet) (z w d : ℕ)
    (width : ∀ c, (support c).card ≤ w)
    (degree : ∀ x, (univ.filter (fun c => x ∈ support c)).card ≤ d)
    (multiplicity : ∀ x, (univ.filter (fun j => anchor j=x)).card ≤ z) (j : J) :
    (overlapGraph (fun k => contactPatch (anchor k) (packet k) (flipped k) support) j).card ≤
      (2+d*w)*((1+d*w)*z+1) :=
  overlap_degree _ _ _ (fun i => contact_size (anchor i) (packet i) (flipped i) support d w
    (flipped_count support anchor flipped incident d degree i) (fun c _ => width c))
    (resonant_incidence support anchor packet flipped incident privatePacket z w d width degree multiplicity) j

omit [DecidableEq C] in
theorem all_axis_overlap_degree (support : C → Finset X) (anchor packet : J → X)
    (flipped : J → Finset C) (incident : ∀ j c, c ∈ flipped j → anchor j ∈ support c)
    (privatePacket : Function.Injective packet) (w d : ℕ)
    (width : ∀ c, (support c).card ≤ w)
    (degree : ∀ x, (univ.filter (fun c => x ∈ support c)).card ≤ d)
    (axis : J → Fin 3) (gap : J → ℝ)
    {L : X → Fin 3 → Type*} [∀ x a, Fintype (L x a)] [∀ x a, DecidableEq (L x a)]
    (weight : ∀ x a, L x a → ℝ) (dimension : ∀ x a, Fintype.card (L x a) ≤ d)
    (listed : ∀ j, gap j ∈ candidates (weight (anchor j) (axis j)))
    (unique : ∀ i j, anchor i=anchor j → axis i=axis j → gap i=gap j → i=j) (j : J) :
    (overlapGraph (fun k => contactPatch (anchor k) (packet k) (flipped k) support) j).card ≤
      (2+d*w)*((1+d*w)*(3*2^d)+1) :=
  resonant_overlap_degree support anchor packet flipped incident privatePacket _ w d width degree
    (candidate_label_multiplicity anchor axis gap weight d dimension listed unique) j

end Resonant

section Boundary
open Matrix MemoryProofs.Thermal
variable {K : Type*} [Fintype X] [Fintype K] [DecidableEq K]

/-- Only contacts meeting the seed contribute to the initial commutator
mass. Its prefactor is bounded by site incidence and the seed support size. -/
theorem seed_mass (H : J → Op X K) (B : Op X K) (patch : J → Finset X) (seed : Finset X)
    (supported : ∀ j, H j ∈ algebra K (patch j)) (bLocal : B ∈ algebra K seed)
    (d : ℕ) (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d)
    {h : ℝ} (hh : 0 ≤ h) (nh : ∀ j, ‖H j‖ ≤ h) :
    (∑ j, ‖bracket (H j) B‖) ≤ (seed.card*d : ℕ)*(2*h*‖B‖) := by
  let near := touching seed patch
  have off (j : J) (_ : j ∈ univ) (hj : j ∉ near) : ‖bracket (H j) B‖ = 0 := by
    have dis : Disjoint (patch j) seed := Finset.disjoint_left.mpr
      (fun x hx hs => hj (mem_touching.mpr ⟨x,hs,hx⟩))
    have eq := (disjoint_comm dis (supported j) bLocal).eq
    simp [bracket,eq]
  have cap (j : J) : ‖bracket (H j) B‖ ≤ 2*h*‖B‖ := by
    unfold bracket
    refine (norm_sub_le ..).trans ?_
    calc _ ≤ ‖H j‖*‖B‖ + ‖B‖*‖H j‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
         _ ≤ h*‖B‖ + ‖B‖*h := add_le_add
           (mul_le_mul_of_nonneg_right (nh j) (norm_nonneg _))
           (mul_le_mul_of_nonneg_left (nh j) (norm_nonneg _))
         _ = _ := by ring
  rw [←sum_subset (subset_univ near) off]
  calc
    _ ≤ ∑ _j ∈ near, 2*h*‖B‖ := sum_le_sum (fun j _ => cap j)
    _ = near.card*(2*h*‖B‖) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast PacketIncidence.cardinal seed patch d (fun x _ => inc x)) (by positivity)

/-- Instantiate the Hamiltonian boundary integral directly with a patch
radius, a maximum patch size, and a site incidence bound. -/
theorem integrated_ball_boundary (H : J → Op X K) (S : List (ℝ × Finset J))
    (B : Op X K) (patch : J → Finset X) (seed : Finset X)
    (time : ∀ l ∈ S, 0 ≤ l.1) (herm : ∀ i, (H i)ᴴ=H i)
    (supported : ∀ i, H i ∈ algebra K (patch i)) (bLocal : B ∈ algebra K seed)
    (s d r : ℕ) (size : ∀ j, (patch j).card ≤ s)
    (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d)
    {T h μ : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ) (nh : ∀ i, ‖H i‖ ≤ h) :
    (∫ t in (0:ℝ)..T, ∑ i ∈ omitted patch seed r, commutatorProfile H S B i t) ≤
      T*((∑ j, ‖bracket (H j) B‖)*Real.exp (-μ*(r:ℝ))*
        Real.exp ((2*h)*(s*d : ℕ)*T*Real.exp μ)) := by
  have deg (j) : ((overlapGraph patch j).card : ℝ) ≤ (s*d : ℕ) := by
    exact_mod_cast overlap_degree patch s d size inc j
  exact integrated_supported_boundary H S B patch seed time herm supported bLocal
    (omitted patch seed r) hT hh (by positivity) hμ nh deg r (omitted_distance patch seed r)

/-- Boundary integral for resonant contacts with their Pauli seeds,
flipped checks and private bath spins. The degree, distance and seed
mass are supplied by the geometry proved in this module. -/
theorem integrated_resonant_boundary {C : Type*} [Fintype C]
    (H : J → Op X K) (S : List (ℝ × Finset J)) (B : Op X K) (seed : Finset X)
    (support : C → Finset X) (anchor packet : J → X) (flipped : J → Finset C)
    (incident : ∀ j c, c ∈ flipped j → anchor j ∈ support c)
    (privatePacket : Function.Injective packet) (z w d r : ℕ)
    (width : ∀ c, (support c).card ≤ w)
    (degree : ∀ x, (univ.filter (fun c => x ∈ support c)).card ≤ d)
    (multiplicity : ∀ x, (univ.filter (fun j => anchor j=x)).card ≤ z)
    (time : ∀ l ∈ S, 0 ≤ l.1) (herm : ∀ i, (H i)ᴴ=H i)
    (supported : ∀ j, H j ∈ algebra K (MemoryProofs.PacketExchangeSupport.contactPatch
      (anchor j) (packet j) (flipped j) support)) (bLocal : B ∈ algebra K seed)
    {T h μ : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ) (nh : ∀ i, ‖H i‖ ≤ h) :
    let patch j := MemoryProofs.PacketExchangeSupport.contactPatch (anchor j) (packet j) (flipped j) support
    let s := 2+d*w
    let a := (1+d*w)*z+1
    (∫ t in (0:ℝ)..T, ∑ i ∈ omitted patch seed r, commutatorProfile H S B i t) ≤
      T*(((seed.card*a : ℕ)*(2*h*‖B‖))*Real.exp (-μ*(r:ℝ))*
        Real.exp ((2*h)*(s*a : ℕ)*T*Real.exp μ)) := by
  dsimp only
  let patch j := MemoryProofs.PacketExchangeSupport.contactPatch (anchor j) (packet j) (flipped j) support
  let s := 2+d*w
  let a := (1+d*w)*z+1
  have size (j : J) : (patch j).card ≤ s := MemoryProofs.PacketExchangeSupport.contact_size
    (anchor j) (packet j) (flipped j) support d w (flipped_count support anchor flipped incident d degree j)
    (fun c _ => width c)
  have inc x : (univ.filter (fun j => x ∈ patch j)).card ≤ a :=
    resonant_incidence support anchor packet flipped incident privatePacket z w d width degree multiplicity x
  have tail := integrated_ball_boundary H S B patch seed time herm supported bLocal s a r size inc hT hh hμ nh
  have mass := seed_mass H B patch seed supported bLocal a inc hh nh
  refine tail.trans ?_
  gcongr

end Boundary
end
end MemoryProofs.PacketContactGeometry

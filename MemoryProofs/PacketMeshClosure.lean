import MemoryProofs.PacketEnergyClosure
import MemoryProofs.PacketIncidence

namespace MemoryProofs.PacketMeshClosure
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.PacketSupport
open MemoryProofs.PacketHamiltonianVolterra MemoryProofs.PacketContactGeometry MemoryProofs.PacketSpatialClosure
open scoped Matrix.L2OpNorm BigOperators Topology
noncomputable section
set_option maxHeartbeats 1600000

variable {I : Type*} [Fintype I] [DecidableEq I]

def duration {L : Type*} (schedule : List (ℝ × L)) : ℝ := (schedule.map Prod.fst).sum

/-- All gates in an elapsed chronological list have been applied. -/
theorem propagate_complete (schedule : List (ℝ × Mat I)) {T : ℝ}
    (times : ∀ l ∈ schedule, 0 ≤ l.1) (hT : duration schedule ≤ T) :
    propagate schedule T = ((schedule.map fun l => evolution l.2 l.1).reverse).prod := by
  induction schedule generalizing T with
  | nil => rfl
  | cons l rest ih =>
    have rtime : ∀ l ∈ rest, 0 ≤ l.1 := fun l hl => times l (List.mem_cons_of_mem _ hl)
    have rpos : 0 ≤ duration rest := List.sum_nonneg (fun x hx => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact rtime q hq)
    change l.1+duration rest ≤ T at hT
    obtain ⟨dt,H⟩ := l
    have dtT : dt ≤ T := le_trans (le_add_of_nonneg_right rpos) hT
    have tail : duration rest ≤ T-dt := by linarith
    simp only [propagate,if_pos dtT,ih rtime tail,List.map_cons,List.reverse_cons,
      List.prod_append,List.prod_cons,List.prod_nil,mul_one]

private theorem evolution_neg_generator (H : Mat I) (herm : Hᴴ=H) (t : ℝ) :
    evolution (-H) t=(evolution H t)ᴴ := by
  unfold evolution
  rw [← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,herm,smul_neg]
  congr 1
  rw [← neg_smul]
  congr 1
  simp [Complex.star_def]

variable {J : Type*}

/-- Forward and inverse contacts use the same spatial patch. The inverse
contact carries a negative generator, with a nonnegative duration. -/
def signedContact (H : J → Mat I) (j : Bool × J) : Mat I :=
  if j.1 then -H j.2 else H j.2

def signedBlock (undo : Bool) (L : Finset J) : Finset (Bool × J) :=
  L.map ⟨fun j => (undo,j),fun _ _ h => congrArg Prod.snd h⟩

omit [Fintype I] [DecidableEq I] in
private theorem signed_sum (H : J → Mat I) (undo : Bool) (L : Finset J) :
    (∑ j ∈ signedBlock undo L, signedContact H j) =
      if undo then -(∑ j ∈ L, H j) else ∑ j ∈ L, H j := by
  cases undo <;> simp [signedBlock,signedContact,Finset.sum_neg_distrib]

/-- The chronological implementation of a partial product step. -/
def forwardStep (blocks : List (Finset J)) (t : ℝ) : List (ℝ × Finset (Bool × J)) :=
  blocks.reverse.map fun b => (t,signedBlock false b)

/-- Invert a partial step by applying its negative generators in reverse
order. This representation keeps the spatial patches of the original gates. -/
def inverseStep (blocks : List (Finset J)) (t : ℝ) : List (ℝ × Finset (Bool × J)) :=
  blocks.map fun b => (t,signedBlock true b)

def step (H : J → Mat I) (blocks : List (Finset J)) (t : ℝ) :=
  PacketDefect.layers (blocks.map fun b => ∑ j ∈ b, H j) t

private theorem forward_product (H : J → Mat I) (blocks : List (Finset J)) (t : ℝ) :
    (((matrixSchedule (signedContact H) (forwardStep blocks t) id).map
      fun l => evolution l.2 l.1).reverse).prod = step H blocks t := by
  simp only [matrixSchedule,forwardStep,List.map_map,List.map_reverse,List.reverse_reverse,
    Function.comp_def,id_eq,signed_sum,if_false,step,PacketDefect.layers,Bool.false_eq_true]

private theorem inverse_product (H : J → Mat I) (blocks : List (Finset J)) (t : ℝ)
    (herm : ∀ j, (H j)ᴴ=H j) :
    (((matrixSchedule (signedContact H) (inverseStep blocks t) id).map
      fun l => evolution l.2 l.1).reverse).prod = (step H blocks t)ᴴ := by
  induction blocks with
  | nil => simp [matrixSchedule,inverseStep,step,PacketDefect.layers]
  | cons b bs ih =>
    have h : (∑ j ∈ b, H j)ᴴ=∑ j ∈ b, H j := by simp [Matrix.conjTranspose_sum,herm]
    simp only [step,PacketDefect.layers,List.map_cons,List.prod_cons,Matrix.conjTranspose_mul]
    simp only [matrixSchedule,inverseStep,List.map_cons,List.reverse_cons,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one]
    simp only [id_eq,signed_sum,if_true]
    rw [evolution_neg_generator _ h]
    exact congrArg (fun A => A*(evolution (∑ j ∈ b, H j) t)ᴴ) ih

/-- Concatenate the inverse current partial step and the remaining forward
steps in chronological order. The label set for each layer is retained. -/
def meshSuffix (current : List (Finset J)) (s : ℝ)
    (future : List (ℝ × List (Finset J))) : List (ℝ × Finset (Bool × J)) :=
  inverseStep current s ++ future.flatMap (fun l => forwardStep l.2 l.1)

def meshProduct (H : J → Mat I) (future : List (ℝ × List (Finset J))) : Mat I :=
  ((future.map fun l => step H l.2 l.1).reverse).prod

private theorem future_product (H : J → Mat I) (future : List (ℝ × List (Finset J))) :
    (((matrixSchedule (signedContact H) (future.flatMap (fun l => forwardStep l.2 l.1)) id).map
      fun l => evolution l.2 l.1).reverse).prod = meshProduct H future := by
  induction future with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatMap_cons,matrixSchedule,List.map_append,List.reverse_append,List.prod_append]
    change _ * _ = meshProduct H (l::ls)
    change (((matrixSchedule (signedContact H) (ls.flatMap (fun l => forwardStep l.2 l.1)) id).map
      fun l => evolution l.2 l.1).reverse).prod *
        (((matrixSchedule (signedContact H) (forwardStep l.2 l.1) id).map
          fun l => evolution l.2 l.1).reverse).prod = _
    rw [ih,forward_product]
    simp [meshProduct]

/-- Exact physical suffix identity, including the inverse of the current
partial step. Completed earlier steps cancel if their common prefix is unitary. -/
theorem mesh_suffix_exact (H : J → Mat I) (P : Mat I)
    (current : List (Finset J)) {s T : ℝ} (future : List (ℝ × List (Finset J)))
    (unit : P*Pᴴ=1) (herm : ∀ j, (H j)ᴴ=H j)
    (hs : 0 ≤ s) (hf : ∀ l ∈ future, 0 ≤ l.1)
    (hT : duration (meshSuffix current s future) ≤ T) :
    (meshProduct H future*P)*(step H current s*P)ᴴ =
      propagate (matrixSchedule (signedContact H) (meshSuffix current s future) id) T := by
  let S := meshSuffix current s future
  have time : ∀ l ∈ S, 0 ≤ l.1 := by
    intro l hl
    rcases List.mem_append.mp hl with hl|hl
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
      exact hs
    · obtain ⟨chunk,hc,hm⟩ := List.mem_flatMap.mp hl
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      exact hf chunk hc
  have d : duration (matrixSchedule (signedContact H) S id)=duration S := by
    simp [duration,matrixSchedule,List.map_map,Function.comp_def]
  have timeM : ∀ l ∈ matrixSchedule (signedContact H) S id, 0 ≤ l.1 := by
    intro l hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    exact time b hb
  rw [propagate_complete _ timeM (d.trans_le hT),show S=meshSuffix current s future from rfl]
  simp only [meshSuffix,matrixSchedule,List.map_append,List.reverse_append,List.prod_append]
  change (meshProduct H future*P)*(step H current s*P)ᴴ =
    (((matrixSchedule (signedContact H) (future.flatMap (fun l => forwardStep l.2 l.1)) id).map
      fun l => evolution l.2 l.1).reverse).prod *
    (((matrixSchedule (signedContact H) (inverseStep current s) id).map
      fun l => evolution l.2 l.1).reverse).prod
  rw [future_product,inverse_product _ _ _ herm,Matrix.conjTranspose_mul]
  -- The past cancels when the left endpoint is the full terminal product.
  rw [← Matrix.mul_assoc (meshProduct H future*P) Pᴴ,Matrix.mul_assoc (meshProduct H future) P Pᴴ,
    unit,Matrix.mul_one]


/-- Pad with empty gates so that every suffix uses one common radius
index, even when the number of remaining mesh steps changes. -/
def paddedSuffix (N : ℕ) (current : List (Finset J)) (s : ℝ)
    (future : List (ℝ × List (Finset J))) :=
  let L := meshSuffix current s future
  List.replicate (N-L.length) (0,∅) ++ L

theorem padded_length (N : ℕ) (current : List (Finset J)) (s : ℝ)
    (future : List (ℝ × List (Finset J))) (cap : (meshSuffix current s future).length ≤ N) :
    (paddedSuffix N current s future).length=N := by
  simp only [paddedSuffix,List.length_append,List.length_replicate]
  omega

theorem padded_suffix_exact (H : J → Mat I) (P : Mat I) (N : ℕ)
    (current : List (Finset J)) {s T : ℝ} (future : List (ℝ × List (Finset J)))
    (unit : P*Pᴴ=1) (herm : ∀ j, (H j)ᴴ=H j)
    (hs : 0 ≤ s) (hf : ∀ l ∈ future, 0 ≤ l.1) (hT₀ : 0 ≤ T)
    (hT : duration (meshSuffix current s future) ≤ T) :
    (meshProduct H future*P)*(step H current s*P)ᴴ =
      propagate (matrixSchedule (signedContact H) (paddedSuffix N current s future) id) T := by
  rw [mesh_suffix_exact H P current future unit herm hs hf hT]
  let L := meshSuffix current s future
  have identity (n : ℕ) :
      propagate (matrixSchedule (signedContact H) (List.replicate n (0,∅)++L) id) T =
        propagate (matrixSchedule (signedContact H) L id) T := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ,List.cons_append,matrixSchedule,List.map_cons,propagate,if_pos hT₀,
        sub_zero,evolution,neg_zero,Complex.ofReal_zero,zero_mul,zero_smul,NormedSpace.exp_zero,Matrix.mul_one]
      exact ih
  exact (identity (N-L.length)).symm

theorem suffix_duration (current : List (Finset J)) (s : ℝ)
    (future : List (ℝ × List (Finset J))) :
    duration (meshSuffix current s future)=(current.length:ℝ)*s+(future.map fun l => (l.2.length:ℝ)*l.1).sum := by
  have aux (b : List (Finset J)) (t : ℝ) :
      ((b.map fun q => ((t,signedBlock true q) : ℝ × Finset (Bool × J))).map Prod.fst).sum = b.length*t := by
    rw [List.map_map]
    simp [Function.comp_def,List.map_const,List.sum_replicate,nsmul_eq_mul]
  have h (future : List (ℝ × List (Finset J))) :
      duration (future.flatMap fun l => forwardStep l.2 l.1)=(future.map fun l => (l.2.length:ℝ)*l.1).sum := by
    induction future with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.flatMap_cons,duration,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
      rw [ih]
      congr 1
      simp [forwardStep,List.map_map,Function.comp_def,List.map_const,List.sum_replicate,nsmul_eq_mul]
  simp only [meshSuffix,duration,inverseStep,List.map_append,List.sum_append]
  rw [aux]
  exact congrArg (fun x => (current.length:ℝ)*s+x) (h future)

section Raw
variable [DecidableEq J]

def usedContacts : List (Finset J) → Finset J
  | [] => ∅
  | b::bs => b ∪ usedContacts bs

/-- Contacts occur in exactly one block of an admissible product step. -/
def distinctBlocks : List (Finset J) → Prop
  | [] => True
  | b::bs => Disjoint b (usedContacts bs) ∧ distinctBlocks bs

def preceding (j : J) : List (Finset J) → List (Finset J)
  | [] => []
  | b::bs => if j ∈ b then [] else b::preceding j bs

theorem preceding_length (j : J) (blocks : List (Finset J)) :
    (preceding j blocks).length ≤ blocks.length := by
  induction blocks with
  | nil => exact le_rfl
  | cons b bs ih =>
    by_cases h : j ∈ b <;> simp [preceding,h,ih]

def conjugated (H : J → Mat I) (blocks : List (Finset J)) (t : ℝ) (j : J) :=
  let U := step H (preceding j blocks) t
  U*H j*Uᴴ

/-- Exact product-rule generator, resolved back into individual contacts. -/
theorem dressed_contacts (H : J → Mat I) (blocks : List (Finset J)) (t : ℝ)
    (distinct : distinctBlocks blocks) :
    PacketDefect.dressed (blocks.map fun b => ∑ j ∈ b, H j) t =
      ∑ j ∈ usedContacts blocks, conjugated H blocks t j := by
  induction blocks with
  | nil => simp [PacketDefect.dressed,usedContacts]
  | cons b bs ih =>
    obtain ⟨apart,ht⟩ := distinct
    simp only [List.map_cons,PacketDefect.dressed,usedContacts]
    rw [ih ht,sum_union apart,Matrix.mul_sum,Matrix.sum_mul]
    congr 1
    · refine sum_congr rfl ?_
      intro j hj
      simp [conjugated,preceding,hj,step,PacketDefect.layers]
    · refine sum_congr rfl ?_
      intro j hj
      have out : j ∉ b := fun hb => Finset.disjoint_left.mp apart hb hj
      simp [conjugated,preceding,out,step,PacketDefect.layers,Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable {X R Y : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] [Fintype J] [Fintype Y]

def rawTerms (H : J → Op X R) (blocks : List (Finset J)) (s : ℝ)
    (onsite : X → Op X R) (extra : Y → Op X R) : J ⊕ (X ⊕ Y) → Op X R :=
  Sum.elim (fun j => H j-conjugated H blocks s j) (Sum.elim onsite extra)

/-- Actual generator gap between the physical Hamiltonian and the
partial product formula. The signed clean defect has the same norm as
the overlap estimate, and the perturbations remain individual terms. -/
theorem generator_gap (H : J → Op X R) (blocks : List (Finset J)) (s : ℝ)
    (onsite : X → Op X R) (extra : Y → Op X R)
    (distinct : distinctBlocks blocks) (covers : usedContacts blocks=univ) :
    ((∑ j, H j)+(∑ x, onsite x)+(∑ y, extra y)) -
      PacketDefect.dressed (blocks.map fun b => ∑ j ∈ b, H j) s =
      ∑ z, rawTerms H blocks s onsite extra z := by
  rw [dressed_contacts H blocks s distinct,covers]
  simp only [rawTerms,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_sub_distrib]
  abel

/-- The raw defect budget for the actual partial-step generator, using
the original incidence bound and one on-site perturbation per position. -/
theorem raw_budget (H : J → Op X R) (patch : J → Finset X) (blocks : List (Finset J))
    (onsite : X → Op X R) (extra : Y → Op X R) (p q d : ℕ)
    (plen : blocks.length ≤ p) (size : ∀ j, (patch j).card ≤ q)
    (deg : ∀ x, (univ.filter fun j => x ∈ patch j).card ≤ d)
    (nonempty : ∀ j, (patch j).Nonempty) (herm : ∀ j, (H j)ᴴ=H j)
    (support : ∀ j, H j ∈ algebra R (patch j))
    {s δ h m ε κ : ℝ} (hs : 0 ≤ s) (hδ : s ≤ δ) (hh : 0 ≤ h)
    (strength : ∀ j, ‖H j‖ ≤ h) (physicalSize : (Fintype.card X:ℝ) ≤ m) (he : 0 ≤ ε)
    (disorder : ∀ x, ‖onsite x‖ ≤ ε) (rest : ∑ y, ‖extra y‖ ≤ m*κ) :
    ∑ z, ‖rawTerms H blocks s onsite extra z‖ ≤ m*((2*p*(q*d*h)*(d*h))*δ+ε+κ) := by
  have δ0 := hs.trans hδ
  apply PacketIncidence.raw_with_disorder _ _ _ _ physicalSize he disorder rest
  have r := PacketIncidence.raw_defect H patch (fun j => preceding j blocks) p q d
    (fun j => (preceding_length j blocks).trans plen) size deg nonempty
    (fun j k dis => disjoint_comm dis (support j) (support k)) herm hs hh strength
  have r' : (∑ j, ‖conjugated H blocks s j-H j‖) ≤ _ := r
  simp only [norm_sub_rev (H _) (conjugated H blocks s _)]
  refine r'.trans ?_
  calc
    _ ≤ (2*δ*p*(q*d*h))*(m*(d*h)) := by
      gcongr
    _ = _ := by ring


omit [Fintype J] in
theorem preceding_member (j : J) (blocks : List (Finset J)) (b : Finset J)
    (h : b ∈ preceding j blocks) : b ∈ blocks := by
  induction blocks with
  | nil => simp [preceding] at h
  | cons c cs ih =>
    by_cases h' : j ∈ c
    · simp [preceding,h'] at h
    · simp only [preceding,if_neg h',List.mem_cons] at h ⊢
      exact h.imp_right ih

private theorem step_local (H : J → Op X R) (patch : J → Finset X)
    (blocks : List (Finset J)) (R₀ : Finset X) (A : Op X R)
    (herm : ∀ j, (H j)ᴴ=H j) (support : ∀ j, H j ∈ algebra R (patch j))
    (dis : ∀ b ∈ blocks, (↑b : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (hA : A ∈ algebra R R₀) {s : ℝ} (hs : 0 ≤ s) :
    step H blocks s*A*(step H blocks s)ᴴ ∈ algebra R (siteBall patch R₀ blocks.length) := by
  induction blocks with
  | nil => simpa [step,PacketDefect.layers,siteBall] using hA
  | cons b bs ih =>
    have h := layer_local H b (step H bs s*A*(step H bs s)ᴴ) patch (siteBall patch R₀ bs.length)
      herm support (ih (fun l hl => dis l (List.mem_cons_of_mem _ hl))) (dis b (by simp)) hs
    change layerAction _ _ _ _ ∈ algebra R (siteBall patch (siteBall patch R₀ bs.length) 1) at h
    have e : siteBall patch (siteBall patch R₀ bs.length) 1 = siteBall patch R₀ (bs.length+1) := by
      unfold siteBall
      rw [← Function.iterate_add_apply,add_comm 1]
    rw [e] at h
    simpa only [layerAction,step,PacketDefect.layers,List.map_cons,List.prod_cons,
      Matrix.conjTranspose_mul,Matrix.mul_assoc,List.length_cons] using h

def rawSeed (patch : J → Finset X) (p : ℕ) (extraPatch : Y → Finset X) :
    J ⊕ (X ⊕ Y) → Finset X :=
  Sum.elim (fun j => siteBall patch (patch j) p) (Sum.elim (fun x => {x}) extraPatch)

omit [Fintype Y] in
theorem raw_local (H : J → Op X R) (patch : J → Finset X) (blocks : List (Finset J))
    (onsite : X → Op X R) (extra : Y → Op X R) (extraPatch : Y → Finset X) (p : ℕ)
    (plen : blocks.length ≤ p) (herm : ∀ j, (H j)ᴴ=H j)
    (support : ∀ j, H j ∈ algebra R (patch j))
    (dis : ∀ b ∈ blocks, (↑b : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (hsite : ∀ x, onsite x ∈ algebra R {x})
    (hextra : ∀ y, extra y ∈ algebra R (extraPatch y)) {s : ℝ} (hs : 0 ≤ s)
    (z : J ⊕ (X ⊕ Y)) : rawTerms H blocks s onsite extra z ∈ algebra R (rawSeed patch p extraPatch z) := by
  rcases z with j|(x|y)
  · have one := step_local H patch (preceding j blocks) (patch j) (H j) herm support
      (fun b hb => dis b (preceding_member j blocks b hb)) (support j) hs
    apply (algebra R (siteBall patch (patch j) p)).sub_mem
    · exact mono (site_ball_mono patch (patch j) (Nat.zero_le p)) (support j)
    · exact mono (site_ball_mono patch (patch j) ((preceding_length j blocks).trans plen)) one
  · exact hsite x
  · exact hextra y


omit [Fintype X] [Fintype Y] [DecidableEq J] in
theorem signed_incidence (patch : J → Finset X) (d : ℕ)
    (inc : ∀ x, (univ.filter fun j => x ∈ patch j).card ≤ d) (x : X) :
    (univ.filter fun j : Bool × J => x ∈ patch j.2).card ≤ 2*d := by
  classical
  have e : (univ.filter fun j : Bool × J => x ∈ patch j.2) =
      (univ : Finset Bool) ×ˢ (univ.filter fun j => x ∈ patch j) := by
    ext ⟨flag,j⟩
    simp
  rw [e,Finset.card_product,Finset.card_univ,Fintype.card_bool]
  exact Nat.mul_le_mul_left 2 (inc x)

omit [Fintype X] [DecidableEq X] [Fintype Y] [Fintype J] [DecidableEq J] in
theorem padded_suffix_layers (patch : J → Finset X) (N : ℕ)
    (current : List (Finset J)) {s : ℝ} (future : List (ℝ × List (Finset J)))
    (hs : 0 ≤ s) (hf : ∀ l ∈ future, 0 ≤ l.1)
    (dis₀ : ∀ b ∈ current, (↑b : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (dis₁ : ∀ l ∈ future, ∀ b ∈ l.2, (↑b : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k))) :
    ∀ l ∈ paddedSuffix N current s future, 0 ≤ l.1 ∧
      (↑l.2 : Set (Bool × J)).Pairwise (fun j k => Disjoint (patch j.2) (patch k.2)) := by
  have h (u : Bool) (b : Finset J)
      (dis : (↑b : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k))) :
      (↑(signedBlock u b) : Set (Bool × J)).Pairwise (fun j k => Disjoint (patch j.2) (patch k.2)) := by
    intro j hj k hk ne
    let tag : J ↪ Bool × J := ⟨fun q => (u,q),fun _ _ e => congrArg Prod.snd e⟩
    have mj : j ∈ b.map tag := hj
    have mk : k ∈ b.map tag := hk
    obtain ⟨j₀,hj₀,ej⟩ := Finset.mem_map.mp mj
    obtain ⟨k₀,hk₀,ek⟩ := Finset.mem_map.mp mk
    subst j
    subst k
    exact dis hj₀ hk₀ (fun e => ne (congrArg tag e))
  intro l hl
  rcases List.mem_append.mp hl with pad|real
  · have eq := List.eq_of_mem_replicate pad
    subst l
    simp
  rcases List.mem_append.mp real with inv|fwd
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp inv
    exact ⟨hs,h true b (dis₀ b hb)⟩
  · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp fwd
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact ⟨hf p hp,h false b (dis₁ p hp b (List.mem_reverse.mp hb))⟩


omit [Fintype Y] [Fintype J] [DecidableEq J] in
theorem mesh_product_unitary (H : J → Op X R)
    (future : List (ℝ × List (Finset J))) (herm : ∀ j, (H j)ᴴ=H j) :
    meshProduct H future*(meshProduct H future)ᴴ=1 := by
  induction future with
  | nil => simp [meshProduct]
  | cons l rest ih =>
    have unit : step H l.2 l.1*(step H l.2 l.1)ᴴ=1 := by
      apply mul_eq_one_comm.mp
      apply PacketDefect.layers_unit
      intro A hA
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hA
      simp [Matrix.conjTranspose_sum,herm]
    have eq : meshProduct H (l::rest)=meshProduct H rest*step H l.2 l.1 := by simp [meshProduct]
    rw [eq,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (step H l.2 l.1),unit,Matrix.one_mul,ih]

/-- The physical relative derivative on a partial step, including a mesh
boundary with the new step taken on its right. Both the suffix and its
raw contact generator are constructed from the concrete block product. -/
theorem actual_relative_derivative (H : J → Op X R) (V P : Op X R)
    (C U : ℝ → Op X R) (blocks : List (Finset J)) (future : List (ℝ × List (Finset J)))
    (onsite : X → Op X R) (extra : Y → Op X R) (N : ℕ) {t start T : ℝ}
    (herm : ∀ j, (H j)ᴴ=H j) (distinct : distinctBlocks blocks)
    (covers : usedContacts blocks=univ) (unitV : Vᴴ*V=1) (unitP : P*Pᴴ=1)
    (hs : start ≤ t) (hf : ∀ l ∈ future, 0 ≤ l.1) (hT₀ : 0 ≤ T)
    (hT : duration (meshSuffix blocks (t-start) future) ≤ T)
    (right : (fun u => step H blocks (u-start)*P) =ᶠ[nhdsWithin t (Set.Ici t)] C)
    (atTime : C t=step H blocks (t-start)*P)
    (phys : HasDerivWithinAt U (((-Complex.I) •
      ((∑ j, H j)+(∑ x, onsite x)+(∑ y, extra y)))*U t) (Set.Ici t) t) :
    let F := meshProduct H future*P
    let S := paddedSuffix N blocks (t-start) future
    let B := rawTerms H blocks (t-start) onsite extra
    let W u := Vᴴ*(F*(C u)ᴴ*U u)*V
    HasDerivWithinAt W ((Vᴴ*((-Complex.I) • ∑ y, forwardObservable (signedContact H) S (B y) T)*V)*W t)
      (Set.Ici t) t := by
  dsimp only
  let G := (∑ j, H j)+(∑ x, onsite x)+(∑ y, extra y)
  let K₀ := PacketDefect.dressed (blocks.map fun b => ∑ j ∈ b, H j) (t-start)
  have bh (A : Op X R) (hA : A ∈ blocks.map fun b => ∑ j ∈ b, H j) : Aᴴ=A := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hA
    simp [Matrix.conjTranspose_sum,herm]
  have hk : K₀ᴴ=K₀ := by
    have h (hs : List (Op X R)) (hh : ∀ A ∈ hs, Aᴴ=A) :
        (PacketDefect.dressed hs (t-start))ᴴ=PacketDefect.dressed hs (t-start) := by
      induction hs with
      | nil => simp [PacketDefect.dressed]
      | cons A as ih =>
        simp only [PacketDefect.dressed,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose,hh A List.mem_cons_self,
          ih (fun A ha => hh A (List.mem_cons_of_mem _ ha)),Matrix.mul_assoc]
    exact h _ bh
  have hu := PacketDefect.layers_unit (blocks.map fun b => ∑ j ∈ b, H j) bh (t-start)
  have cu : (C t)ᴴ*C t=1 := by
    apply mul_eq_one_comm.mp
    rw [atTime,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc P Pᴴ,unitP,Matrix.one_mul]
    exact mul_eq_one_comm.mp hu
  have fu : (meshProduct H future*P)ᴴ*(meshProduct H future*P)=1 := by
    apply mul_eq_one_comm.mp
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc P Pᴴ,unitP,Matrix.one_mul]
    exact mesh_product_unitary H future herm
  have e := PacketDefect.layer_derivative _ bh (t-start)
  have shift : HasDerivAt (fun u : ℝ => u-start) 1 t := (hasDerivAt_id t).sub_const start
  have deriv := (e.scomp t shift).mul_const P
  have dc : HasDerivWithinAt C (((-Complex.I) • K₀)*C t) (Set.Ici t) t := by
    rw [atTime,← Matrix.mul_assoc]
    apply HasDerivWithinAt.congr_of_eventuallyEq_of_mem _ right.symm (le_refl t)
    simpa only [one_smul,Function.comp_def] using deriv.hasDerivWithinAt (s := Set.Ici t)
  have suffix := padded_suffix_exact H P N blocks future unitP herm (sub_nonneg.mpr hs) hf hT₀ hT
  rw [← atTime] at suffix
  exact PacketEnergyClosure.relative_right_derivative (signedContact H) _ C U _ V G K₀ _ t T fu cu
    unitV hk (generator_gap H blocks (t-start) onsite extra distinct covers) suffix phys dc
end Raw
end
end MemoryProofs.PacketMeshClosure

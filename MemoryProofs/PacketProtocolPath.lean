import MemoryProofs.PacketMeshClosure

namespace MemoryProofs.PacketProtocolPath
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketHamiltonianVolterra
open scoped Matrix.L2OpNorm BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [DecidableEq I] {J : Type*}
abbrev Mesh (J : Type*) := List (ℝ × List (Finset J))

/-- Synchronously advance all layers of the current product-formula step.
At a switch the new step is used on its right. -/
def meshPath (H : J → Mat I) : Mesh J → ℝ → Mat I
  | [],_ => 1
  | (dt,b)::rest,t =>
    if dt ≤ t then meshPath H rest (t-dt)*step H b dt else step H b t

private theorem step_zero (H : J → Mat I) (b : List (Finset J)) :
    step H b 0=1 := by simp [step,PacketDefect.layers,evolution,Function.comp_def]

omit [Fintype I] [DecidableEq I] in
private theorem block_hermitian (H : J → Mat I) (b : List (Finset J)) (herm : ∀ j, (H j)ᴴ=H j) :
    ∀ A ∈ b.map (fun l => ∑ j ∈ l, H j), Aᴴ=A := by
  intro A hA
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hA
  simp [Matrix.conjTranspose_sum,herm]

private theorem step_unit (H : J → Mat I) (b : List (Finset J)) (herm : ∀ j, (H j)ᴴ=H j) (t : ℝ) :
    step H b t*(step H b t)ᴴ=1 :=
  mul_eq_one_comm.mp (PacketDefect.layers_unit _ (block_hermitian H b herm) t)

theorem meshPath_start (H : J → Mat I) (S : Mesh J)
    (times : ∀ l ∈ S, 0 ≤ l.1) : meshPath H S 0=1 := by
  induction S with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨d,b⟩ := l
    have h := times (d,b) (by simp)
    by_cases z : d≤0
    · have eq : d=0 := le_antisymm z h
      subst d
      simp [meshPath,step_zero,ih (fun l hl => times l (List.mem_cons_of_mem _ hl))]
    · simp [meshPath,z,step_zero]

theorem meshPath_unitary (H : J → Mat I) (S : Mesh J) (herm : ∀ j, (H j)ᴴ=H j) (t : ℝ) :
    meshPath H S t*(meshPath H S t)ᴴ=1 := by
  induction S generalizing t with
  | nil => simp [meshPath]
  | cons l rest ih =>
    obtain ⟨d,b⟩ := l
    by_cases e : d≤t
    · simp only [meshPath,if_pos e]
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (step H b d),step_unit H b herm,
        Matrix.one_mul,ih]
    · simpa [meshPath,e] using step_unit H b herm t

theorem meshPath_continuous (H : J → Mat I) (S : Mesh J)
    (times : ∀ l ∈ S, 0 ≤ l.1) (herm : ∀ j, (H j)ᴴ=H j) :
    Continuous (meshPath H S) := by
  induction S with
  | nil => exact continuous_const
  | cons l rest ih =>
    obtain ⟨d,b⟩ := l
    have hrest := fun l hl => times l (List.mem_cons_of_mem _ hl)
    have cstep : Continuous (step H b) := continuous_iff_continuousAt.mpr (fun t =>
      (PacketDefect.layer_derivative _ (block_hermitian H b herm) t).continuousAt)
    change Continuous (fun t => if d≤t then meshPath H rest (t-d)*step H b d else step H b t)
    apply Continuous.if_le (((ih hrest).comp (continuous_id.sub continuous_const)).mul continuous_const)
      cstep continuous_const continuous_id
    intro t ht
    change d=t at ht
    subst t
    simp [meshPath_start H rest hrest]

private theorem product_cons (H : J → Mat I) (l : ℝ × List (Finset J)) (S : Mesh J) :
    meshProduct H (l::S)=meshProduct H S*step H l.2 l.1 := by simp [meshProduct]

theorem meshProduct_append (H : J → Mat I) (P S : Mesh J) :
    meshProduct H (P++S)=meshProduct H S*meshProduct H P := by
  simp [meshProduct,List.reverse_append]

theorem meshPath_prefix (H : J → Mat I) (P S : Mesh J) (t : ℝ)
    (past : duration P ≤ t) (time : ∀ l ∈ P, 0 ≤ l.1) :
    meshPath H (P++S) t=meshPath H S (t-duration P)*meshProduct H P := by
  induction P generalizing t with
  | nil => simp [duration,meshProduct]
  | cons l P ih =>
    obtain ⟨d,b⟩ := l
    have ht := fun l hl => time l (List.mem_cons_of_mem _ hl)
    have dp : 0 ≤ duration P := List.sum_nonneg (fun a ha => by
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha; exact ht l hl)
    change d+duration P ≤ t at past
    have g : d ≤ t := by linarith
    have p : duration P ≤ t-d := by linarith
    rw [List.cons_append,meshPath,if_pos g,ih _ p ht,product_cons,Matrix.mul_assoc]
    have e : t-d-duration P = t-duration ((d,b)::P) := by
      change t-d-duration P = t-(d+duration P)
      ring
    rw [e]

theorem meshPath_terminal (H : J → Mat I) (S : Mesh J) (times : ∀ l ∈ S, 0 ≤ l.1) :
    meshPath H S (duration S)=meshProduct H S := by
  simpa [meshPath] using meshPath_prefix H S [] (duration S) le_rfl times

/-- Locate a time before the terminal boundary in one half-open actual
mesh step. Zero-length steps are skipped by the recursion. -/
theorem locate (S : Mesh J) {t : ℝ} (ht : 0 ≤ t) (terminal : t < duration S) :
    ∃ (P : Mesh J) (l : ℝ × List (Finset J)) (rest : Mesh J),
      S=P++l::rest ∧ t-duration P ∈ Set.Ico 0 l.1 := by
  induction S generalizing t with
  | nil => simp [duration] at terminal; linarith
  | cons l rest ih =>
    change t < l.1+duration rest at terminal
    by_cases e : l.1 ≤ t
    · obtain ⟨P,m,tail,eq,hP⟩ := ih (t := t-l.1) (sub_nonneg.mpr e) (by linarith)
      refine ⟨l::P,m,tail,by rw [eq,List.cons_append],?_⟩
      change 0 ≤ t-(l.1+duration P) ∧ t-(l.1+duration P)<m.1
      exact ⟨by linarith [hP.1],by linarith [hP.2]⟩
    · exact ⟨[],l,rest,rfl,by simpa [duration] using And.intro ht (lt_of_not_ge e)⟩

/-- At a located step the path agrees on the right with the synchronized
partial product over that step, preceded by the completed circuit. -/
theorem meshPath_right (H : J → Mat I) (P : Mesh J)
    (l : ℝ × List (Finset J)) (rest : Mesh J) {t : ℝ}
    (times : ∀ i ∈ P, 0 ≤ i.1) (loc : t-duration P ∈ Set.Ico 0 l.1) :
    (fun u => step H l.2 (u-duration P)*meshProduct H P)
      =ᶠ[nhdsWithin t (Set.Ici t)] meshPath H (P++l::rest) := by
  have min : t < duration P+l.1 := by linarith [loc.2]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds min)] with u h₁ h₂
  have h₁' : duration P≤u := (sub_nonneg.mp loc.1).trans h₁
  have h₂' : ¬l.1 ≤ u-duration P := not_le.mpr (by
    change u < duration P+l.1 at h₂
    linarith)
  rw [meshPath_prefix H P _ u h₁' times]
  obtain ⟨d,b⟩ := l
  simp only [meshPath,if_neg h₂']

def physicalSchedule (G : (ℝ × List (Finset J)) → Mat I) (S : Mesh J) :=
  S.map fun l => (l.1,G l)

omit [Fintype I] [DecidableEq I] in
theorem physical_generator_at (G : (ℝ × List (Finset J)) → Mat I)
    (P : Mesh J) (l : ℝ × List (Finset J)) (rest : Mesh J) {t : ℝ}
    (times : ∀ i ∈ P, 0 ≤ i.1) (loc : t-duration P ∈ Set.Ico 0 l.1) :
    layerGenerator (physicalSchedule G (P++l::rest)) t=G l := by
  induction P generalizing t with
  | nil =>
    have g : ¬l.1≤t := by
      have h := loc.2
      simp only [duration,List.map_nil,List.sum_nil,sub_zero] at h
      exact not_le.mpr h
    obtain ⟨d,b⟩ := l
    simp only [List.nil_append,physicalSchedule,List.map_cons,layerGenerator,if_neg g]
  | cons a P ih =>
    have htime := fun i hi => times i (List.mem_cons_of_mem _ hi)
    have dp : 0 ≤ duration P := List.sum_nonneg (fun a ha => by
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha; exact htime l hl)
    change 0 ≤ t-(a.1+duration P) ∧ t-(a.1+duration P)<l.1 at loc
    have g : a.1≤t := by linarith [loc.1]
    have pos : t-a.1-duration P ∈ Set.Ico 0 l.1 := ⟨by linarith [loc.1],by linarith [loc.2]⟩
    obtain ⟨d,b⟩ := a
    simp only [List.cons_append,physicalSchedule,List.map_cons,layerGenerator,if_pos g]
    exact ih htime pos


section Phase
variable [Fintype J] [DecidableEq J]

def activeContact (H : J → Mat I) (b : List (Finset J)) (j : J) :=
  if j ∈ usedContacts b then H j else 0

omit [Fintype J] in
private theorem in_used (b : List (Finset J)) {L : Finset J} (hL : L ∈ b) {j : J} (hj : j ∈ L) :
    j ∈ usedContacts b := by
  induction b with
  | nil => simp at hL
  | cons l bs ih =>
    simp only [usedContacts,mem_union]
    rcases List.mem_cons.mp hL with eq|h
    · exact Or.inl (eq ▸ hj)
    · exact Or.inr (ih h)

omit [Fintype I] [DecidableEq I] [Fintype J] in
private theorem ordered_phases (H : J → Mat I) (b b' : List (Finset J))
    (sub : ∀ l ∈ b', l ∈ b) :
    (b'.map (fun l => ∑ j ∈ l, activeContact H b j)) =
      (b'.map (fun l => ∑ j ∈ l, H j)) := by
  apply List.map_congr_left
  intro l hl
  exact sum_congr rfl (fun j hj => if_pos (in_used b (sub l hl) hj))

/-- The physical Hamiltonian of one phase uses exactly the active contacts
of its step and the physical perturbations on the enlarged tensor space. -/
def physicalPhase (H : J → Mat I) (V : Mat I) (l : ℝ × List (Finset J)) :=
  (∑ j, activeContact H l.2 j)+V

def meshGenerator (H : J → Mat I) (b : List (Finset J)) (s : ℝ) :=
  PacketDefect.dressed (b.map fun l => ∑ j ∈ l, H j) s

omit [Fintype J] [DecidableEq J] in
theorem meshGenerator_hermitian (H : J → Mat I) (b : List (Finset J)) (s : ℝ)
    (herm : ∀ j, (H j)ᴴ=H j) :
    (meshGenerator H b s)ᴴ=meshGenerator H b s := by
  have h (hs : List (Mat I)) (hh : ∀ A ∈ hs, Aᴴ=A) :
      (PacketDefect.dressed hs s)ᴴ=PacketDefect.dressed hs s := by
    induction hs with
    | nil => simp [PacketDefect.dressed]
    | cons A as ih =>
      simp only [PacketDefect.dressed,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,hh A List.mem_cons_self,
        ih (fun A ha => hh A (List.mem_cons_of_mem _ ha)),Matrix.mul_assoc]
  exact h _ (block_hermitian H b herm)

omit [Fintype J] [DecidableEq J] in
theorem meshPath_derivative_at (H : J → Mat I) (P : Mesh J)
    (l : ℝ × List (Finset J)) (rest : Mesh J) {t : ℝ}
    (times : ∀ i ∈ P, 0 ≤ i.1) (herm : ∀ j, (H j)ᴴ=H j)
    (loc : t-duration P ∈ Set.Ico 0 l.1) :
    HasDerivWithinAt (meshPath H (P++l::rest))
      (((-Complex.I) • meshGenerator H l.2 (t-duration P))*meshPath H (P++l::rest) t)
      (Set.Ici t) t := by
  have right := meshPath_right H P l rest times loc
  have eq := right.eq_of_nhdsWithin (le_refl t : t ∈ Set.Ici t)
  have e := PacketDefect.layer_derivative _ (block_hermitian H l.2 herm) (t-duration P)
  have shift : HasDerivAt (fun u : ℝ => u-duration P) 1 t := (hasDerivAt_id t).sub_const _
  have d := (e.scomp t shift).mul_const (meshProduct H P)
  rw [← eq,← Matrix.mul_assoc]
  apply HasDerivWithinAt.congr_of_eventuallyEq_of_mem _ right.symm (le_refl t)
  simpa only [step,meshGenerator,one_smul,Function.comp_def] using d.hasDerivWithinAt (s := Set.Ici t)

variable {X R Y : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] [Fintype Y]
open MemoryProofs.PacketSupport

/-- Exact physical generator difference on the current phase, even when
later phases switch to a different active set. Inactive terms have zero
raw cost and do not create an additional reservoir contact. -/
theorem phase_gap (H : J → Op X R) (b : List (Finset J)) (s : ℝ)
    (onsite : X → Op X R) (extra : Y → Op X R) (dis : distinctBlocks b) :
    physicalPhase H ((∑ x, onsite x)+(∑ y, extra y)) (0,b)-meshGenerator H b s =
      ∑ z, rawTerms (activeContact H b) b s onsite extra z := by
  have stepEq (j : J) : step (activeContact H b) (preceding j b) s=step H (preceding j b) s := by
    unfold step
    rw [ordered_phases H b _ (fun l hl => preceding_member j b l hl)]
  have termEq (j : J) :
      conjugated (activeContact H b) b s j=if j ∈ usedContacts b then conjugated H b s j else 0 := by
    unfold conjugated
    rw [stepEq]
    by_cases h : j ∈ usedContacts b <;> simp [activeContact,h]
  unfold meshGenerator physicalPhase
  rw [dressed_contacts _ _ _ dis]
  simp only [rawTerms,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_sub_distrib,termEq,
    ← sum_filter,filter_mem_eq_inter,univ_inter]
  abel


structure Position (S : Mesh J) (t : ℝ) where
  completed : Mesh J
  current : ℝ × List (Finset J)
  later : Mesh J
  split : S=completed++current::later
  inside : t-duration completed ∈ Set.Ico 0 current.1

omit [Fintype J] [DecidableEq J] in
private theorem position (S : Mesh J) (t : ℝ) (ht : t ∈ Set.Ico 0 (duration S)) :
    Nonempty (Position S t) := by
  obtain ⟨p,c,l,e,h⟩ := locate S ht.1 ht.2
  exact ⟨⟨p,c,l,e,h⟩⟩

omit [Fintype J] [DecidableEq J] in
private theorem Position.completed_mem {S : Mesh J} {t : ℝ} (x : Position S t)
    {l : ℝ × List (Finset J)} (hl : l ∈ x.completed) : l ∈ S :=
  Eq.mpr (congrArg (fun old => l ∈ old) x.split) (List.mem_append_left _ hl)

omit [Fintype J] [DecidableEq J] in
private theorem Position.future_mem {S : Mesh J} {t : ℝ} (x : Position S t)
    {l : ℝ × List (Finset J)} (hl : l ∈ x.current::x.later) : l ∈ S :=
  Eq.mpr (congrArg (fun old => l ∈ old) x.split) (List.mem_append_right _ hl)

omit [Fintype J] [DecidableEq J] in
/-- Both suffix bounds are obtained from the actual step counts and
durations, including the inverse of the current elapsed partial step. -/
theorem suffix_caps {S : Mesh J} {t : ℝ} (x : Position S t) (p : ℕ)
    (times : ∀ l ∈ S, 0 ≤ l.1) (blockCap : ∀ l ∈ S, l.2.length ≤ p) :
    duration (meshSuffix x.current.2 (t-duration x.completed) (x.current::x.later)) ≤
      2*(p:ℝ)*duration S ∧
    (meshSuffix x.current.2 (t-duration x.completed) (x.current::x.later)).length ≤
      p*(S.length+1) := by
  let F := x.current::x.later
  have tx (l : ℝ × List (Finset J)) (hl : l ∈ F) := times l (x.future_mem hl)
  have bx (l : ℝ × List (Finset J)) (hl : l ∈ F) := blockCap l (x.future_mem hl)
  have a : duration S = duration x.completed+duration F := by
    exact (congrArg duration x.split).trans (by simp [duration,List.map_append,F])
  have nonnegP : 0 ≤ duration x.completed := List.sum_nonneg (fun a ha => by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
    exact times l (x.completed_mem hl))
  have nonnegRest : 0 ≤ duration x.later := List.sum_nonneg (fun a ha => by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
    exact tx l (List.mem_cons_of_mem _ hl))
  have elap : t-duration x.completed ≤ duration S := by
    have endStep := x.inside.2
    have s : duration F = x.current.1+duration x.later := rfl
    linarith
  have cb := bx x.current List.mem_cons_self
  have len : F.length ≤ S.length := by
    have eq := congrArg List.length x.split
    rw [List.length_append] at eq
    change S.length=x.completed.length+F.length at eq
    omega
  have btime (l : Mesh J) (sub : ∀ r ∈ l, r ∈ F) :
      (l.map (fun r => (r.2.length:ℝ)*r.1)).sum ≤ p*duration l := by
    induction l with
    | nil => simp [duration]
    | cons r l ih =>
      have h := mul_le_mul_of_nonneg_right (show (r.2.length:ℝ)≤p by
        exact_mod_cast bx r (sub r List.mem_cons_self)) (tx r (sub r List.mem_cons_self))
      have hn := ih (fun r hr => sub r (List.mem_cons_of_mem _ hr))
      change (r.2.length:ℝ)*r.1+(List.map _ l).sum ≤ p*(r.1+duration l)
      linarith
  have bcount (l : Mesh J) (sub : ∀ r ∈ l, r ∈ F) :
      (l.flatMap (fun r => forwardStep r.2 r.1)).length ≤ p*l.length := by
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,forwardStep,List.length_map,
        List.length_reverse,Nat.mul_add,Nat.mul_one] at *
      exact (Nat.add_le_add (bx r (sub r List.mem_cons_self)) (ih (fun r hr => sub r
        (List.mem_cons_of_mem _ hr)))).trans_eq (Nat.add_comm ..)
  constructor
  · rw [suffix_duration]
    calc
      _ ≤ p*(t-duration x.completed)+p*duration F :=
        add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast cb) x.inside.1) (btime F fun _ hx => hx)
      _ ≤ p*duration S+p*duration S :=
        add_le_add (mul_le_mul_of_nonneg_left elap (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      _ = _ := by ring
  · simp only [meshSuffix,List.length_append,inverseStep,List.length_map,Nat.mul_add,Nat.mul_one]
    exact (Nat.add_le_add cb ((bcount F fun _ hx => hx).trans (Nat.mul_le_mul_left _ len))).trans_eq (Nat.add_comm ..)


private def atTime (S : Mesh J) (t : ℝ) (ht : t ∈ Set.Ico 0 (duration S)) : Position S t :=
  Classical.choice (position S t ht)

omit [Fintype J] [Fintype Y] in
private theorem raw_adjoint (H : J → Op X R) (b : List (Finset J)) (s : ℝ)
    (onsite : X → Op X R) (extra : Y → Op X R)
    (hH : ∀ j, (H j)ᴴ=H j) (hx : ∀ x, (onsite x)ᴴ=onsite x) (hy : ∀ y, (extra y)ᴴ=extra y)
    (z : J ⊕ (X ⊕ Y)) :
    (rawTerms H b s onsite extra z)ᴴ=rawTerms H b s onsite extra z := by
  rcases z with j|(x|y)
  · simp only [rawTerms,Sum.elim_inl,conjugated,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hH,Matrix.mul_assoc]
  · exact hx x
  · exact hy y

open MemoryProofs.PacketContactGeometry
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Apply the global dressed-flow estimate to the actual chronological
collision mesh. Both propagators, every half-open step, its suffix, and
its instantaneous raw defect are constructed from that one schedule. -/
theorem collision_energy_transfer (H : J → Op X R) (S : Mesh J)
    (onsite : X → Op X R) (extra : Y → Op X R)
    (patch : J → Finset X) (extraPatch : Y → Finset X) (checkPatch : C → Finset X)
    (e : C → (X → R) → ℝ) (V : Op X R) (ψ : EuclideanSpace ℂ (X → R))
    (p q d N seedCap b₀ : ℕ) {θ T h μ m δ ε κ : ℝ}
    (times : ∀ l ∈ S, 0 ≤ l.1) (meshWidth : ∀ l ∈ S, l.1 ≤ δ)
    (blockCap : ∀ l ∈ S, l.2.length ≤ p)
    (partition : ∀ l ∈ S, distinctBlocks l.2)
    (dis : ∀ l ∈ S, ∀ b ∈ l.2, (↑b : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (suffixTime : 2*(p:ℝ)*duration S ≤ T) (suffixSize : p*(S.length+1) ≤ N)
    (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
    (unitV : Vᴴ*V=1) (herm : ∀ j, (H j)ᴴ=H j) (support : ∀ j, H j ∈ algebra R (patch j))
    (hx : ∀ x, (onsite x)ᴴ=onsite x) (hy : ∀ y, (extra y)ᴴ=extra y)
    (size : ∀ j, (patch j).card ≤ q)
    (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d)
    (nonempty : ∀ j, (patch j).Nonempty) (strength : ∀ j, ‖H j‖ ≤ h)
    (localX : ∀ x, onsite x ∈ algebra R {x})
    (localY : ∀ y, extra y ∈ algebra R (extraPatch y))
    (seedSize : ∀ z, (rawSeed patch p extraPatch z).card ≤ seedCap)
    (physSize : (Fintype.card X:ℝ) ≤ m) (he : 0 ≤ ε)
    (disorder : ∀ x, ‖onsite x‖ ≤ ε) (rest : ∑ y, ‖extra y‖ ≤ m*κ)
    (decay : ((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ) < 1)
    (checks : ∀ c, V*Diagonal.realDiag (e c)*Vᴴ ∈ algebra R (checkPatch c))
    (low : ∀ c i, 0 ≤ e c i) (high : ∀ c i, e c i ≤ 1)
    (checkInc : ∀ x, (NativeSpinRates.siteChecks checkPatch x).card ≤ b₀)
    (small : θ*(b₀*(seedCap*(1+(2*d)*q)^N : ℕ)) ≤ 1) :
    let U := propagate (physicalSchedule (physicalPhase H ((∑ x, onsite x)+(∑ y, extra y))) S)
    let T₀ := duration S
    let C₀ := meshProduct H S
    let Wreal := Vᴴ*U T₀*V
    let Wmesh := Vᴴ*C₀*V
    let E := ∑ c, e c
    let c := T*(seedCap*(2*d) : ℕ)*(2*h)*Real.exp ((2*h)*(q*(2*d) : ℕ)*T*Real.exp μ)*Real.exp μ
    let raw := m*((2*p*(q*d*h)*(d*h))*δ+ε+κ)
    let budget := seedCap*(1+2*c)*(1-((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ))⁻¹*raw
    ‖Wrealᴴ*Diagonal.realDiag E*Wreal-Wmeshᴴ*Diagonal.realDiag E*Wmesh‖ ≤ 2*b₀*budget*T₀ ∧
      (∑ i, Real.exp (θ*E i)*‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Wreal ψ) i‖^2) ≤
        Real.exp (3*θ*b₀*budget*T₀)*
          ∑ i, Real.exp (θ*E i)*‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Wmesh ψ) i‖^2 := by
  classical
  dsimp only
  let G := physicalPhase H ((∑ x, onsite x)+(∑ y, extra y))
  let M := physicalSchedule G S
  let U := propagate M
  let T₀ := duration S
  let F := meshProduct H S
  let C₀ := meshPath H S
  let W t := Vᴴ*(F*(C₀ t)ᴴ*U t)*V
  let Hs := signedContact H
  let Ps (j : Bool × J) := patch j.2
  let B (t : ℝ) (z : J ⊕ (X ⊕ Y)) :=
    if ht : t ∈ Set.Ico 0 T₀ then
      let x := atTime S t ht
      rawTerms (activeContact H x.current.2) x.current.2 (t-duration x.completed) onsite extra z
    else 0
  let S₀ (t : ℝ) : {L : List (ℝ × Finset (Bool × J)) // L.length=N} :=
    if ht : t ∈ Set.Ico 0 T₀ then
      let x := atTime S t ht
      ⟨paddedSuffix N x.current.2 (t-duration x.completed) (x.current::x.later),
        padded_length _ _ _ _ ((suffix_caps x p times blockCap).2.trans suffixSize)⟩
    else ⟨List.replicate N (0,∅),by simp⟩
  have Tpos : 0 ≤ T₀ := List.sum_nonneg (fun a ha => by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha; exact times l hl)
  have timeM : ∀ l ∈ M, 0 ≤ l.1 := by
    rintro l hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact times j hj
  have actHerm (b : List (Finset J)) (j : J) : (activeContact H b j)ᴴ=activeContact H b j := by
    unfold activeContact
    split <;> simp [herm]
  have actLocal (b : List (Finset J)) (j : J) : activeContact H b j ∈ algebra R (patch j) := by
    unfold activeContact
    split
    · exact support j
    · exact (algebra R (patch j)).zero_mem
  have actNorm (b : List (Finset J)) (j : J) : ‖activeContact H b j‖ ≤ h := by
    unfold activeContact
    split
    · exact strength j
    · simpa using hh
  have hermM : ∀ l ∈ M, l.2ᴴ=l.2 := by
    rintro l hl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    simp [G,physicalPhase,Matrix.conjTranspose_add,Matrix.conjTranspose_sum,actHerm,hx,hy]
  have cunit (t : ℝ) : C₀ t*(C₀ t)ᴴ=1 := meshPath_unitary H S herm t
  have Fend : C₀ T₀=F := meshPath_terminal H S times
  have funit : F*Fᴴ=1 := Fend ▸ cunit T₀
  have uunit (t : ℝ) : U t*(U t)ᴴ=1 := propagate_unitary _ hermM t
  have Wunit (t : ℝ) : (W t)ᴴ*W t=1 := by
    dsimp only [W]
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ,mul_eq_one_comm.mp unitV,Matrix.one_mul,
      ← Matrix.mul_assoc Fᴴ F,mul_eq_one_comm.mp funit,Matrix.one_mul,
      ← Matrix.mul_assoc (C₀ t) (C₀ t)ᴴ,cunit t,Matrix.one_mul,
      ← Matrix.mul_assoc (U t)ᴴ (U t),mul_eq_one_comm.mp (uunit t),Matrix.one_mul,unitV]
  have Wcont : Continuous W :=
    (continuous_const.mul ((continuous_const.mul
      (ContourIntegrals.adjoint.continuous.comp (meshPath_continuous H S times herm))).mul
      (propagate_continuous _ timeM hermM))).mul continuous_const
  have Wstart : W 0=Vᴴ*F*V := by
    simp [W,C₀,U,meshPath_start H S times,propagate_start M timeM]
  have Wend : W T₀=Vᴴ*U T₀*V := by rw [show W T₀=Vᴴ*(F*(C₀ T₀)ᴴ*U T₀)*V from rfl,Fend,funit,Matrix.one_mul]
  have member (t : ℝ) (ht : t ∈ Set.Ico 0 T₀) :
      let x := atTime S t ht
      x.current ∈ S := by
    let x := atTime S t ht
    exact x.future_mem List.mem_cons_self
  have earlier (t : ℝ) (ht : t ∈ Set.Ico 0 T₀) :
      ∀ l ∈ (atTime S t ht).completed, 0 ≤ l.1 := by
    intro l hl
    apply times l
    exact (atTime S t ht).completed_mem hl
  have dsigned (t : ℝ) (ht : t ∈ Set.Ico 0 T₀) :
      ∀ l ∈ (S₀ t).val, 0 ≤ l.1 ∧
        (↑l.2 : Set (Bool × J)).Pairwise (fun j k => Disjoint (Ps j) (Ps k)) := by
    let x := atTime S t ht
    dsimp only [S₀]
    rw [dif_pos ht]
    refine padded_suffix_layers patch N x.current.2 (x.current::x.later) x.inside.1 ?_
      (dis _ (member t ht)) ?_
    · intro l hl
      exact times l (x.future_mem hl)
    · intro l hl
      exact dis l (x.future_mem hl)
  have flow (t : ℝ) (ht : t ∈ Set.Ico 0 T₀) :
      HasDerivWithinAt W
        ((Vᴴ*((-Complex.I) • ∑ z, forwardObservable Hs (S₀ t).val (B t z) T)*V)*W t) (Set.Ici t) t := by
    let x := atTime S t ht
    let u := t-duration x.completed
    let K₀ := meshGenerator H x.current.2 u
    have pfs : F=meshProduct H (x.current::x.later)*meshProduct H x.completed := by
      exact (congrArg (meshProduct H) x.split).trans (meshProduct_append H x.completed _)
    have cp : C₀ t=step H x.current.2 u*meshProduct H x.completed := by
      have e := (meshPath_right H x.completed x.current x.later (earlier t ht) x.inside).eq_of_nhdsWithin
        (le_refl t : t ∈ Set.Ici t)
      exact (congrArg (fun S' => meshPath H S' t) x.split).trans e.symm
    have punit : meshProduct H x.completed*(meshProduct H x.completed)ᴴ=1 := by
      rw [← meshPath_terminal H x.completed (earlier t ht)]
      exact meshPath_unitary H _ herm _
    have eq : F*(C₀ t)ᴴ=propagate (matrixSchedule Hs (S₀ t).val id) T := by
      rw [pfs,cp]
      simpa only [S₀,dif_pos ht] using padded_suffix_exact H (meshProduct H x.completed) N
        x.current.2 (x.current::x.later) punit herm x.inside.1
        (fun l hl => times l (x.future_mem hl)) hT ((suffix_caps x p times blockCap).1.trans suffixTime)
    have cp' : HasDerivWithinAt C₀ (((-Complex.I) • K₀)*C₀ t) (Set.Ici t) t := by
      rw [show C₀=meshPath H (x.completed++x.current::x.later) from congrArg (meshPath H) x.split]
      exact meshPath_derivative_at H x.completed x.current x.later (earlier t ht) herm x.inside
    have gp : layerGenerator M t=G x.current := by
      rw [show M=physicalSchedule G (x.completed++x.current::x.later) from congrArg (physicalSchedule G) x.split]
      exact physical_generator_at G x.completed x.current x.later (earlier t ht) x.inside
    have up := propagate_derivative M hermM t
    rw [gp] at up
    have gap : G x.current-K₀=∑ z, B t z := by
      simpa only [G,K₀,B,dif_pos ht] using phase_gap H x.current.2 u onsite extra (partition _ (member t ht))
    exact PacketEnergyClosure.relative_right_derivative Hs (S₀ t).val C₀ U F V _ K₀ _ t T
      (mul_eq_one_comm.mp funit) (mul_eq_one_comm.mp (cunit t)) unitV (meshGenerator_hermitian H _ _ herm)
      gap eq up cp'
  have hsHerm (j : Bool × J) : (Hs j)ᴴ=Hs j := by
    unfold Hs signedContact
    split <;> simp [herm]
  have hsSupport (j : Bool × J) : Hs j ∈ algebra R (Ps j) := by
    unfold Hs signedContact
    split
    · exact (algebra R (Ps j)).neg_mem (support j.2)
    · exact support j.2
  have hsNorm (j : Bool × J) : ‖Hs j‖≤h := by
    unfold Hs signedContact
    split <;> simpa only [norm_neg] using strength j.2
  have blocal (t : ℝ) (ht : t ∈ Set.Ico 0 T₀) (z : J ⊕ (X ⊕ Y)) :
      B t z ∈ algebra R (rawSeed patch p extraPatch z) := by
    let x := atTime S t ht
    simpa only [B,dif_pos ht] using raw_local (activeContact H x.current.2) patch x.current.2
      onsite extra extraPatch p (blockCap _ (member t ht)) (actHerm _) (actLocal _)
      (dis _ (member t ht)) localX localY x.inside.1 z
  have badj (t : ℝ) (ht : t ∈ Set.Ico 0 T₀) (z : J ⊕ (X ⊕ Y)) : (B t z)ᴴ=B t z := by
    simpa only [B,dif_pos ht] using raw_adjoint _ _ (t-duration (atTime S t ht).completed)
      onsite extra (actHerm (atTime S t ht).current.2) hx hy z
  have bb (t : ℝ) (ht : t ∈ Set.Ico 0 T₀) :
      ∑ z, ‖B t z‖ ≤ m*((2*p*(q*d*h)*(d*h))*δ+ε+κ) := by
    let x := atTime S t ht
    simp only [B,dif_pos ht]
    exact raw_budget (activeContact H x.current.2) patch x.current.2 onsite extra p q d
      (blockCap _ (member t ht)) size inc nonempty (actHerm _) (actLocal _) x.inside.1
      (x.inside.2.le.trans (meshWidth _ (member t ht))) hh (actNorm _) physSize he disorder rest
  have result := PacketEnergyClosure.dressed_flow_energy_transfer Hs N S₀ B Ps (rawSeed patch p extraPatch)
    q (2*d) seedCap b₀ e checkPatch V W ψ Tpos hθ hT hh hμ unitV Wunit Wcont.continuousOn
    hsHerm hsSupport (fun j => size j.2) (signed_incidence patch d inc) seedSize hsNorm decay
    (fun t ht l hl => (dsigned t ht l hl).1) (fun t ht l hl => (dsigned t ht l hl).2)
    blocal badj bb checks low high checkInc small flow
  dsimp only at result
  simpa only [Wstart,Wend,sub_zero] using result

end Phase
end
end MemoryProofs.PacketProtocolPath

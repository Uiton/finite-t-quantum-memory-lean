import MemoryProofs.PacketLayerBoundary

namespace MemoryProofs.PacketHamiltonianVolterra
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.DrivenContour MemoryProofs.Gibbs
open scoped Matrix.L2OpNorm BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
local instance : NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

/-- Right derivatives represent the generator of the new layer at a switch. -/
structure Flow (H : ℝ → Mat I) where
  U : ℝ → Mat I
  continuous_U : Continuous U
  start : U 0 = 1
  unitary_U : ∀ t, U t * (U t)ᴴ = 1
  equation : ∀ t, HasDerivWithinAt U ((Chip.negI • H t)*U t) (Set.Ici t) t

def layerGenerator (schedule : List (ℝ × Mat I)) (t : ℝ) : Mat I :=
  match schedule with
  | [] => 0
  | (dt,H)::rest => if dt ≤ t then layerGenerator rest (t-dt) else H

/-- The right-hand piece is applied on the left of all elapsed pieces. -/
def propagate (schedule : List (ℝ × Mat I)) (t : ℝ) : Mat I :=
  match schedule with
  | [] => 1
  | (dt,H)::rest =>
      if dt ≤ t then propagate rest (t-dt)*evolution H dt else evolution H t

theorem propagate_start (schedule : List (ℝ × Mat I))
    (times : ∀ l ∈ schedule, 0 ≤ l.1) : propagate schedule 0 = 1 := by
  induction schedule with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨dt,H⟩ := l
    have h := times (dt,H) (by simp)
    by_cases e : dt ≤ 0
    · have : dt=0 := le_antisymm e h
      subst dt
      simp [propagate,ih (fun l hl => times l (List.mem_cons_of_mem _ hl)),evolution]
    · simp [propagate,e,evolution]

theorem propagate_unitary (schedule : List (ℝ × Mat I))
    (herm : ∀ l ∈ schedule, l.2ᴴ=l.2) (t : ℝ) :
    propagate schedule t * (propagate schedule t)ᴴ = 1 := by
  induction schedule generalizing t with
  | nil => simp [propagate]
  | cons l rest ih =>
    obtain ⟨dt,H⟩ := l
    have h := herm (dt,H) (by simp)
    by_cases e : dt ≤ t
    · rw [propagate,if_pos e,Matrix.conjTranspose_mul,Matrix.mul_assoc,
          ← Matrix.mul_assoc (evolution H dt),evolution_unitary H h,Matrix.one_mul]
      exact ih (fun l hl => herm l (List.mem_cons_of_mem _ hl)) _
    · exact (by simpa only [propagate,if_neg e] using evolution_unitary H h t)

theorem propagate_continuous (schedule : List (ℝ × Mat I))
    (times : ∀ l ∈ schedule, 0 ≤ l.1) (herm : ∀ l ∈ schedule, l.2ᴴ=l.2) :
    Continuous (propagate schedule) := by
  induction schedule with
  | nil => exact continuous_const
  | cons l rest ih =>
    obtain ⟨dt,H⟩ := l
    have h := herm (dt,H) (by simp)
    let P := SwapTransport.hold H h
    have ce : Continuous (evolution H) := continuous_iff_continuousAt.mpr (fun t => (P.forward t).continuousAt)
    have cr := ih (fun l hl => times l (List.mem_cons_of_mem _ hl))
      (fun l hl => herm l (List.mem_cons_of_mem _ hl))
    change Continuous (fun t => if dt ≤ t then propagate rest (t-dt)*evolution H dt else evolution H t)
    apply Continuous.if_le ((cr.comp (continuous_id.sub continuous_const)).mul continuous_const) ce continuous_const continuous_id
    intro t ht
    change dt=t at ht
    subst t
    simp only [Function.comp_apply,id_eq,sub_self,propagate_start rest (fun l hl => times l (List.mem_cons_of_mem _ hl)),Matrix.one_mul]

theorem propagate_derivative (schedule : List (ℝ × Mat I))
    (herm : ∀ l ∈ schedule, l.2ᴴ=l.2) (t : ℝ) :
    HasDerivWithinAt (propagate schedule) ((Chip.negI • layerGenerator schedule t)*propagate schedule t) (Set.Ici t) t := by
  induction schedule generalizing t with
  | nil => simpa [propagate,layerGenerator] using (hasDerivWithinAt_const t (Set.Ici t) (1:Mat I))
  | cons l rest ih =>
    obtain ⟨dt,H⟩ := l
    have h := herm (dt,H) (by simp)
    by_cases e : dt ≤ t
    · have shift : HasDerivWithinAt (fun s : ℝ => s-dt) 1 (Set.Ici t) t :=
        ((hasDerivAt_id t).sub_const dt).hasDerivWithinAt
      have deriv := (ih (fun l hl => herm l (List.mem_cons_of_mem _ hl)) (t-dt)).scomp t shift
        (show Set.MapsTo (fun s : ℝ => s-dt) (Set.Ici t) (Set.Ici (t-dt)) from
          fun x hx => show t-dt ≤ x-dt from sub_le_sub_right (show t ≤ x from hx) _)
      rw [one_smul] at deriv
      have hr := deriv.mul_const (evolution H dt)
      simp only [Matrix.mul_assoc] at hr
      simp only [propagate,layerGenerator,if_pos e,Matrix.mul_assoc]
      apply hr.congr_of_eventuallyEq_of_mem _ (le_refl t)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact if_pos (e.trans hx)
    · have hl := ((SwapTransport.hold H h).forward t).hasDerivWithinAt (s := Set.Ici t)
      simp only [propagate,layerGenerator,if_neg e]
      apply hl.congr_of_eventuallyEq_of_mem _ (le_refl t)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge e))] with x hx
      exact if_neg (not_le.mpr hx)

def scheduleFlow (schedule : List (ℝ × Mat I)) (times : ∀ l ∈ schedule, 0 ≤ l.1)
    (herm : ∀ l ∈ schedule, l.2ᴴ=l.2) : Flow (layerGenerator schedule) where
  U := propagate schedule
  continuous_U := propagate_continuous schedule times herm
  start := propagate_start schedule times
  unitary_U := propagate_unitary schedule herm
  equation := propagate_derivative schedule herm

def bracket (A B : Mat I) := A*B-B*A

def heisenberg (U A : Mat I) := Uᴴ*A*U

private theorem heis_norm (U A : Mat I) (h : U*Uᴴ=1) : ‖heisenberg U A‖=‖A‖ := by
  unfold heisenberg
  rw [Sylvester.right_norm h,Sylvester.left_norm (by simpa using h)]

private theorem bracket_bound (A B : Mat I) : ‖bracket A B‖ ≤ 2*‖A‖*‖B‖ := by
  exact (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq (by ring))

omit [Fintype I] [DecidableEq I] in
private theorem skew (H : Mat I) (h : Hᴴ=H) : (Chip.negI • H)ᴴ = -(Chip.negI • H) := by
  have hI : star Chip.negI = -Chip.negI := by simp [Chip.negI,Complex.star_def]
  rw [Matrix.conjTranspose_smul,h,hI,neg_smul]

private theorem adj_deriv {U : ℝ → Mat I} {G : Mat I} {s : ℝ} (sk : Gᴴ = -G)
    (d : HasDerivWithinAt U (G*U s) (Set.Ici s) s) :
    HasDerivWithinAt (fun t => (U t)ᴴ) (-(U s)ᴴ*G) (Set.Ici s) s := by
  have h := ContourIntegrals.adjoint.hasFDerivAt.comp_hasDerivWithinAt s d
  change HasDerivWithinAt (fun t => (U t)ᴴ) ((G*U s)ᴴ) (Set.Ici s) s at h
  simpa only [Matrix.conjTranspose_mul,sk,Matrix.mul_neg,Matrix.neg_mul] using h

private theorem heis_deriv {U : ℝ → Mat I} {G D : Mat I} {s : ℝ} (sk : Gᴴ = -G)
    (d : HasDerivWithinAt U (G*U s) (Set.Ici s) s) (unit : U s*(U s)ᴴ=1)
    (A : Mat I) (far : Commute A (G-D)) :
    HasDerivWithinAt (fun t => heisenberg (U t) A)
       (bracket (heisenberg (U s) A) (heisenberg (U s) D)) (Set.Ici s) s := by
  have der := ((adj_deriv sk d).mul_const A).mul d
  change HasDerivWithinAt (fun t => heisenberg (U t) A) _ (Set.Ici s) s at der
  convert der using 1
  unfold bracket heisenberg
  have iden : A*D-D*A=A*G-G*A := by
    have h := far.eq
    rw [Matrix.mul_sub,Matrix.sub_mul] at h
    calc _ = (A*G-G*A)-((A*G-A*D)-(G*A-D*A)) := by abel
         _ = _ := by rw [h,sub_self,sub_zero]
  calc
    _ = (U s)ᴴ*(A*(U s*(U s)ᴴ)*D-D*(U s*(U s)ᴴ)*A)*U s := by noncomm_ring
    _ = _ := by rw [unit,Matrix.mul_one,Matrix.mul_one,iden]; noncomm_ring

private theorem relative_deriv {U V : ℝ → Mat I} {G F : Mat I} {s : ℝ}
    (sk : Gᴴ= -G) (dU : HasDerivWithinAt U (G*U s) (Set.Ici s) s)
    (dV : HasDerivWithinAt V (F*V s) (Set.Ici s) s) (unit : U s*(U s)ᴴ=1) :
    HasDerivWithinAt (fun t => (U t)ᴴ*V t)
     (-(heisenberg (U s) (G-F))*((U s)ᴴ*V s)) (Set.Ici s) s := by
  convert (adj_deriv sk dU).mul dV using 1
  unfold heisenberg
  calc
    _ = -((U s)ᴴ*(G-F)*(U s*(U s)ᴴ)*V s) := by noncomm_ring
    _ = _ := by rw [unit,Matrix.mul_one]; noncomm_ring

private theorem moving_adjoint_deriv {W : ℝ → Mat I} {N : Mat I} {t : ℝ} (sk : Nᴴ = -N)
    (d : HasDerivWithinAt W (-N*W t) (Set.Ici t) t) :
    HasDerivWithinAt (fun s => (W s)ᴴ) ((W t)ᴴ*N) (Set.Ici t) t := by
  have h := adj_deriv (G := -N) (by rw [Matrix.conjTranspose_neg,sk]) d
  simpa only [Matrix.mul_neg,Matrix.neg_mul,neg_neg] using h

private theorem dressed_deriv {Y W : ℝ → Mat I} {N : Mat I} {s : ℝ} (B : Mat I) (sk : Nᴴ = -N)
    (dY : HasDerivWithinAt Y (bracket (Y s) N) (Set.Ici s) s)
    (dW : HasDerivWithinAt W (-N*W s) (Set.Ici s) s) :
    HasDerivWithinAt (fun t => (W t)ᴴ*bracket (Y t) B*W t)
      ((W s)ᴴ*bracket (Y s) (bracket N B)*W s) (Set.Ici s) s := by
  have dc := (dY.mul_const B).sub (dY.const_mul B)
  change HasDerivWithinAt (fun t => bracket (Y t) B) (bracket (bracket (Y s) N) B) (Set.Ici s) s at dc
  convert (((moving_adjoint_deriv sk dW).mul dc).mul dW) using 1
  unfold bracket
  noncomm_ring

private theorem norm_le_primitive {F F' : ℝ → Mat I} {g : ℝ → ℝ} (hF : Continuous F)
    (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t)
    (der : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt F (F' s) (Set.Ici s) s)
    (cap : ∀ s ∈ Set.Ico 0 t, ‖F' s‖ ≤ g s) :
    ‖F t‖ ≤ ‖F 0‖ + ∫ s in (0:ℝ)..t, g s := by
  let B (x : ℝ) := ‖F 0‖ + ∫ s in (0:ℝ)..x, g s
  have dB (s : ℝ) : HasDerivAt B (g s) s :=
    (intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable ..) hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hF.continuousOn der
    (by simp [B]) dB cap ⟨ht,le_rfl⟩

/-- Remove the terms incident on the test operator in a second propagator.
In its relative frame the homogeneous commutator cancels exactly. -/
theorem local_commutator_inequality
    {H Z : ℝ → Mat I} (P : Flow H) (Q : Flow Z)
    (hH : ∀ s, (H s)ᴴ=H s) (hZ : ∀ s, (Z s)ᴴ=Z s)
    (A B : Mat I) (far : ∀ s, Commute A (Z s))
    (g : ℝ → ℝ) (cg : Continuous g)
    (source : ∀ s, ‖bracket (heisenberg (P.U s) ((Chip.negI • H s)-(Chip.negI • Z s))) B‖ ≤ g s)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖bracket (heisenberg (P.U t) A) B‖ ≤
      ‖bracket A B‖ + (2*‖A‖)*(∫ s in (0:ℝ)..t, g s) := by
  let W s := (P.U s)ᴴ*Q.U s
  let Y s := heisenberg (P.U s) A
  let N s := heisenberg (P.U s) ((Chip.negI • H s)-(Chip.negI • Z s))
  let F s := heisenberg (W s) (bracket (Y s) B)
  let D s := heisenberg (W s) (bracket (Y s) (bracket (N s) B))
  have uw (s : ℝ) : W s*(W s)ᴴ=1 := by
    simp only [W,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q.U s),Q.unitary_U,Matrix.one_mul,mul_eq_one_comm.mp (P.unitary_U s)]
  have cu := P.continuous_U
  have adj : Continuous (fun x : Mat I => xᴴ) := ContourIntegrals.adjoint.continuous
  have cw : Continuous W := (adj.comp cu).mul Q.continuous_U
  have cy : Continuous Y := ((adj.comp cu).mul continuous_const).mul cu
  have cf : Continuous F := ((adj.comp cw).mul ((cy.mul continuous_const).sub (continuous_const.mul cy))).mul cw
  have derivative (s : ℝ) : HasDerivWithinAt F (D s) (Set.Ici s) s := by
    have nsk : (N s)ᴴ = -N s := by
      simp only [N,heisenberg,Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose,skew _ (hH s),skew _ (hZ s)]
      noncomm_ring
    have far' : Commute A ((Chip.negI • H s) - ((Chip.negI • H s)-(Chip.negI • Z s))) := by
      rw [sub_sub_cancel]
      exact (far s).smul_right _
    exact dressed_deriv B nsk (heis_deriv (skew _ (hH s)) (P.equation s) (P.unitary_U s) A far')
      (relative_deriv (skew _ (hH s)) (P.equation s) (Q.equation s) (P.unitary_U s))
  have cap (s : ℝ) : ‖D s‖ ≤ (2*‖A‖)*g s := by
    rw [show ‖D s‖=‖bracket (Y s) (bracket (N s) B)‖ from heis_norm _ _ (uw s)]
    refine (bracket_bound ..).trans ?_
    rw [show ‖Y s‖=‖A‖ from heis_norm _ _ (P.unitary_U s)]
    exact mul_le_mul_of_nonneg_left (source s) (by positivity)
  have h := norm_le_primitive cf (continuous_const.mul cg) ht (fun s _ => derivative s) (fun s _ => cap s)
  rw [intervalIntegral.integral_const_mul] at h
  have zero : F 0=bracket A B := by simp [F,Y,W,heisenberg,P.start,Q.start]
  rw [zero] at h
  exact (heis_norm _ _ (uw t)) ▸ h

section Layers
variable {J : Type*} [DecidableEq J]

def activeAt (schedule : List (ℝ × Finset J)) (s : ℝ) : Finset J :=
  match schedule with
  | [] => ∅
  | (dt,L)::rest => if dt ≤ s then activeAt rest (s-dt) else L

def matrixSchedule (H : J → Mat I) (schedule : List (ℝ × Finset J)) (select : Finset J → Finset J) :
    List (ℝ × Mat I) :=
  schedule.map fun l => (l.1, ∑ j ∈ select l.2, H j)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
private theorem generator_eq (H : J → Mat I) (schedule : List (ℝ × Finset J))
    (select : Finset J → Finset J) (empty : select ∅ = ∅) (s : ℝ) :
    layerGenerator (matrixSchedule H schedule select) s = ∑ j ∈ select (activeAt schedule s), H j := by
  induction schedule generalizing s with
  | nil => simp [matrixSchedule,layerGenerator,activeAt,empty]
  | cons l rest ih =>
    obtain ⟨dt,L⟩ := l
    by_cases h : dt ≤ s
    · simpa [matrixSchedule,layerGenerator,activeAt,h] using ih (s-dt)
    · simp [matrixSchedule,layerGenerator,activeAt,h]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
private theorem scheduleTime (H : J → Mat I) (S : List (ℝ × Finset J)) (select : Finset J → Finset J)
    (time : ∀ l ∈ S, 0 ≤ l.1) : ∀ l ∈ matrixSchedule H S select, 0 ≤ l.1 := by
  intro _ h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
  exact time l hl

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
private theorem scheduleHerm (H : J → Mat I) (S : List (ℝ × Finset J)) (select : Finset J → Finset J)
    (herm : ∀ j, (H j)ᴴ=H j) : ∀ l ∈ matrixSchedule H S select, l.2ᴴ=l.2 := by
  intro _ h
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
  simp [Matrix.conjTranspose_sum,herm]

def commutatorProfile (H : J → Mat I) (S : List (ℝ × Finset J)) (B : Mat I) (i : J) (t : ℝ) :=
  ‖bracket (heisenberg (propagate (matrixSchedule H S id) t) (H i)) B‖

omit [DecidableEq J] in
theorem profile_continuous (H : J → Mat I) (S : List (ℝ × Finset J)) (B : Mat I) (i : J)
    (time : ∀ l ∈ S, 0 ≤ l.1) (herm : ∀ j, (H j)ᴴ=H j) :
    Continuous (commutatorProfile H S B i) := by
  let U := propagate (matrixSchedule H S id)
  have cu : Continuous U := propagate_continuous _ (scheduleTime H S id time) (scheduleHerm H S id herm)
  have heis : Continuous (fun t => heisenberg (U t) (H i)) :=
    ((ContourIntegrals.adjoint.continuous.comp cu).mul continuous_const).mul cu
  exact ((heis.mul continuous_const).sub (continuous_const.mul heis)).norm

/-- The local Volterra inequality for the actual product of collision
exponentials, with any active set in each layer and at any partial time. -/
theorem scheduled_volterra (H : J → Mat I) (S : List (ℝ × Finset J)) (B : Mat I)
    (adj : J → Finset J) (time : ∀ l ∈ S, 0 ≤ l.1) (herm : ∀ j, (H j)ᴴ=H j)
    (remote : ∀ i j, j ∉ adj i → Commute (H i) (H j))
    {h : ℝ} (nh : ∀ j, ‖H j‖ ≤ h) (i : J) {t : ℝ} (ht : 0 ≤ t) :
    commutatorProfile H S B i t ≤ ‖bracket (H i) B‖ +
      (2*h)*(∫ s in (0:ℝ)..t, PacketBoundaryPaths.advance adj (fun j => commutatorProfile H S B j s) i) := by
  let P := scheduleFlow (matrixSchedule H S id) (scheduleTime H S id time) (scheduleHerm H S id herm)
  let select (L : Finset J) := L \ adj i
  let Q := scheduleFlow (matrixSchedule H S select)
    (scheduleTime H S select time) (scheduleHerm H S select herm)
  let g (s : ℝ) := PacketBoundaryPaths.advance adj (fun j => commutatorProfile H S B j s) i
  have cg : Continuous g := continuous_finset_sum _ (fun j _ => profile_continuous H S B j time herm)
  have hermP (s : ℝ) : (layerGenerator (matrixSchedule H S id) s)ᴴ =
      layerGenerator (matrixSchedule H S id) s := by
    rw [generator_eq H S id rfl]
    simp [Matrix.conjTranspose_sum,herm]
  have hermQ (s : ℝ) : (layerGenerator (matrixSchedule H S select) s)ᴴ =
      layerGenerator (matrixSchedule H S select) s := by
    rw [generator_eq H S select (by simp [select])]
    simp [Matrix.conjTranspose_sum,herm]
  have far (s : ℝ) : Commute (H i) (layerGenerator (matrixSchedule H S select) s) := by
    rw [generator_eq H S select (by simp [select])]
    exact Commute.sum_right _ _ _ (fun j hj => remote i j (mem_sdiff.mp hj).2)
  have source (s : ℝ) : ‖bracket (heisenberg (P.U s)
      ((Chip.negI • layerGenerator (matrixSchedule H S id) s) -
       (Chip.negI • layerGenerator (matrixSchedule H S select) s))) B‖ ≤ g s := by
    rw [←smul_sub,generator_eq H S id rfl,generator_eq H S select (by simp [select])]
    let L := activeAt S s
    let near := L.filter fun j => j ∈ adj i
    have near_id : L \ near = select L := by
      ext j
      by_cases hm : j ∈ L <;> by_cases hn : j ∈ adj i <;> simp [near,select,hm,hn]
    have eq : (∑ j ∈ L, H j) - (∑ j ∈ select L, H j) = ∑ j ∈ near, H j := by
      rw [sub_eq_iff_eq_add,add_comm,←near_id]
      exact (sum_sdiff (filter_subset _ _)).symm
    change ‖bracket (heisenberg (P.U s) (Chip.negI • ((∑ j ∈ L, H j) - (∑ j ∈ select L, H j)))) B‖ ≤ _
    rw [eq]
    simp only [heisenberg,bracket,Matrix.mul_smul,Matrix.smul_mul,←smul_sub,norm_smul,
      Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
    have phase : ‖Chip.negI‖ = 1 := by simp [Chip.negI]
    rw [phase,one_mul]
    refine (norm_sum_le ..).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.mp hj).2) (fun j _ _ => norm_nonneg _)
  have h₀ := local_commutator_inequality P Q hermP hermQ (H i) B far g cg source ht
  refine h₀.trans (add_le_add_left ?_ _)
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nh i) (by norm_num))
  exact intervalIntegral.integral_nonneg ht (fun s _ => sum_nonneg fun j _ => norm_nonneg _)

end Layers

section Patch
variable {J X K : Type*} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [Fintype K] [DecidableEq K]

def overlapGraph (patch : J → Finset X) (i : J) : Finset J :=
  univ.filter fun j => ¬Disjoint (patch i) (patch j)

omit [Fintype J] [DecidableEq J] in
theorem profile_cap (H : J → PacketSupport.Op X K) (S : List (ℝ × Finset J))
    (B : PacketSupport.Op X K) (herm : ∀ i, (H i)ᴴ=H i) {h : ℝ} (nh : ∀ i, ‖H i‖ ≤ h)
    (i : J) (t : ℝ) : commutatorProfile H S B i t ≤ 2*h*‖B‖ := by
  unfold commutatorProfile
  refine (bracket_bound ..).trans ?_
  rw [heis_norm _ _ (propagate_unitary _ (scheduleHerm H S id herm) t)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nh i) (by norm_num)) (norm_nonneg _)

/-- A disjoint support cancels exactly in the initial commutator and in the
time-dependent background generator. This applies also to restricted layers,
which use the same contact list and a smaller active set. -/
theorem supported_volterra (H : J → PacketSupport.Op X K) (S : List (ℝ × Finset J))
    (B : PacketSupport.Op X K) (patch : J → Finset X)
    (time : ∀ l ∈ S, 0 ≤ l.1) (herm : ∀ i, (H i)ᴴ=H i)
    (supported : ∀ i, H i ∈ PacketSupport.algebra K (patch i))
    {h : ℝ} (nh : ∀ i, ‖H i‖ ≤ h) (i : J) {t : ℝ} (ht : 0 ≤ t) :
    commutatorProfile H S B i t ≤ ‖bracket (H i) B‖ +
      (2*h)*(∫ s in (0:ℝ)..t, PacketBoundaryPaths.advance (overlapGraph patch)
        (fun j => commutatorProfile H S B j s) i) := by
  apply scheduled_volterra H S B (overlapGraph patch) time herm _ nh i ht
  intro j k hk
  have dis : Disjoint (patch j) (patch k) := by
    by_contra hc
    exact hk (mem_filter.mpr ⟨mem_univ _,hc⟩)
  exact PacketSupport.disjoint_comm dis (supported j) (supported k)

omit [Fintype J] [DecidableEq J] in
/-- The Heisenberg profile is the omitted-term commutator along the forward
trajectory used in the truncation estimate. -/
theorem profile_forward (H : J → PacketSupport.Op X K) (S : List (ℝ × Finset J))
    (B : PacketSupport.Op X K) (herm : ∀ i, (H i)ᴴ=H i) (i : J) (t : ℝ) :
    let U := propagate (matrixSchedule H S id) t
    commutatorProfile H S B i t = ‖bracket (U*B*Uᴴ) (H i)‖ := by
  dsimp only
  let U := propagate (matrixSchedule H S id) t
  have hu : U*Uᴴ=1 := propagate_unitary _ (scheduleHerm H S id herm) t
  have hb : Uᴴ*U=1 := mul_eq_one_comm.mp hu
  have pull :
      heisenberg Uᴴ (bracket (heisenberg U (H i)) B) = -bracket (U*B*Uᴴ) (H i) := by
    simp only [heisenberg,bracket,Matrix.conjTranspose_conjTranspose]
    calc
      _ = (U*Uᴴ)*H i*(U*B*Uᴴ)-(U*B*Uᴴ)*H i*(U*Uᴴ) := by noncomm_ring
      _ = _ := by rw [hu,Matrix.one_mul,Matrix.mul_one,neg_sub]
  have eq := heis_norm Uᴴ (bracket (heisenberg U (H i)) B) (by simpa using hb)
  rw [pull,norm_neg] at eq
  exact eq.symm

/-- The whole layer tail now takes the physical Hamiltonian schedule and
graph data. It needs no supplied scalar commutator recurrence. -/
theorem integrated_supported_boundary (H : J → PacketSupport.Op X K) (S : List (ℝ × Finset J))
    (B : PacketSupport.Op X K) (patch : J → Finset X) (bpatch : Finset X)
    (time : ∀ l ∈ S, 0 ≤ l.1) (herm : ∀ i, (H i)ᴴ=H i)
    (supported : ∀ i, H i ∈ PacketSupport.algebra K (patch i))
    (bLocal : B ∈ PacketSupport.algebra K bpatch)
    (ends : Finset J) {T h d μ : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) (hd : 0 ≤ d) (hμ : 0 ≤ μ)
    (nh : ∀ i, ‖H i‖ ≤ h) (degree : ∀ i, ((overlapGraph patch i).card : ℝ) ≤ d)
    (r : ℕ) (distance : ∀ i ∈ ends, ∀ k < r,
      ¬PacketBoundaryPaths.reaches (overlapGraph patch) (fun j => ¬Disjoint (patch j) bpatch) k i) :
    (∫ t in (0:ℝ)..T, ∑ i ∈ ends, commutatorProfile H S B i t) ≤
      T*((∑ j, ‖bracket (H j) B‖)*Real.exp (-μ*(r:ℝ))*Real.exp ((2*h)*d*T*Real.exp μ)) := by
  let adj := overlapGraph patch
  let hit j := ¬Disjoint (patch j) bpatch
  let seed j := ‖bracket (H j) B‖
  have incoming (j : J) : ((univ.filter fun i => j ∈ adj i).card : ℝ) ≤ d := by
    have e : (univ.filter fun i => j ∈ adj i) = adj j := by
      ext i
      simp only [mem_filter,mem_univ,true_and,adj,overlapGraph,disjoint_comm]
    rw [e]
    exact degree j
  have seedSupport (i : J) (hi : ¬hit i) : seed i=0 := by
    have comm := PacketSupport.disjoint_comm (not_not.mp hi) (supported i) bLocal
    simp [seed,bracket,comm.eq]
  exact PacketLayerBoundary.layer_integral adj hit seed (commutatorProfile H S B) ends
    hT (mul_nonneg (by norm_num) hh) hd (mul_nonneg (mul_nonneg (by norm_num) hh) (norm_nonneg _)) hμ
    degree incoming seedSupport (fun _ => norm_nonneg _) (fun i => profile_continuous H S B i time herm)
    (fun i t _ => profile_cap H S B herm nh i t)
    (fun i t ht => supported_volterra H S B patch time herm supported nh i ht.1) r distance

end Patch

section Comparison
open MemoryProofs.PacketSupport
set_option maxHeartbeats 1200000

/-- Duhamel's estimate for observables under two actual schedules. The
integrand sees the modified trajectory, so the omitted terms can all be
estimated in one overlap-graph evolution. -/
theorem compare_flows {H Z : ℝ → Mat I} (P : Flow H) (Q : Flow Z)
    (hH : ∀ s, (H s)ᴴ=H s) (hZ : ∀ s, (Z s)ᴴ=Z s)
    (B : Mat I) (g : ℝ → ℝ) (cg : Continuous g)
    (source : ∀ s, ‖bracket (Q.U s*B*(Q.U s)ᴴ) ((Chip.negI • H s)-(Chip.negI • Z s))‖ ≤ g s)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖P.U t*B*(P.U t)ᴴ-Q.U t*B*(Q.U t)ᴴ‖ ≤ ∫ s in (0:ℝ)..t, g s := by
  let F s := heisenberg (P.U s) (Q.U s*B*(Q.U s)ᴴ)
  let D s := heisenberg (P.U s) (bracket (Q.U s*B*(Q.U s)ᴴ) ((Chip.negI • H s)-(Chip.negI • Z s)))
  have ca : Continuous (fun X : Mat I => Xᴴ) := ContourIntegrals.adjoint.continuous
  have cf : Continuous F :=
    ((ca.comp P.continuous_U).mul ((Q.continuous_U.mul continuous_const).mul (ca.comp Q.continuous_U))).mul P.continuous_U
  have der (s : ℝ) : HasDerivWithinAt F (D s) (Set.Ici s) s := by
    have p := adj_deriv (skew _ (hH s)) (P.equation s)
    have q := adj_deriv (skew _ (hZ s)) (Q.equation s)
    have h := (p.mul (((Q.equation s).mul_const B).mul q)).mul (P.equation s)
    convert h using 1
    unfold D heisenberg bracket
    generalize (Chip.negI • H s) = G
    generalize (Chip.negI • Z s) = K
    noncomm_ring
  have cap (s : ℝ) : ‖D s‖ ≤ g s := by
    exact (le_of_eq (heis_norm _ _ (P.unitary_U s))).trans (source s)
  have ub := norm_le_primitive (cf.sub continuous_const) cg ht
    (fun s _ => (der s).sub_const B) (fun s _ => cap s)
  change ‖F t-B‖ ≤ ‖F 0-B‖ + _ at ub
  have zero : F 0=B := by simp [F,heisenberg,P.start,Q.start]
  rw [zero,sub_self,norm_zero,zero_add] at ub
  have unit : (P.U t)ᴴ*P.U t=1 := mul_eq_one_comm.mp (P.unitary_U t)
  have transported :
      heisenberg (P.U t) (Q.U t*B*(Q.U t)ᴴ-P.U t*B*(P.U t)ᴴ)=F t-B := by
    unfold F heisenberg
    simp only [Matrix.mul_sub,Matrix.sub_mul]
    congr 1
    calc _ = ((P.U t)ᴴ*P.U t)*B*((P.U t)ᴴ*P.U t) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [unit,Matrix.one_mul,Matrix.mul_one]
  have normEq := heis_norm (P.U t) (Q.U t*B*(Q.U t)ᴴ-P.U t*B*(P.U t)ᴴ) (P.unitary_U t)
  rw [transported] at normEq
  rw [norm_sub_rev]
  exact normEq ▸ ub

variable {J X K : Type*} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [Fintype K] [DecidableEq K]

def cutSchedule (S : List (ℝ × Finset J)) (keep : Finset J) : List (ℝ × Finset J) :=
  S.map fun l => (l.1,l.2 ∩ keep)

omit [Fintype J] in
theorem cut_schedule_times (S : List (ℝ × Finset J)) (keep : Finset J)
    (time : ∀ l ∈ S, 0 ≤ l.1) : ∀ l ∈ cutSchedule S keep, 0 ≤ l.1 := by
  intro _ hl
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  exact time p hp

omit [Fintype J] in
theorem cut_active (S : List (ℝ × Finset J)) (keep : Finset J) (s : ℝ) :
    activeAt (cutSchedule S keep) s = activeAt S s ∩ keep := by
  induction S generalizing s with
  | nil => simp [cutSchedule,activeAt]
  | cons p ps ih =>
    obtain ⟨d,l⟩ := p
    by_cases h : d ≤ s
    · simpa [cutSchedule,activeAt,h] using ih (s-d)
    · simp [cutSchedule,activeAt,h]

def forwardObservable (H : J → Op X K) (S : List (ℝ × Finset J)) (B : Op X K) (t : ℝ) : Op X K :=
  let U := propagate (matrixSchedule H S id) t
  U*B*Uᴴ

/-- Time-integrated boundary commutators control the norm of the actual
spatial cut. The active sets may change at every layer. -/
theorem schedule_truncation_integral (H : J → Op X K) (S : List (ℝ × Finset J)) (B : Op X K)
    (keep : Finset J) (time : ∀ l ∈ S, 0 ≤ l.1) (herm : ∀ j, (H j)ᴴ=H j)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖forwardObservable H S B t - forwardObservable H (cutSchedule S keep) B t‖ ≤
      ∫ s in (0:ℝ)..t, ∑ j ∈ keepᶜ, commutatorProfile H (cutSchedule S keep) B j s := by
  let R := cutSchedule S keep
  have timeR := cut_schedule_times S keep time
  let P := scheduleFlow (matrixSchedule H S id) (scheduleTime H S id time) (scheduleHerm H S id herm)
  let Q := scheduleFlow (matrixSchedule H R id) (scheduleTime H R id timeR) (scheduleHerm H R id herm)
  have genHerm (S' : List (ℝ × Finset J)) (s : ℝ) :
      (layerGenerator (matrixSchedule H S' id) s)ᴴ=layerGenerator (matrixSchedule H S' id) s := by
    rw [generator_eq H S' id rfl]
    simp [Matrix.conjTranspose_sum,herm]
  apply compare_flows P Q (genHerm S) (genHerm R) B _ (continuous_finset_sum _ (fun j _ =>
    profile_continuous H R B j timeR herm)) _ ht
  intro s
  rw [← smul_sub,generator_eq H S id rfl,generator_eq H R id rfl]
  dsimp only [R,id_eq]
  rw [cut_active]
  let L := activeAt S s
  have setEq : L \ (L ∩ keep) = L \ keep := by
    ext j
    by_cases h : j ∈ L <;> simp [h]
  have sub : (∑ j ∈ L, H j) - (∑ j ∈ L ∩ keep, H j) = ∑ j ∈ L \ keep, H j := by
    rw [sub_eq_iff_eq_add,←setEq]
    exact (sum_sdiff (inter_subset_left (s₁ := L) (s₂ := keep))).symm
  change ‖bracket (Q.U s*B*(Q.U s)ᴴ) (Chip.negI • ((∑ j ∈ L, H j)-(∑ j ∈ L ∩ keep, H j)))‖ ≤ _
  rw [sub]
  simp only [bracket,Matrix.mul_smul,Matrix.smul_mul,←smul_sub,norm_smul,Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
  have phase : ‖Chip.negI‖ = 1 := by simp [Chip.negI]
  rw [phase,one_mul]
  refine (norm_sum_le ..).trans ?_
  apply (sum_le_sum (fun j _ => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_compl.mpr (mem_sdiff.mp hj).2) (fun _ _ _ => norm_nonneg _))
  exact (profile_forward H R B herm j s).symm.le

end Comparison

end
end MemoryProofs.PacketHamiltonianVolterra

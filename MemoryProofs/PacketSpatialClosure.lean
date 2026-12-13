import MemoryProofs.PacketContactGeometry

namespace MemoryProofs.PacketSpatialClosure
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PacketSupport MemoryProofs.PacketContactGeometry MemoryProofs.PacketHamiltonianVolterra
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 1500000

variable {J X K : Type*} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

def within (patch : J → Finset X) (R : Finset X) : Finset J := univ.filter fun j => patch j ⊆ R

omit [Fintype X] in
theorem within_compl (patch : J → Finset X) (seed : Finset X) (r : ℕ) :
    (within patch (siteBall patch seed r))ᶜ = omitted patch seed r := by
  ext i
  simp [within,omitted]

/-- Spatial cut of the actual layer exponentials. The integrated boundary
bound is evaluated along the cut evolution itself. -/
theorem norm_cut (H : J → Op X K) (S : List (ℝ × Finset J)) (B : Op X K)
    (patch : J → Finset X) (seed : Finset X) (r : ℕ) (s d : ℕ)
    (time : ∀ l ∈ S, 0 ≤ l.1) (herm : ∀ j, (H j)ᴴ=H j)
    (supported : ∀ j, H j ∈ algebra K (patch j)) (localB : B ∈ algebra K seed)
    (size : ∀ j, (patch j).card ≤ s)
    (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d)
    {T h μ : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ) (nh : ∀ i, ‖H i‖ ≤ h) :
    let R := siteBall patch seed r
    ‖forwardObservable H S B T - forwardObservable H (cutSchedule S (within patch R)) B T‖ ≤
      T*((((seed.card*d : ℕ):ℝ)*(2*h*‖B‖))*Real.exp (-μ*(r:ℝ))*
        Real.exp ((2*h)*(s*d : ℕ)*T*Real.exp μ)) := by
  dsimp only
  let keep := within patch (siteBall patch seed r)
  have step := schedule_truncation_integral H S B keep time herm hT
  rw [within_compl] at step
  have b := integrated_ball_boundary H (cutSchedule S keep) B patch seed
    (cut_schedule_times S keep time) herm supported localB s d r size inc hT hh hμ nh
  have mass := seed_mass H B patch seed supported localB d inc hh nh
  refine step.trans (b.trans ?_)
  gcongr

def layerAction (H : J → Op X K) (L : Finset J) (B : Op X K) (t : ℝ) : Op X K :=
  let U := evolution (∑ j ∈ L, H j) t
  U*B*Uᴴ

omit [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] in
private theorem sum_herm (H : J → Op X K) (L : Finset J)
    (herm : ∀ j, (H j)ᴴ=H j) : (∑ j ∈ L, H j)ᴴ = ∑ j ∈ L, H j := by
  simp [Matrix.conjTranspose_sum,herm]

omit [Fintype J] in
/-- On a disjoint layer the factors far from the input support cancel
identically, even when the time is only a partial layer duration. -/
theorem layer_prune (H : J → Op X K) (L : Finset J) (B : Op X K)
    (patch : J → Finset X) (seed : Finset X) (t : ℝ)
    (herm : ∀ j, (H j)ᴴ=H j) (supported : ∀ j, H j ∈ algebra K (patch j))
    (localB : B ∈ algebra K seed)
    (dis : (↑L : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k))) :
    layerAction H L B t =
      layerAction H (L.filter (fun j => ¬Disjoint seed (patch j))) B t := by
  let N := L.filter (fun j => ¬Disjoint seed (patch j))
  let F := L \ N
  let G := ∑ j ∈ N, H j
  let D := ∑ j ∈ F, H j
  have split : (∑ j ∈ L, H j) = G+D := by
    rw [add_comm]
    exact (sum_sdiff (filter_subset _ _)).symm
  have both : Commute G D := Commute.sum_left _ _ _ fun i hi =>
    Commute.sum_right _ _ _ fun j hj => disjoint_comm
      (dis (mem_filter.mp hi).1 (mem_sdiff.mp hj).1
        (fun e => (mem_sdiff.mp hj).2 (e ▸ hi))) (supported i) (supported j)
  have far : Commute D B := Commute.sum_left _ _ _ fun j hj => by
    have away : Disjoint seed (patch j) := by
      by_contra n
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,n⟩)
    exact disjoint_comm away.symm (supported j) localB
  have ex : evolution (∑ j ∈ L, H j) t = evolution G t*evolution D t := by
    unfold evolution
    rw [split,smul_add,Matrix.exp_add_of_commute ℂ _ _ ((both.smul_left _).smul_right _)]
  have comm : Commute (evolution D t) B := (far.smul_left _).exp_left ℂ
  have unit : evolution D t*(evolution D t)ᴴ=1 := evolution_unitary D (sum_herm H F herm) t
  change evolution (∑ j ∈ L, H j) t*B*(evolution (∑ j ∈ L, H j) t)ᴴ = _
  rw [ex,Matrix.conjTranspose_mul]
  calc
    _ = evolution G t*(evolution D t*B*(evolution D t)ᴴ)*(evolution G t)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [comm.eq,Matrix.mul_assoc B,unit,Matrix.mul_one]; rfl

theorem layer_local (H : J → Op X K) (L : Finset J) (B : Op X K)
    (patch : J → Finset X) (seed : Finset X)
    (herm : ∀ j, (H j)ᴴ=H j) (supported : ∀ j, H j ∈ algebra K (patch j))
    (localB : B ∈ algebra K seed)
    (dis : (↑L : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k))) {t : ℝ} (ht : 0 ≤ t) :
    layerAction H L B t ∈ algebra K (siteBall patch seed 1) := by
  rw [layer_prune H L B patch seed t herm supported localB dis]
  let N := L.filter (fun j => ¬Disjoint seed (patch j))
  let U := siteBall patch seed 1
  have hsubset (j : J) (hj : j ∈ N) : patch j ⊆ U := by
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hj).2
    intro z hz
    exact mem_biUnion.mpr ⟨x,hx,patch_in_neighbors patch hy hz⟩
  have member : (∑ j ∈ N, H j) ∈ algebra K U := (algebra K U).sum_mem
    (fun j hj => mono (hsubset j hj) (supported j))
  let g : Gate X K := ⟨U,∑ j ∈ N, H j,member,sum_herm H N herm,t,ht⟩
  exact action_local g Subset.rfl (mono (site_ball_mono patch seed (Nat.zero_le 1)) localB)

/-- On-site and finite-radius support for any cut schedule, with or without
disjoint active sets. -/
theorem cut_local (H : J → Op X K) (S : List (ℝ × Finset J)) (B : Op X K)
    (patch : J → Finset X) (R : Finset X)
    (herm : ∀ j, (H j)ᴴ=H j) (supported : ∀ j, H j ∈ algebra K (patch j))
    (localB : B ∈ algebra K R) (time : ∀ l ∈ S, 0 ≤ l.1) {t : ℝ} (ht : 0 ≤ t) :
    forwardObservable H (cutSchedule S (within patch R)) B t ∈ algebra K R := by
  induction S generalizing B t with
  | nil => simpa [cutSchedule,forwardObservable,matrixSchedule,propagate] using localB
  | cons a S ih =>
    obtain ⟨dt,L⟩ := a
    let M := L ∩ within patch R
    have mem : (∑ j ∈ M, H j) ∈ algebra K R := (algebra K R).sum_mem (fun j hj =>
      mono (mem_filter.mp (mem_inter.mp hj).2).2 (supported j))
    have step (s : ℝ) (hs : 0 ≤ s) : layerAction H M B s ∈ algebra K R :=
      action_local ⟨R,_,mem,sum_herm H M herm,s,hs⟩ Subset.rfl localB
    by_cases after : dt ≤ t
    · have h := ih (layerAction H M B dt) (step dt (time (dt,L) (by simp)))
        (fun l hl => time l (List.mem_cons_of_mem _ hl)) (sub_nonneg.mpr after)
      simpa only [forwardObservable,cutSchedule,List.map_cons,matrixSchedule,propagate,if_pos after,
        layerAction,M,Matrix.conjTranspose_mul,Matrix.mul_assoc] using h
    · simpa only [forwardObservable,cutSchedule,List.map_cons,matrixSchedule,propagate,if_neg after,layerAction,M] using step t ht

omit [Fintype J] [DecidableEq J] in
private theorem forward_cons (H : J → Op X K) (dt : ℝ) (L : Finset J)
    (S : List (ℝ × Finset J)) (B : Op X K) (t : ℝ) :
    forwardObservable H ((dt,L)::S) B t =
      if dt ≤ t then forwardObservable H S (layerAction H L B dt) (t-dt) else layerAction H L B t := by
  by_cases h : dt ≤ t <;>
    simp [forwardObservable,matrixSchedule,propagate,layerAction,h,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem layer_exact_region (H : J → Op X K) (L : Finset J) (B : Op X K)
    (patch : J → Finset X) (seed R : Finset X) (t : ℝ)
    (herm : ∀ j, (H j)ᴴ=H j) (supported : ∀ j, H j ∈ algebra K (patch j))
    (localB : B ∈ algebra K seed)
    (dis : (↑L : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (region : siteBall patch seed 1 ⊆ R) :
    layerAction H L B t = layerAction H (L ∩ within patch R) B t := by
  let N := L.filter (fun j => ¬Disjoint seed (patch j))
  have keep (j : J) (hj : j ∈ N) : j ∈ within patch R := by
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _,fun z hz => region ?_⟩
    exact mem_biUnion.mpr ⟨x,hx,patch_in_neighbors patch hy hz⟩
  have near : (L ∩ within patch R).filter (fun j => ¬Disjoint seed (patch j)) = N := by
    ext j
    constructor
    · intro h; exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    · intro h; exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp h).1,keep j h⟩,(mem_filter.mp h).2⟩
  have sub : (↑(L ∩ within patch R) : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)) := by
    intro j hj k hk ne
    exact dis (mem_inter.mp hj).1 (mem_inter.mp hk).1 ne
  exact (layer_prune H L B patch seed t herm supported localB dis).trans
    ((layer_prune H (L ∩ within patch R) B patch seed t herm supported localB sub).trans
      (congrArg (fun U => layerAction H U B t) near)).symm

/-- At every partial endpoint the actual disjoint schedule stays in the
ball of radius equal to the number of layers. Cutting outside that ball
gives exactly the same dressed observable. -/
theorem exact_cone (H : J → Op X K) (S : List (ℝ × Finset J)) (B : Op X K)
    (patch : J → Finset X) (seed : Finset X)
    (herm : ∀ j, (H j)ᴴ=H j) (supported : ∀ j, H j ∈ algebra K (patch j))
    (localB : B ∈ algebra K seed) (time : ∀ l ∈ S, 0 ≤ l.1)
    (dis : ∀ l ∈ S, (↑l.2 : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    {t : ℝ} (ht : 0 ≤ t) :
    forwardObservable H S B t ∈ algebra K (siteBall patch seed S.length) ∧
    ∀ R : Finset X, siteBall patch seed S.length ⊆ R →
      forwardObservable H S B t = forwardObservable H (cutSchedule S (within patch R)) B t := by
  induction S generalizing B seed t with
  | nil =>
    constructor
    · simpa [siteBall,forwardObservable,matrixSchedule,propagate] using localB
    · intro R _; rfl
  | cons p S ih =>
    obtain ⟨dt,L⟩ := p
    have dt0 := time (dt,L) (by simp)
    have dtDis := dis (dt,L) (by simp)
    let next := siteBall patch seed 1
    have whole : siteBall patch next S.length = siteBall patch seed ((dt,L)::S).length := by
      unfold next siteBall
      rw [← Function.iterate_add_apply]
      rfl
    have headIn : next ⊆ siteBall patch seed ((dt,L)::S).length :=
      site_ball_mono patch seed (by simp)
    have cutCons (R : Finset X) : cutSchedule ((dt,L)::S) (within patch R) =
        (dt,L∩within patch R)::cutSchedule S (within patch R) := rfl
    by_cases after : dt ≤ t
    · let B₁ := layerAction H L B dt
      have h₁ : B₁ ∈ algebra K next :=
        layer_local H L B patch seed herm supported localB dtDis dt0
      have tail := ih B₁ next h₁ (fun l hl => time l (List.mem_cons_of_mem _ hl))
        (fun l hl => dis l (List.mem_cons_of_mem _ hl)) (sub_nonneg.mpr after)
      constructor
      · rw [forward_cons,if_pos after,←whole]
        exact tail.1
      · intro R hR
        have firstEq := layer_exact_region H L B patch seed R dt herm supported localB dtDis (headIn.trans hR)
        rw [cutCons,forward_cons,forward_cons,if_pos after,if_pos after,← firstEq]
        exact tail.2 R (whole ▸ hR)
    · constructor
      · rw [forward_cons,if_neg after]
        exact mono headIn (layer_local H L B patch seed herm supported localB dtDis ht)
      · intro R hR
        rw [cutCons,forward_cons,forward_cons,if_neg after,if_neg after]
        exact layer_exact_region H L B patch seed R t herm supported localB dtDis (headIn.trans hR)

def ballObservable (H : J → Op X K) (S : List (ℝ × Finset J)) (B : Op X K)
    (patch : J → Finset X) (seed : Finset X) (t : ℝ) (r : ℕ) : Op X K :=
  forwardObservable H (cutSchedule S (within patch (siteBall patch seed r))) B t

def boundaryConstant (seed : Finset X) (d s : ℕ) (T h μ : ℝ) :=
  T*(seed.card*d : ℕ)*(2*h)*Real.exp ((2*h)*(s*d : ℕ)*T*Real.exp μ)*Real.exp μ

omit [Fintype J] [DecidableEq J] in
private theorem forward_norm (H : J → Op X K) (S : List (ℝ × Finset J)) (B : Op X K)
    (herm : ∀ j, (H j)ᴴ=H j) (T : ℝ) :
    ‖forwardObservable H S B T‖=‖B‖ := by
  have h : ∀ l ∈ matrixSchedule H S id, l.2ᴴ=l.2 := by
    intro _ hl
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hl
    exact sum_herm H (id r.2) herm
  let U := propagate (matrixSchedule H S id) T
  have unit : Uᴴ*U=1 := mul_eq_one_comm.mp (propagate_unitary _ h T)
  change ‖U*B*Uᴴ‖=_
  rw [Sylvester.right_norm (by simpa using unit),Sylvester.left_norm unit]

/-- Actual dressed shell expansion. The exact cone fixes the last radius,
and the support-weighted bound is independent of the number of layers. -/
theorem dressed_shells (H : J → Op X K) (S : List (ℝ × Finset J)) (B : Op X K)
    (patch : J → Finset X) (seed : Finset X) (s d : ℕ)
    (herm : ∀ j, (H j)ᴴ=H j) (supported : ∀ j, H j ∈ algebra K (patch j))
    (localB : B ∈ algebra K seed) (time : ∀ l ∈ S, 0 ≤ l.1)
    (dis : ∀ l ∈ S, (↑l.2 : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (size : ∀ j, (patch j).card ≤ s)
    (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d)
    {T h μ : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ) (nh : ∀ i, ‖H i‖ ≤ h)
    (decay : ((1+d*s : ℕ):ℝ)*Real.exp (-μ) < 1) :
    let P := ballObservable H S B patch seed T
    let D := boundaryConstant seed d s T h μ
    (∑ k ∈ range (S.length+1), PacketDefect.shell P k) = forwardObservable H S B T ∧
    (∀ k, PacketDefect.shell P k ∈ algebra K (siteBall patch seed k)) ∧
    (∑ k ∈ range (S.length+1), ((siteBall patch seed k).card:ℝ)*‖PacketDefect.shell P k‖) ≤
      seed.card*(1+2*D)*(1-((1+d*s : ℕ):ℝ)*Real.exp (-μ))⁻¹*‖B‖ := by
  dsimp only
  let P := ballObservable H S B patch seed T
  let R := S.length
  let η := Real.exp (-μ)
  let c := boundaryConstant seed d s T h μ
  have endEq : P R = forwardObservable H S B T :=
    ((exact_cone H S B patch seed herm supported localB time dis hT).2
      (siteBall patch seed R) Subset.rfl).symm
  have endNorm : ‖P R‖ ≤ ‖B‖ := by rw [endEq,forward_norm H S B herm T]
  have ball (k : ℕ) : P k ∈ algebra K (siteBall patch seed k) :=
    cut_local H S B patch (siteBall patch seed k) herm supported
      (mono (site_ball_mono patch seed (Nat.zero_le k)) localB) time hT
  have trunc (k : ℕ) (_ : k ≤ R) : ‖P k-P R‖ ≤ c*η^(k+1)*‖B‖ := by
    rw [endEq,norm_sub_rev]
    refine (norm_cut H S B patch seed k s d time herm supported localB size inc hT hh hμ nh).trans_eq ?_
    have expEq : Real.exp μ*η^(k+1)=Real.exp (-μ*(k:ℝ)) := by
      unfold η
      rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      push_cast
      ring
    unfold c boundaryConstant
    rw [mul_assoc (T * ((seed.card*d : ℕ):ℝ) * (2*h) * Real.exp ((2*h)*(s*d : ℕ)*T*Real.exp μ)),expEq]
    ring
  refine ⟨(PacketDefect.exact_shells P R).trans endEq,?_,?_⟩
  · intro k
    cases k with
    | zero => exact ball 0
    | succ k =>
      change P (k+1) - P k ∈ algebra K (siteBall patch seed (k+1))
      exact (algebra K (siteBall patch seed (k+1))).sub_mem (ball (k+1))
        (mono (site_ball_mono patch seed (Nat.le_succ k)) (ball k))
  · apply PacketDefect.weighted_shells P R (fun k => ((siteBall patch seed k).card:ℝ))
      (norm_nonneg B) (by unfold c boundaryConstant; positivity) (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) decay endNorm trunc
    intro k _
    exact_mod_cast site_ball_size patch seed s d k size inc

/-- Sum the same physical shell decomposition over a finite collection of
raw defect terms. Only the raw norm budget and maximum seed support enter
the two locality estimates of (S15.2). -/
theorem dressed_decomposition {Y : Type*} [Fintype Y]
    (H : J → Op X K) (S : List (ℝ × Finset J)) (B : Y → Op X K)
    (patch : J → Finset X) (seed : Y → Finset X) (s d seedCap : ℕ)
    (herm : ∀ j, (H j)ᴴ=H j) (supported : ∀ j, H j ∈ algebra K (patch j))
    (localB : ∀ y, B y ∈ algebra K (seed y)) (time : ∀ l ∈ S, 0 ≤ l.1)
    (dis : ∀ l ∈ S, (↑l.2 : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (size : ∀ j, (patch j).card ≤ s)
    (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d)
    (seedSize : ∀ y, (seed y).card ≤ seedCap)
    {T h μ m : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ) (nh : ∀ i, ‖H i‖ ≤ h)
    (decay : ((1+d*s : ℕ):ℝ)*Real.exp (-μ) < 1) (raw : ∑ y, ‖B y‖ ≤ m) :
    let ball (y : Y) (k : ℕ) := siteBall patch (seed y) k
    let A (z : Y × Fin (S.length+1)) :=
      PacketDefect.shell (ballObservable H S (B z.1) patch (seed z.1) T) z.2.val
    let c := T*(seedCap*d : ℕ)*(2*h)*Real.exp ((2*h)*(s*d : ℕ)*T*Real.exp μ)*Real.exp μ
    (∑ z, A z) = ∑ y, forwardObservable H S (B y) T ∧
    (∀ z, A z ∈ algebra K (ball z.1 z.2.val) ∧ (ball z.1 z.2.val).card ≤ seedCap*(1+d*s)^S.length) ∧
    (∑ z, (ball z.1 z.2.val).card*‖A z‖) ≤ seedCap*(1+2*c)*(1-((1+d*s : ℕ):ℝ)*Real.exp (-μ))⁻¹*m := by
  dsimp only
  let eta := Real.exp (-μ)
  let c := T*(seedCap*d : ℕ)*(2*h)*Real.exp ((2*h)*(s*d : ℕ)*T*Real.exp μ)*Real.exp μ
  let D := ((1+d*s : ℕ):ℝ)
  let Q (y : Y) := PacketDefect.shell (ballObservable H S (B y) patch (seed y) T)
  let weight (y : Y) (k : ℕ) := ((siteBall patch (seed y) k).card : ℝ)*‖Q y k‖
  have one (y : Y) := dressed_shells H S (B y) patch (seed y) s d herm supported (localB y) time dis
    size inc hT hh hμ nh decay
  refine ⟨?_,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl (fun y _ => (Fin.sum_univ_eq_sum_range (Q y) _).trans (one y).1)
  · rintro ⟨y,k⟩
    refine ⟨(one y).2.1 k.val,?_⟩
    exact (site_ball_size patch (seed y) s d k.val size inc).trans
      (Nat.mul_le_mul (seedSize y) (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ k.isLt)))
  · rw [Fintype.sum_prod_type]
    have pos : 0 < 1-D*eta := sub_pos.mpr decay
    have oneBound (y : Y) : (∑ k : Fin (S.length+1), weight y k.val) ≤
        seedCap*(1+2*c)*(1-D*eta)⁻¹*‖B y‖ := by
      rw [Fin.sum_univ_eq_sum_range]
      refine (one y).2.2.trans ?_
      have card : ((seed y).card:ℝ) ≤ seedCap := by exact_mod_cast seedSize y
      have c0 : boundaryConstant (seed y) d s T h μ ≤ c := by
        unfold boundaryConstant c
        have natBound : (((seed y).card*d : ℕ):ℝ) ≤ (seedCap*d : ℕ) := by
          exact_mod_cast Nat.mul_le_mul_right d (seedSize y)
        gcongr
      have cnon : 0 ≤ boundaryConstant (seed y) d s T h μ := by unfold boundaryConstant; positivity
      gcongr
    exact (sum_le_sum (fun y _ => oneBound y)).trans (by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left raw (by dsimp [c]; positivity))

/-- For resonant packet contacts, instantiate the omitted-cost estimate
with the actual Pauli, check and private-spin support data. -/
theorem norm_resonant_cut {C : Type*} [Fintype C]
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
    ‖forwardObservable H S B T-ballObservable H S B patch seed T r‖ ≤
      T*(((seed.card*a : ℕ)*(2*h*‖B‖))*Real.exp (-μ*(r:ℝ))*
        Real.exp ((2*h)*(s*a : ℕ)*T*Real.exp μ)) := by
  dsimp only
  let patch j := MemoryProofs.PacketExchangeSupport.contactPatch (anchor j) (packet j) (flipped j) support
  let keep := within patch (siteBall patch seed r)
  have compare := schedule_truncation_integral H S B keep time herm hT
  rw [within_compl] at compare
  exact compare.trans (integrated_resonant_boundary H (cutSchedule S keep) B seed support anchor packet
    flipped incident privatePacket z w d r width degree multiplicity (cut_schedule_times S keep time)
    herm supported bLocal hT hh hμ nh)

end
end MemoryProofs.PacketSpatialClosure

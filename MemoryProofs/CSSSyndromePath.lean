import MemoryProofs.CSSLocalSyndrome
import Mathlib.Algebra.Order.Floor.Semiring

namespace MemoryProofs.CSSSyndromePath
open Barrier CSSLocalSyndrome SyndromeEnergy
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

local notation "𝔹" => ZMod 2

variable {P Z X U : Type*} [Fintype P]

/-- A distance in the realizable syndrome image, measured in physical bits. -/
def minWeight (H : Bits P →+ Bits U) (s : H.range) : ℕ :=
  sInf {n | ∃ x, H x=s.val ∧ weight x=n}

theorem minWeight_eq (H : Bits P →+ Bits U) (x : Bits P) :
    minWeight H (H.rangeRestrict x)=kernelDist H x :=
  (min_syndrome_weight H x).symm

theorem minWeight_le (H : Bits P →+ Bits U) (s : H.range)
    (x : Bits P) (rep : H x=s.val) : minWeight H s≤weight x :=
  Nat.sInf_le ⟨x,rep,rfl⟩

theorem minWeight_attained (H : Bits P →+ Bits U) (s : H.range) :
    ∃ x : Bits P, H x=s.val ∧ weight x=minWeight H s := by
  obtain ⟨v,rfl⟩ := H.rangeRestrict_surjective s
  rw [minWeight_eq]
  exact BinarySection.attained H v

@[simp] theorem minWeight_zero (H : Bits P →+ Bits U) : minWeight H (0 : H.range)=0 :=
  Nat.eq_zero_of_le_zero (by simpa [weight] using minWeight_le H (0 : H.range) 0 (map_zero H))

/-- Adding one physical increment bounds growth of minimum syndrome weight. -/
theorem minWeight_add (H : Bits P →+ Bits U) (s t : H.range)
    (x : Bits P) (h : t.val=s.val+H x) :
    minWeight H t≤minWeight H s+weight x := by
  obtain ⟨y,hy,hw⟩ := minWeight_attained H s
  have rep : H (y+x)=t.val := by rw [map_add,hy,h]
  exact (minWeight_le H t (y+x) rep).trans (by rw [← hw]; exact weight_add y x)

theorem local_sound_at [Fintype U] (M : Matrix U P 𝔹) (ρ : ℕ) {κ : ℝ}
    (sound : LocalSound M ρ κ) (s : (syndrome M).range)
    (small : minWeight (syndrome M) s≤ρ) :
    κ*(minWeight (syndrome M) s : ℝ)≤weight s.val := by
  obtain ⟨x,hx,wx⟩ := minWeight_attained (syndrome M) s
  have hs : (syndrome M).rangeRestrict x=s := Subtype.ext hx
  have w := sound x (wx.trans_le small)
  change κ*(kernelDist (syndrome M) x : ℝ)≤weight ((syndrome M) x) at w
  rwa [← minWeight_eq,hs,hx] at w

variable (H : Bits P →+ Bits Z) (K : Bits P →+ Bits X)

abbrev State := H.range × K.range

def Within (ρ σ : ℕ) (s : State H K) : Prop :=
  minWeight H s.1≤ρ ∧ minWeight K s.2≤σ

theorem zero_within (ρ σ : ℕ) : Within H K ρ σ 0 := by simp [Within]

/-- The edge carries one physical binary increment per sector. The
bound is imposed on those increments, including any joint Y move. -/
def Step (wz wx : ℕ) (s t : State H K) : Prop :=
  ∃ z x : Bits P, weight z≤wz ∧ weight x≤wx ∧
    t.1.val=s.1.val+H z ∧ t.2.val=s.2.val+K x

theorem step_within {wz wx ρ σ q r : ℕ} {s t : State H K}
    (zRoom : q+wz≤ρ) (xRoom : r+wx≤σ) (step : Step H K wz wx s t)
    (hs : Within H K q r s) : Within H K ρ σ t := by
  obtain ⟨z,x,wz',wx',hz,hx⟩ := step
  exact ⟨(minWeight_add H s.1 t.1 z hz).trans ((Nat.add_le_add hs.1 wz').trans zRoom),
    (minWeight_add K s.2 t.2 x hx).trans ((Nat.add_le_add hs.2 wx').trans xRoom)⟩

/-- Only the states of the path are tested by the cap. An edge is
available precisely when a pair of bounded physical increments exists. -/
def Reaches (wz wx : ℕ) (cap : State H K → Prop) (start last : State H K) : Prop :=
  Relation.ReflTransGen (fun s t => Step H K wz wx s t ∧ cap t) start last

variable [Fintype Z] [Fintype X]

/-- The sublevel-set predicate uses the whole list of rows in both sectors. -/
def Below (E : ℝ) (s : State H K) : Prop :=
  penaltyEnergy H K s≤E

omit [Fintype P] in
theorem zero_below {E : ℝ} (hE : 0≤E) : Below H K E 0 := by
  simpa [Below,penaltyEnergy,weight] using hE

private theorem range_support (F : Bits P →+ Bits U) (x : Bits P) :
    ((BinarySection.supp x).toList.map (rangeColumn F)).sum=F.rangeRestrict x := by
  apply Subtype.ext
  change F.range.subtype (((BinarySection.supp x).toList.map (rangeColumn F)).sum)=F x
  rw [map_list_sum,List.map_map]
  exact BinarySection.support_syndrome F x

omit [Fintype Z] [Fintype X] in
/-- Translate a bound on minimum weights back to the SafeSwap word
predicate on the realizable syndrome pair. -/
theorem safe_of_within {ρ σ : ℕ} {s : State H K} (hs : Within H K ρ σ s) :
    SafeSwap.Safe (rangeColumn H) (rangeColumn K) (max (ρ:ℝ) σ) s := by
  obtain ⟨x,hx,hxw⟩ := minWeight_attained H s.1
  obtain ⟨z,hz,hzw⟩ := minWeight_attained K s.2
  have xs : H.rangeRestrict x=s.1 := Subtype.ext hx
  have zs : K.rangeRestrict z=s.2 := Subtype.ext hz
  have xb : (weight x : ℝ)≤ρ := by exact_mod_cast hxw.trans_le hs.1
  have zb : (weight z : ℝ)≤σ := by exact_mod_cast hzw.trans_le hs.2
  apply CSSFrame.safe_of_sectors
  · refine ⟨(BinarySection.supp x).toList,(range_support H x).trans xs,?_⟩
    simpa only [Finset.length_toList] using xb.trans (le_max_left (ρ:ℝ) σ)
  · refine ⟨(BinarySection.supp z).toList,(range_support K z).trans zs,?_⟩
    simpa only [Finset.length_toList] using zb.trans (le_max_right (ρ:ℝ) σ)

omit [Fintype P] in
theorem sector_cap_of_total {E : ℝ} {s : State H K} (low : Below H K E s) :
    (weight s.1.val : ℝ)≤E ∧ (weight s.2.val : ℝ)≤E := by
  have a : (0:ℝ)≤weight s.1.val := by positivity
  have b : (0:ℝ)≤weight s.2.val := by positivity
  exact ⟨(le_add_of_nonneg_right b).trans low,(le_add_of_nonneg_left a).trans low⟩

section Matrices
variable (M : Matrix Z P 𝔹) (N : Matrix X P 𝔹)
local notation "Hₘ" => syndrome M
local notation "Kₙ" => syndrome N
local notation "S" => State Hₘ Kₙ

/-- The initial state needs small representatives. At a later state
they follow from a minimal representative of its predecessor and
one physically bounded edge. Soundness then applies within its radius. -/
theorem reachable_bounds {ρ σ wz wx : ℕ} {κ η E₁ E₂ : ℝ}
    (hk : 0<κ) (he : 0<η)
    (sz : LocalSound M ρ κ) (sx : LocalSound N σ η)
    (rz : ⌊E₁/κ⌋₊+wz≤ρ) (rx : ⌊E₂/η⌋₊+wx≤σ)
    (cap : S → Prop)
    (sector : ∀ s : S, cap s → (weight s.1.val : ℝ)≤E₁ ∧ (weight s.2.val : ℝ)≤E₂)
    {start last : S} (initial : Within Hₘ Kₙ ρ σ start) (startCap : cap start)
    (p : Reaches Hₘ Kₙ wz wx cap start last) :
    Within Hₘ Kₙ ⌊E₁/κ⌋₊ ⌊E₂/η⌋₊ last ∧ cap last ∧
      κ*(minWeight Hₘ last.1 : ℝ)+η*(minWeight Kₙ last.2 : ℝ)≤penaltyEnergy Hₘ Kₙ last := by
  have compress (s : S) (within : Within Hₘ Kₙ ρ σ s) (cap_s : cap s) :
      Within Hₘ Kₙ ⌊E₁/κ⌋₊ ⌊E₂/η⌋₊ s ∧ cap s ∧
        κ*(minWeight Hₘ s.1 : ℝ)+η*(minWeight Kₙ s.2 : ℝ)≤penaltyEnergy Hₘ Kₙ s := by
    have z := local_sound_at M ρ sz s.1 within.1
    have x := local_sound_at N σ sx s.2 within.2
    have c := sector s cap_s
    refine ⟨⟨Nat.le_floor ((le_div_iff₀ hk).mpr ?_),Nat.le_floor ((le_div_iff₀ he).mpr ?_)⟩,
      cap_s,add_le_add z x⟩
    · rw [mul_comm]; exact z.trans c.1
    · rw [mul_comm]; exact x.trans c.2
  induction p with
  | refl => exact compress start initial startCap
  | tail _ edge ih =>
      exact compress _ (step_within Hₘ Kₙ rz rx edge.1 ih.1) edge.2

/-- A first edge that exceeds either integer representative budget
still lands inside the larger soundness radii. This gives a lower
bound on the energy at the crossing vertex. -/
theorem crossing_energy {ρ σ q r wz wx : ℕ} {κ η : ℝ}
    (hk : 0<κ) (he : 0<η)
    (sz : LocalSound M ρ κ) (sx : LocalSound N σ η)
    (rz : q+wz≤ρ) (rx : r+wx≤σ)
    {s t : S} (prev : Within Hₘ Kₙ q r s)
    (edge : Step Hₘ Kₙ wz wx s t) (outside : ¬ Within Hₘ Kₙ q r t) :
    min (κ*(q+1)) (η*(r+1))≤penaltyEnergy Hₘ Kₙ t := by
  have tsmall := step_within Hₘ Kₙ rz rx edge prev
  have energy_z : (weight t.1.val : ℝ)≤penaltyEnergy Hₘ Kₙ t :=
    le_add_of_nonneg_right (by positivity)
  have energy_x : (weight t.2.val : ℝ)≤penaltyEnergy Hₘ Kₙ t :=
    le_add_of_nonneg_left (by positivity)
  by_cases z : minWeight Hₘ t.1≤q
  · have x : r<minWeight Kₙ t.2 := lt_of_not_ge (fun small => outside ⟨z,small⟩)
    have xl : (r:ℝ)+1≤minWeight Kₙ t.2 := by exact_mod_cast x
    exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left xl he.le).trans
      ((local_sound_at N σ sx t.2 tsmall.2).trans energy_x))
  · have zl : (q:ℝ)+1≤minWeight Hₘ t.1 := by exact_mod_cast (Nat.lt_of_not_ge z)
    exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left zl hk.le).trans
      ((local_sound_at M ρ sz t.1 tsmall.1).trans energy_z))

theorem crossing_above_cap {ρ σ wz wx : ℕ} {κ η E : ℝ}
    (hk : 0<κ) (he : 0<η)
    (sz : LocalSound M ρ κ) (sx : LocalSound N σ η)
    (rz : ⌊E/κ⌋₊+wz≤ρ) (rx : ⌊E/η⌋₊+wx≤σ)
    {s t : S} (prev : Within Hₘ Kₙ ⌊E/κ⌋₊ ⌊E/η⌋₊ s)
    (edge : Step Hₘ Kₙ wz wx s t) (outside : ¬ Within Hₘ Kₙ ⌊E/κ⌋₊ ⌊E/η⌋₊ t) :
    E<penaltyEnergy Hₘ Kₙ t := by
  have zh : E<κ*((⌊E/κ⌋₊:ℕ)+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one _)
  have xh : E<η*((⌊E/η⌋₊:ℕ)+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
  exact (lt_min zh xh).trans_le (crossing_energy M N hk he sz sx rz rx prev edge outside)

/-- On an unrestricted finite path, the first breach of either
representative budget must pay the crossing energy. -/
theorem first_crossing {ρ σ q r wz wx L : ℕ} {κ η : ℝ}
    (hk : 0<κ) (he : 0<η)
    (sz : LocalSound M ρ κ) (sx : LocalSound N σ η)
    (rz : q+wz≤ρ) (rx : r+wx≤σ) (s : ℕ → S)
    (start : Within Hₘ Kₙ q r (s 0)) (edge : ∀ i < L, Step Hₘ Kₙ wz wx (s i) (s (i+1)))
    (escape : ¬ Within Hₘ Kₙ q r (s L)) :
    ∃ i < L, (∀ j ≤ i, Within Hₘ Kₙ q r (s j)) ∧
      ¬ Within Hₘ Kₙ q r (s (i+1)) ∧
      min (κ*(q+1)) (η*(r+1))≤penaltyEnergy Hₘ Kₙ (s (i+1)) := by
  let h : ∃ j, ¬ Within Hₘ Kₙ q r (s j) := ⟨L,escape⟩
  have leL : Nat.find h≤L := Nat.find_min' h escape
  have ne0 : Nat.find h≠0 := fun z => (Nat.find_spec h) (by rwa [z])
  let i := Nat.find h-1
  have eq : i+1=Nat.find h := by omega
  have short : i<L := by omega
  have before (j : ℕ) (hj : j ≤ i) : Within Hₘ Kₙ q r (s j) := by
    by_contra bad
    have := Nat.find_min' h bad
    omega
  have after : ¬ Within Hₘ Kₙ q r (s (i+1)) := by rw [eq]; exact Nat.find_spec h
  exact ⟨i,short,before,after,crossing_energy M N hk he sz sx rz rx (before i le_rfl) (edge i short) after⟩

end Matrices
end
end MemoryProofs.CSSSyndromePath

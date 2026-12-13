import MemoryProofs.GJNeighborhood
import MemoryProofs.GJConjugate
import MemoryProofs.GJQuotient
import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJDouble
open scoped NumberField WithZero Pointwise Quaternion
open IsLocalRing Filter Topology Multiplicative MeasureTheory NumberField IsDedekindDomain
open MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJCompletion MemoryProofs.GJAdele MemoryProofs.GJReduction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 1300
variable {K : Type*} [Field K] [NumberField K]

open GJQuaternion GJThree GJActual GJTree GJConjugate GJIntegral GJPatch
open Quaternion MulAction
variable {I : Type*} [Fintype I] {d : I → ℕ} (A : Data I d K) (ev : ∀ i, Even (d i))
local notation "p₀" => fun i => A.dyadic (some i)
local notation "P" => GJActual.places A ev
local notation "H" => group A

open GJTransport GJNeighborhood GJDescent
def lift (x : Frames A) := (lift_frame A ev x).choose

theorem away_integral {g : ℍ[K]} {x y : Frames A}
    (h : near A ev (star (lift A ev y)*scalar K g*lift A ev x))
    (w : PrimeAt K) (hw : ∀ i, w≠A.dyadic (some i)) :
    localize w g ∈ baseChange A w := by
  have k := near_std A ev _ h w
  rw [map_mul,map_mul,proj_star,proj_scalar,show proj w (lift A ev y)=1 from
    (lift_frame A ev y).choose_spec.2.2 w hw,show proj w (lift A ev x)=1 from
    (lift_frame A ev x).choose_spec.2.2 w hw,star_one,one_mul,mul_one] at k
  exact k

theorem move_entry (g : (group A).group) (x y : Frames A)
    (c : I → Bool)
    (h : near A ev (star (lift A ev y)*scalar K g.val.val*lift A ev x)) (i : I) :
    ∀ j k, ((((y i).val*(P i).origin (c i)))⁻¹ * localMatrix H (P i) g * ((x i).val*(P i).origin (c i))).val j k ∈ (P i).R := by
  let w := A.dyadic (some i)
  let q := Q A ev i
  have frame (z : Frames A) : q.matrix (proj w (lift A ev z))=(z i).val.val :=
    (lift_frame A ev z).choose_spec.2.1 i
  have inv : q.matrix (proj w (star (lift A ev y)))=(y i).val.inv := by
    have eq : star (lift A ev y)*lift A ev y=1 := by
      rw [star_mul_self,show normSq (lift A ev y)=1 from (lift_frame A ev y).choose_spec.1,coe_one]
    have e := congrArg (fun a => q.matrix (proj w a)) eq
    dsimp only at e
    rw [map_mul,map_mul,frame,map_one,map_one] at e
    exact calc
      _ = _ * (y i).val.val * (y i).val.inv := by rw [mul_assoc,Units.val_inv,mul_one]
      _ = _ := by rw [e,one_mul]
  have mat : q.matrix (localize w g.val.val)=(localMatrix H (P i) g).val :=
    (frame_split A ev i).choose_spec.2.2 _
  have u := h.2 i (c i)
  rw [map_mul (proj w),map_mul (proj w),proj_scalar,map_mul q.matrix,map_mul q.matrix,inv,frame,mat] at u
  intro j k
  rw [(local_data A ev i).2.1]
  have r := (entries _ _).mp u j k
  change (((P i).origin (c i)).inv*(y i).val.inv*
    (localMatrix H (P i) g).val*((x i).val.val*((P i).origin (c i)).val)) j k ∈ _
  simpa only [rotate,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,mul_assoc] using r


theorem same (x y : Frames A)
    (g : ℍ[K]) (hg : normSq g=1)
    (h : near A ev (star (lift A ev y)*scalar K g*lift A ev x))
    (k : near A ev (star (lift A ev x)*scalar K (star g)*lift A ev y)) :
    ∃ u : (group A).group, ∀ c, u • corner P x c=corner P y c := by
  let t : ℍ[K]ˣ := ⟨g,star g,by rw [self_mul_star,hg,coe_one],by rw [star_mul_self,hg,coe_one]⟩
  let u : (group A).group := ⟨t,member A t hg (fun w hw =>
    ⟨away_integral A ev h w hw,away_integral A ev k w hw⟩)⟩
  refine ⟨u,?_⟩
  intro c
  funext i
  refine Subtype.ext (Prod.ext rfl ?_)
  let B := ((y i).val*(P i).origin (c i))
  let C := ((x i).val*(P i).origin (c i))
  let m := localMatrix H (P i) u
  have inv := move_entry A ev u⁻¹ y x c k i
  rw [map_inv] at inv
  have eq := (fixes (B⁻¹*m*C) (P i).R).mpr
    ⟨move_entry A ev u x y c h i,by
      change ∀ j k, ((B⁻¹*m*C)⁻¹).val j k ∈ (P i).R
      rw [mul_inv_rev (B⁻¹*m) C,mul_inv_rev B⁻¹ m,inv_inv,← mul_assoc C⁻¹ m⁻¹ B]; exact inv⟩
  have e := congrArg (move B) eq
  rw [← move_mul,← mul_assoc B (B⁻¹*m) C,← mul_assoc B B⁻¹ m,mul_inv_cancel,one_mul,move_mul m C] at e
  change move m (move (x i).val (move ((P i).origin (c i)) _))=
    move (y i).val (move ((P i).origin (c i)) _)
  unfold B C at e
  rw [move_mul (x i).val,move_mul (y i).val] at e
  exact e

theorem compare (x y : Frames A)
    (r s : ℍ[K]) (hr : normSq r=1) (hs : normSq s=1)
    (h : near A ev (star (scalar K s*lift A ev y)*(scalar K r*lift A ev x)))
    (k : near A ev (star (scalar K r*lift A ev x)*(scalar K s*lift A ev y))) :
    ∃ u : (group A).group, ∀ c, u • corner P x c=corner P y c := by
  have sc (a : ℍ[K]) : scalar K (star a)=star (scalar K a) := by ext <;> simp [scalar]
  apply same A ev x y (star s*r) (by rw [map_mul,normSq_star,hr,hs,one_mul])
  · simpa only [map_mul,sc,star_mul,mul_assoc] using h
  · simpa only [map_mul,sc,star_mul,star_star,mul_assoc] using k


theorem chambers : ∃ T : Finset (Frames A), ∀ x : Frames A, ∃ y ∈ T,
    ∃ u : (group A).group, ∀ c, u • corner P y c=corner P x c := by
  classical
  letI := A.real
  obtain ⟨S,cs,sub,cov⟩ := GJVolume.compact (K:=K)
  choose U op mem close using fun t : S => small A ev t.val (sub t.property)
  obtain ⟨T,hT⟩ := cs.elim_finite_subcover U op
    (fun t ht => Set.mem_iUnion.mpr ⟨⟨t,ht⟩,mem ⟨t,ht⟩⟩)
  have norm (x : Frames A) : pack (lift A ev x) ∈ oneSet K := by
    change normSq (unpack (pack _))=1
    rw [unpack,pack,Equiv.symm_apply_apply]
    exact (lift_frame A ev x).choose_spec.1
  choose r hr red using fun x : Frames A => cov _ (norm x)
  let z := fun x => left (r x) (pack (lift A ev x))
  have labels (x : Frames A) : ∃ t : T, z x ∈ U t.val := by
    obtain ⟨t,ht,k⟩ := Set.mem_iUnion₂.mp (hT (red x))
    exact ⟨⟨t,ht⟩,k⟩
  choose idx hi using labels
  let R := Set.range idx
  haveI : Finite R := inferInstance
  let rep (t : R) := t.property.choose
  refine ⟨(Set.finite_range rep).toFinset,fun x => ?_⟩
  let t : R := ⟨idx x,x,rfl⟩
  let y := rep t
  have e : idx y=idx x := t.property.choose_spec
  refine ⟨y,(Set.Finite.mem_toFinset _).mpr ⟨t,rfl⟩,?_⟩
  have ma := hi y
  rw [e] at ma
  have u := close (idx x).val _ (hi x) _ ma
  have v := close (idx x).val _ ma _ (hi x)
  simp only [z,left,unpack,pack,Equiv.symm_apply_apply] at u v
  exact compare A ev y x _ _ (hr _) (hr _) u v

theorem orbits : Finite (orbitRel.Quotient (group A).group (Vertices P)) := by
  obtain ⟨T,hT⟩ := chambers A ev
  apply (GJOrbits.orbit_table (G:=(group A).group)
    (fun q : T × (I → Bool) => corner P q.1.val q.2) ?_).1
  intro v
  obtain ⟨y,hy,g,hg⟩ := hT (fun i => chooseFrame P i (v i))
  exact ⟨(⟨y,hy⟩,fun i => (P i).parity (v i)),g,
    (hg _).trans (recover_corner P v)⟩

end
end MemoryProofs.GJDouble

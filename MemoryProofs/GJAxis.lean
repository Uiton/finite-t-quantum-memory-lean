import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJAxis
open scoped NumberField WithZero Pointwise Quaternion
open Valuation IsLocalRing Filter Topology Multiplicative MeasureTheory NumberField IsDedekindDomain
open MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJCompletion MemoryProofs.GJAdele MemoryProofs.GJReduction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 1300
variable {K : Type*} [Field K] [NumberField K]

variable {F : Type*} [Field F]

def Axis {T : Type*} [CommRing T] (a b c x y z d : T) : Prop :=
  a*x+b*y+c*z=0 ∧ (x^2+y^2+z^2)*d=1

def Good (V : ValuationSubring F) (a b c : F) : Prop :=
  ∃ x y z d : V, Axis a b c (x:F) (y:F) (z:F) (d:F)

theorem turn (V : ValuationSubring F) (a b c : F) (h : Good V a b c) : Good V c a b := by
  obtain ⟨x,y,z,d,p,q⟩ := h
  exact ⟨z,x,y,d,by linear_combination p,by linear_combination q⟩

theorem pivot (V : ValuationSubring F) (two : IsUnit (2:V))
    (a b c : F) (u v : V) (bu : b=a*u) (cv : c=a*v) : Good V a b c := by
  classical
  have lift (x : V) (h : IsUnit x) : ∃ d : V, (x:F)*d=1 := by
    obtain ⟨d,e⟩ := isUnit_iff_exists_inv.mp h
    exact ⟨d,congrArg Subtype.val e⟩
  by_cases h : IsUnit (1+u^2)
  · obtain ⟨d,hd⟩ := lift _ h
    refine ⟨u,-1,0,d,?_,?_⟩
    · simp [bu]
    · simpa [add_comm] using hd
  by_cases k : IsUnit (1+v^2)
  · obtain ⟨d,hd⟩ := lift _ k
    refine ⟨v,0,-1,d,?_,?_⟩
    · simp [cv]
    · simpa [add_comm] using hd
  have l : IsUnit (u^2+v^2) := by
    by_contra n
    apply not_mem_maximalIdeal.mpr two
    convert (maximalIdeal V).sub_mem ((maximalIdeal V).add_mem
      (mem_nonunits_iff.mpr h) (mem_nonunits_iff.mpr k)) (mem_nonunits_iff.mpr n) using 1
    ring
  obtain ⟨d,hd⟩ := lift _ l
  refine ⟨0,v,-u,d,?_,?_⟩
  · simp [bu,cv]; ring
  · simpa [add_comm] using hd

theorem pair (V : ValuationSubring F) (a b : F) :
    (∃ t : V, b=a*t) ∨ (∃ t : V, a=b*t) := by
  by_cases ha : a=0
  · exact .inr ⟨0,by simp [ha]⟩
  by_cases hb : b=0
  · exact .inl ⟨0,by simp [hb]⟩
  rcases V.mem_or_inv_mem (b/a) with h|h
  · exact .inl ⟨⟨_,h⟩,by change b=a*(b/a); field_simp⟩
  rw [inv_div] at h
  exact .inr ⟨⟨_,h⟩,by change a=b*(a/b); field_simp⟩

theorem local_axis (V : ValuationSubring F) (two : IsUnit (2:V)) (a b c : F) :
    Good V a b c := by
  rcases pair V a b with ⟨u,hu⟩|⟨u,hu⟩
  · rcases pair V a c with ⟨v,hv⟩|⟨v,hv⟩
    · exact pivot V two _ _ _ u v hu hv
    · exact turn V _ _ _ (turn V _ _ _ (pivot V two c a b v (v*u) hv (by simp [hu,hv,mul_assoc])))
  · rcases pair V b c with ⟨v,hv⟩|⟨v,hv⟩
    · exact turn V _ _ _ (pivot V two b c a v u hv hu)
    · exact turn V _ _ _ (turn V _ _ _ (pivot V two c a b (v*u) v (by simp [hu,hv,mul_assoc]) hv))


theorem top_two [CharZero F] : IsUnit (2:(⊤:ValuationSubring F)) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨(2:F)⁻¹,by trivial⟩,Subtype.ext ?_⟩
  exact mul_inv_cancel₀ (by norm_num : (2:F) ≠ 0)

open Classical in
def ringAt (v : PrimeAt K) : ValuationSubring (L v) :=
  if IsUnit (2:O v) then O v else ⊤

theorem unit_at (v : PrimeAt K) : IsUnit (2:ringAt v) := by
  letI := GJActual.zero_char v
  by_cases e : IsUnit (2:O v)
  · rwa [show ringAt v=O v from if_pos e]
  · rw [show ringAt v=⊤ from if_neg e]
    exact top_two

theorem almost : ∀ᶠ v : PrimeAt K in cofinite, ringAt v=O v := by
  let a := algebraMap K (Ad K) (2:K)⁻¹
  filter_upwards [a.2.property] with v hv
  have u : IsUnit (2:O v) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨_,hv⟩,Subtype.ext ?_⟩
    change (2:L v)*algebraMap K (L v) (2:K)⁻¹=1
    rw [map_inv₀,map_ofNat]
    letI := GJActual.zero_char v
    exact mul_inv_cancel₀ (by norm_num)
  exact if_pos u

def gather (p : ∀ v : InfinitePlace K, (⊤:ValuationSubring v.Completion))
    (q : ∀ v : PrimeAt K, ringAt v) : Ad K :=
  (fun v => (p v).val,⟨fun v => (q v).val,by
    filter_upwards [almost (K:=K)] with v hv
    change (q v).val ∈ O v
    exact (show ringAt v ≤ O v from hv.le) (q v).property⟩)

theorem axis (a b c : Ad K) : ∃ x y z d : Ad K, Axis a b c x y z d := by
  letI : ∀ v : InfinitePlace K, CharZero v.Completion := fun v =>
    ⟨fun a b h => Nat.cast_injective (R:=K) (by
      apply (algebraMap K v.Completion).injective
      rw [map_natCast,map_natCast]; exact h)⟩
  choose x y z d h using fun v : InfinitePlace K =>
    local_axis ⊤ top_two (a.1 v) (b.1 v) (c.1 v)
  choose x' y' z' d' k using fun v : PrimeAt K =>
    local_axis (ringAt v) (unit_at v) (a.2 v) (b.2 v) (c.2 v)
  refine ⟨gather x x',gather y y',gather z z',gather d d',?_,?_⟩
  · exact Prod.ext (funext fun v => (h v).1) (FiniteAdeleRing.ext K fun v => (k v).1)
  · exact Prod.ext (funext fun v => (h v).2) (FiniteAdeleRing.ext K fun v => (k v).2)

end
end MemoryProofs.GJAxis

import MemoryProofs.GJAxis
import MemoryProofs.GJHaar
import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJVolume
open scoped NumberField WithZero Pointwise Quaternion
open Valuation IsLocalRing Filter Topology Multiplicative MeasureTheory NumberField IsDedekindDomain
open MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJCompletion MemoryProofs.GJAdele MemoryProofs.GJReduction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 1300
variable {K : Type*} [Field K] [NumberField K]

open Quaternion GJAxis GJHaar
section
variable {T : Type*} [CommRing T]

theorem pure_sq (x : ℍ[T]) (h : x.re=0) : x*x= ↑(-normSq x) := by
  have e : star x= -x := by ext <;> simp [h]
  have m := self_mul_star x
  rw [e,mul_neg,neg_eq_iff_eq_neg] at m
  simpa using m

theorem involution (a b : ℍ[T]) (ha : a.re=0) (hb : b.re=0)
    (h : normSq a*normSq b=1) (w : ℍ[T]) : a*(a*w*b)*b=w := by
  rw [← mul_assoc,← mul_assoc,mul_assoc (a*a*w),pure_sq a ha,pure_sq b hb,
    coe_commutes _ w,mul_assoc,← coe_mul,neg_mul_neg,h,coe_one,mul_one]
end

theorem axis_pair (q : ℍ[Ad K]) :
    ∃ a b : ℍ[Ad K], a.re=0 ∧ b.re=0 ∧ (b*q).re=0 ∧ normSq a*normSq b=1 := by
  obtain ⟨x,y,z,d,h,e⟩ := axis q.imI q.imJ q.imK
  let b : ℍ[Ad K] := ⟨0,x,y,z⟩
  refine ⟨(↑d : ℍ[Ad K])*b,b,by simp [b],rfl,?_,?_⟩
  · simp [b]
    linear_combination -h
  · have u : normSq b*d=1 := by simpa [b,normSq_def'] using e
    rw [map_mul,normSq_coe,show d^2*normSq b*normSq b=(normSq b*d)^2 by ring,u,one_pow]

def act (a b : ℍ[Ad K]) (w : Space K) := pack (a*unpack w*b)

theorem continuous_act (a b : ℍ[Ad K]) : Continuous (act a b) := by
  apply continuous_pi
  intro i
  have c₀ : Continuous (fun v : Space K => (unpack v).re) := continuous_apply (0 : Fin 4)
  have c₁ : Continuous (fun v : Space K => (unpack v).imI) := continuous_apply (1 : Fin 4)
  have c₂ : Continuous (fun v : Space K => (unpack v).imJ) := continuous_apply (2 : Fin 4)
  have c₃ : Continuous (fun v : Space K => (unpack v).imK) := continuous_apply (3 : Fin 4)
  fin_cases i
  · change Continuous (fun v : Space K => (a*unpack v*b).re)
    simp only [mul_re,mul_imI,mul_imJ,mul_imK]; fun_prop
  · change Continuous (fun v : Space K => (a*unpack v*b).imI)
    simp only [mul_re,mul_imI,mul_imJ,mul_imK]; fun_prop
  · change Continuous (fun v : Space K => (a*unpack v*b).imJ)
    simp only [mul_re,mul_imI,mul_imJ,mul_imK]; fun_prop
  · change Continuous (fun v : Space K => (a*unpack v*b).imK)
    simp only [mul_re,mul_imI,mul_imJ,mul_imK]; fun_prop

theorem add_act (a b : ℍ[Ad K]) (x y : Space K) : act a b (x+y)=act a b x+act a b y := by
  apply (unpack (K:=K)).injective
  unfold act
  rw [GJCocompact.unpack_add,GJCocompact.unpack_add]
  simp only [unpack,pack,Equiv.symm_apply_apply,mul_add,add_mul]

theorem inv_act {a b : ℍ[Ad K]} (ha : a.re=0) (hb : b.re=0) (h : normSq a*normSq b=1) :
    Function.Involutive (act a b) := by
  intro x
  unfold act pack unpack
  rw [Equiv.symm_apply_apply,involution a b ha hb h,Equiv.apply_symm_apply]

theorem preserve [MeasurableSpace (Space K)] [BorelSpace (Space K)] [LocallyCompactSpace (Space K)]
    (μ : Measure (Space K)) [μ.IsAddHaarMeasure] [μ.Regular]
    (v : Space K) (hv : v ∈ oneSet K) :
    Continuous (fun w => right w v) ∧ μ.map (fun w => right w v)=μ := by
  obtain ⟨a,b,ha,hb,hq,h⟩ := axis_pair (unpack v)
  have eq : (fun w => right w v)=act a (b*unpack v) ∘ act a b := by
    funext w
    unfold right act pack unpack
    rw [Function.comp_apply,Equiv.symm_apply_apply,← mul_assoc,involution a b ha hb h]
  rw [eq]
  refine ⟨(continuous_act _ _).comp (continuous_act _ _),?_⟩
  have h' : normSq a*normSq (b*unpack v)=1 := by
    rw [map_mul,show normSq (unpack v)=1 from hv,mul_one,h]
  rw [← Measure.map_map (continuous_act _ _).measurable (continuous_act _ _).measurable,
    reflect μ _ (continuous_act _ _) (add_act _ _) (inv_act ha hb h),
    reflect μ _ (continuous_act _ _) (add_act _ _) (inv_act ha hq h')]

theorem compact [IsTotallyReal K] :
    ∃ S : Set (Space K), IsCompact S ∧ S ⊆ oneSet K ∧
      ∀ v ∈ oneSet K, ∃ x : ℍ[K], normSq x=1 ∧ left x v ∈ S :=
  cover (fun μ => preserve μ)

end
end MemoryProofs.GJVolume

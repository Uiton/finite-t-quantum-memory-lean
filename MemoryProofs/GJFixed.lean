import MemoryProofs.GJDouble
import MemoryProofs.GJConjugate
import MemoryProofs.GJQuotient
import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJFixed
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

open GJTransport Matrix

theorem trace_integral (x : Vertices P) (g : (group A).group) (hx : g • x=x)
    (w : PrimeAt K) : algebraMap K (L w) (4*g.val.val.re) ∈ O w := by
  by_cases h : ∃ i, w=A.dyadic (some i)
  · obtain ⟨i,rfl⟩ := h
    let B := (P i).frame (x i)
    let M := localMatrix H (P i) g
    have tr : (B.inv*M.val*B.val).trace=M.val.trace := by
      rw [trace_mul_comm,← mul_assoc,B.val_inv,one_mul]
    have mem := ((stabilizer_test H P x g).mp hx i).1
    rw [(local_data A ev i).2.1] at mem
    let v := A.dyadic (some i)
    have e : M.val.trace=2*algebraMap K (L v) g.val.val.re := by
      change ((P i).split.table g.val.val).trace=_
      simp [trace,Fin.sum_univ_two,Split.table,(local_data A ev i).1,v]
      ring
    have d : (B.inv*M.val*B.val).trace ∈ O v := by
      rw [trace,Fin.sum_univ_two]
      exact (O v).toSubring.add_mem (mem 0 0) (mem 1 1)
    rw [tr,e] at d
    rw [map_mul,map_ofNat]
    convert (O v).toSubring.add_mem d d using 1
    ring
  have m : localize w g.val.val ∈ baseChange A w := by
    by_cases s : w=A.three
    · subst w
      apply (three_eq A _).mp
      exact ⟨((group A).atThree g).val,congrArg Units.val ((group A).recover g)⟩
    have hm : outside A w ∈ (group A).away := by
      rw [GJActual.group,(group_exists A).choose_spec.1]
      exact ⟨w,s,fun i e => h ⟨i,e⟩,rfl⟩
    exact (g.property.2.2 _ hm).1
  rw [map_mul,map_ofNat]
  exact (bounded A w _ m).1

def test (g : (group A).group) := (4-4*g.val.val.re)/9

theorem at_three (g : (group A).group) (hg : g ∈ (group A).Gamma 1) :
    algebraMap K (L A.three) (test A g) ∈ O A.three := by
  letI := zero_char A.three
  let X := ((group A).atThree g).val
  let f := (group A).incl
  have recov : f.mapMatrix X=(group A).split.matrix g.val.val :=
    congrArg Units.val ((group A).recover g)
  obtain ⟨Y,hY⟩ := GJThree.first (three_prime A) X ((mem_level _ _ _).mp hg)
  have e : (f.mapMatrix (X-1)).det=algebraMap K (L A.three) (2-2*g.val.val.re) := by
    rw [map_sub,map_one,recov,← map_one (group A).split.matrix,← map_sub,Split.determinant,
      show (group A).split.ι=algebraMap K _ from (group_exists A).choose_spec.2.2.1]
    apply congrArg
    have h : nrd g.val.val=1 := g.property.1
    simp [nrd] at h ⊢
    linear_combination h
  have eq : (f.mapMatrix (X-1)).det=9*f Y.det := by
    rw [hY,add_sub_cancel_left,map_mul,det_mul]
    simp [det_fin_two,Matrix.one_apply,show (3:Mat (O A.three))=1+1+1 by norm_num]
    left; ring
  have hin : f (2*Y.det)=algebraMap K (L A.three) (test A g) := by
    rw [test,map_mul,map_ofNat,map_div₀,map_sub,map_mul,map_ofNat,map_ofNat]
    rw [eq,map_sub,map_mul,map_ofNat] at e
    field_simp
    linear_combination 2*e
  rw [← hin]
  unfold f GJActual.group
  rw [(group_exists A).choose_spec.2.1]
  exact (2*Y.det).property


theorem integral_test (x : Vertices P) (g : (group A).group) (hx : g • x=x)
    (hg : g ∈ (group A).Gamma 1) (w : PrimeAt K) :
    algebraMap K (L w) (test A g) ∈ O w := by
  by_cases h : w=A.three
  · subst w; exact at_three A g hg
  have nz : (3:𝓞 K) ∉ w.asIdeal := by
    intro k
    have le : A.three.asIdeal ≤ w.asIdeal := by rw [A.inert,Ideal.span_singleton_le_iff_mem]; exact k
    exact h (HeightOneSpectrum.ext (A.three.isMaximal.eq_of_le w.isPrime.ne_top le).symm)
  have u : IsUnit (3:O w) := by
    rw [← not_mem_maximalIdeal,← map_ofNat (algebraMap (𝓞 K) (O w)),contract]
    exact nz
  have u9 : IsUnit (9:O w) := by convert u.pow 2 using 1; norm_num
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp u9
  have e : (9:L w)*(d:L w)=1 := congrArg Subtype.val hd
  have k : algebraMap K (L w) 4 ∈ O w := by
    rw [map_ofNat]
    exact (4:O w).property
  have m := (O w).toSubring.sub_mem k (trace_integral A ev x g hx w)
  rw [test,map_div₀,map_sub,map_ofNat (algebraMap K (L w)) 9,div_eq_mul_inv,← eq_inv_of_mul_eq_one_right e]
  exact (O w).toSubring.mul_mem m d.property

theorem fixed (x : Vertices P) (g : (group A).group) (hx : g • x=x)
    (hg : g ∈ (group A).Gamma 1) : g=1 := by
  letI := A.real
  have h : algebraMap K (Ad K) (test A g) ∈ window K := by
    refine ⟨fun w => ?_,integral_test A ev x g hx hg⟩
    let σ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
    rw [AdeleRing.algebraMap_fst_apply,InfinitePlace.Completion.norm_coe,
      ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w),Real.norm_eq_abs]
    have n : nrd g.val.val=1 := g.property.1
    have m := congrArg σ n
    simp [nrd] at m
    change |σ (test A g)| < 1
    rw [test,map_div₀,map_sub,map_mul,map_ofNat,map_ofNat,abs_lt]
    constructor <;> nlinarith [sq_nonneg (σ g.val.val.imI),sq_nonneg (σ g.val.val.imJ),
      sq_nonneg (σ g.val.val.imK)]
  have z := isolated K _ h
  have e : g.val.val.re=1 := by
    have eq : 4-4*g.val.val.re=0 := (div_eq_zero_iff.mp z).resolve_right (by norm_num)
    linear_combination -eq/4
  apply Subtype.ext
  apply Units.ext
  apply sub_eq_zero.mp
  apply A.definite
  have n : nrd g.val.val=1 := g.property.1
  change normSq ((g.val.val : ℍ[K])-1)=0
  rw [normSq_def']
  change (g.val.val.re-1)^2+(g.val.val.imI-0)^2+(g.val.val.imJ-0)^2+(g.val.val.imK-0)^2=0
  simpa [nrd,e,add_assoc] using n


theorem finite_stabilizer (x : Vertices P) : Finite (stabilizer (group A).group x) := by
  letI := pid A.three
  letI := three_finite A
  letI := finite_factor (O A.three) 1
  let ρ := (reduction (group A).atThree 1).comp (stabilizer (group A).group x).subtype
  apply Finite.of_injective ρ
  apply (injective_iff_map_eq_one ρ).mpr
  intro g hg
  exact Subtype.ext (fixed A ev x g.val g.property (show g.val ∈ (group A).Gamma 1 from hg))

end
end MemoryProofs.GJFixed

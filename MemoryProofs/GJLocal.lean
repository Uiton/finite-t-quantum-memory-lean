import MemoryProofs.GJCompletion

namespace MemoryProofs.GJLocal
open scoped NumberField WithZero Quaternion
open NumberField IsLocalRing IsDedekindDomain MemoryProofs.GJBase MemoryProofs.GJCompletion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1000
variable {K I : Type*} [Field K] [NumberField K] (v : PrimeAt K)

abbrev O := v.adicCompletionIntegers K
abbrev L := v.adicCompletion K

theorem at_integer (x : 𝓞 K) :
    Valued.v ((algebraMap (𝓞 K) (O v) x : O v) : L v) = v.intValuationDef x :=
  (v.valuedAdicCompletion_eq_valuation (K:=K) x).trans (v.valuation_of_algebraMap (K:=K) x)

theorem contract (x : 𝓞 K) :
    algebraMap (𝓞 K) (O v) x ∈ maximalIdeal (O v) ↔ x ∈ v.asIdeal := by
  refine (Valuation.mem_maximalIdeal_iff (L v) Valued.v).trans ?_
  rw [at_integer,v.intValuation_lt_one_iff_dvd,
    Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]

theorem uniform : ∃ p : O v, Valued.v (p : L v) = cut 1 := by
  obtain ⟨x,hx⟩ := v.intValuation_exists_uniformizer
  exact ⟨algebraMap (𝓞 K) _ x,(at_integer v x).trans hx⟩

theorem complete : IsAdicComplete (maximalIdeal (O v)) (O v) := by
  obtain ⟨p,hp⟩ := uniform v
  exact adic hp

theorem unramified (a : 𝓞 K) (h : v.asIdeal = Ideal.span {a}) :
    maximalIdeal (O v) = Ideal.span {algebraMap (𝓞 K) (O v) a} := by
  obtain ⟨x,hx⟩ := v.intValuation_exists_uniformizer
  have hp : Valued.v ((algebraMap (𝓞 K) (O v) x : O v) : L v) = cut 1 :=
    (at_integer v x).trans hx
  apply le_antisymm
  · have mem := (contract v x).mp ((principal hp).symm ▸ Ideal.mem_span_singleton_self _)
    rw [h,Ideal.mem_span_singleton] at mem
    apply (principal hp).le.trans
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact map_dvd _ mem
  · rw [Ideal.span_singleton_le_iff_mem,contract,h]
    exact Ideal.mem_span_singleton_self _

theorem characteristic (p : ℕ) (prime : Nat.Prime p) (mem : (p:𝓞 K) ∈ v.asIdeal) :
    CharP (ResidueField (O v)) p := by
  have h := (residue_eq_zero_iff _).mpr ((contract v _).mpr mem)
  rw [map_natCast,map_natCast] at h
  exact (CharP.charP_iff_prime_eq_zero prime).mpr h


/-- Clear denominators without introducing a factor at v. -/
theorem denominator (x : K) (hx : v.valuation K x ≤ 1) :
    ∃ a b : 𝓞 K, b ∉ v.asIdeal ∧ x*algebraMap (𝓞 K) K b=algebraMap (𝓞 K) K a := by
  let f := algebraMap (𝓞 K) K
  let D : Ideal (𝓞 K) :=
    { carrier := {b | x*f b ∈ f.range}
      zero_mem' := by change x*f 0 ∈ f.range; rw [map_zero,mul_zero]; exact f.range.zero_mem
      add_mem' := fun {a b} ha hb => by
        change x*f (a+b) ∈ f.range
        rw [map_add,mul_add]
        exact f.range.add_mem ha hb
      smul_mem' := fun a b hb => by
        change x*f (a*b) ∈ f.range
        rw [map_mul,mul_left_comm]
        exact f.range.mul_mem (RingHom.mem_range_self _ _) hb }
  suffices ¬ D ≤ v.asIdeal by
    obtain ⟨b,⟨a,ha⟩,hb⟩ := SetLike.not_le_iff_exists.mp this
    exact ⟨a,b,hb,ha.symm⟩
  intro h
  have nz : D≠0 := by
    obtain ⟨⟨n,d,hd⟩,he⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
    have mem : d ∈ D := ⟨n,he.symm⟩
    intro z
    rw [z] at mem
    exact nonZeroDivisors.ne_zero hd mem
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr h
  have le : J ≤ D := by
    intro b hb
    change x*f b ∈ f.range
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro w
    by_cases e : v.asIdeal ≤ w.asIdeal
    · have eq := v.isMaximal.eq_of_le w.isPrime.ne_top e
      have ve : v=w := HeightOneSpectrum.ext eq
      subst w
      rw [map_mul]
      exact mul_le_one' hx (v.valuation_le_one b)
    obtain ⟨t,ht,ne⟩ := SetLike.not_le_iff_exists.mp e
    have one : w.valuation K (f t)=1 := by
      refine le_antisymm (w.valuation_le_one _) (le_of_not_gt fun lt => ne ?_)
      exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.le_of_dvd
        ((w.valuation_lt_one_iff_dvd t).mp lt))
    have mem : t*b ∈ D := hJ.symm ▸ Ideal.mul_mem_mul ht hb
    obtain ⟨a,ha⟩ := (show x*f (t*b) ∈ f.range from mem)
    rw [map_mul,mul_left_comm] at ha
    have ha' := w.valuation_le_one (K:=K) a
    change w.valuation K (f a) ≤ 1 at ha'
    rwa [ha,map_mul,one,one_mul] at ha'
  have eq : J=D := le_antisymm le (hJ.le.trans Ideal.mul_le_left)
  rw [eq,← one_mul D] at hJ
  exact v.isPrime.ne_top (by simpa using (mul_right_cancel₀ nz (show v.asIdeal*D=1*D by simpa using hJ.symm)))


def red := (residue (O v)).comp (algebraMap (𝓞 K) (O v))

theorem kernel : RingHom.ker (red v) = v.asIdeal := by
  ext x
  rw [RingHom.mem_ker,red,RingHom.comp_apply,residue_eq_zero_iff,contract]

theorem onto : Function.Surjective (red v) := by
  intro t
  obtain ⟨y,rfl⟩ := residue_surjective t
  have dense : DenseRange (algebraMap K (L v)) :=
    UniformSpace.Completion.denseRange_coe (α:=WithVal (v.valuation K))
  obtain ⟨_,hx,⟨x,rfl⟩⟩ := mem_closure_iff_nhds.mp (dense (y:L v))
    {z | Valued.v (z-(y:L v)) < 1} (Valued.mem_nhds.mpr ⟨1,Set.Subset.rfl⟩)
  change Valued.v (algebraMap K (L v) x-(y:L v)) < 1 at hx
  let f := algebraMap K (L v)
  have hi : v.valuation K x ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation']
    change Valued.v (f x) ≤ 1
    calc
      _ = Valued.v ((f x-y)+y) := by rw [sub_add_cancel]
      _ ≤ 1 := (Valued.v.map_add _ _).trans (max_le hx.le y.property)
  obtain ⟨a,b,hb,eq⟩ := denominator v x hi
  let z : O v := ⟨f x,by change Valued.v (f x) ≤ 1; exact
    (v.valuedAdicCompletion_eq_valuation' x).le.trans hi⟩
  have same : residue (O v) z=residue (O v) y := by
    rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff]
    exact (Valuation.mem_maximalIdeal_iff _ _).mpr hx
  have prod : z*algebraMap (𝓞 K) (O v) b=algebraMap (𝓞 K) (O v) a := by
    apply Subtype.ext
    exact (map_mul f _ _).symm.trans (congrArg f eq)
  have nz : red v b ≠ 0 := fun e => hb ((kernel v) ▸ (show b ∈ RingHom.ker (red v) from e))
  haveI := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  let q := Ideal.Quotient.mk v.asIdeal
  have bn : q b≠0 := fun e => hb (Ideal.Quotient.eq_zero_iff_mem.mp e)
  obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (q a / q b)
  have m : c*b-a ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change q (c*b-a)=0
    rw [map_sub,map_mul,show q c=_ from hc,div_mul_cancel₀ _ bn,sub_self])
  rw [← kernel,RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at m
  refine ⟨c,?_⟩
  rw [← same]
  apply mul_right_cancel₀ nz
  rw [m]
  exact (congrArg (residue (O v)) prod).symm.trans (map_mul _ _ _)


theorem size : Nat.card (ResidueField (O v))=Nat.card (𝓞 K ⧸ v.asIdeal) := by
  rw [← kernel]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective (onto v)).toEquiv).symm


open Multiplicative in
theorem pid : IsPrincipalIdealRing (O v) := by
  classical
  have value (x : O v) (hx : x ≠ 0) : ∃ n, Valued.v (x : L v)=cut n := by
    have h : Valued.v (x : L v) ≤ 1 := x.property
    have nz : Valued.v (x : L v) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (fun e => hx (Subtype.ext e))
    generalize Valued.v (x : L v) = z at *
    cases z with
    | zero => contradiction
    | coe a =>
      rw [WithZero.coe_le_one,← toAdd_le,toAdd_one] at h
      refine ⟨a.toAdd.natAbs,?_⟩
      rw [cut,WithZero.coe_inj]
      apply toAdd.injective
      rw [toAdd_ofAdd]
      omega
  constructor
  intro J
  by_cases eq : J=⊥
  · rw [eq]; infer_instance
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eq
  obtain ⟨n,hn⟩ := value x nz
  have ex : ∃ n, ∃ y ∈ J, Valued.v (y:L v)=cut n := ⟨n,x,hx,hn⟩
  obtain ⟨y,hy,he⟩ := Nat.find_spec ex
  refine ⟨y,?_⟩
  rw [Ideal.submodule_span_eq]
  apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr hy)
  intro t ht
  rw [Ideal.mem_span_singleton]
  by_cases z : t=0
  · rw [z]; exact dvd_zero _
  obtain ⟨m,hm⟩ := value t z
  apply (divides y t).mpr
  rw [he,hm,cut,cut,WithZero.coe_le_coe,ofAdd_le,neg_le_neg_iff,Int.ofNat_le]
  exact Nat.find_min' ex ⟨t,ht,hm⟩

end
end MemoryProofs.GJLocal

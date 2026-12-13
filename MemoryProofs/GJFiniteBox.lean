import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJFiniteBox
open scoped NumberField WithZero Pointwise Quaternion
open Valuation IsLocalRing Filter Topology Multiplicative MeasureTheory NumberField IsDedekindDomain
open MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJCompletion MemoryProofs.GJAdele MemoryProofs.GJReduction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 1300
variable {K : Type*} [Field K] [NumberField K]

theorem compact_local (v : PrimeAt K) : IsCompact (O v : Set (L v)) := by
  have cl : IsClosed (O v : Set (L v)) :=
    (O v).toSubring.toAddSubgroup.isClosed_of_isOpen (Valued.valuationSubring_isOpen _)
  letI := pid v
  letI : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  letI : Finite (ResidueField (O v)) := Nat.finite_of_card_ne_zero (by rw [size]; exact Nat.card_pos.ne')
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_,cl.isComplete⟩
  apply totallyBounded_iff_subset_finite_iUnion_nhds_zero.mpr
  intro U hu
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp hu
  obtain ⟨n,hn⟩ := below γ.ne_zero
  obtain ⟨p,hp⟩ := uniform v
  let J := maximalIdeal (O v)^n
  letI := GJThree.finite_factor (O v) n
  let r : (O v ⧸ J) → O v := Function.surjInv (Ideal.Quotient.mk_surjective (I:=J))
  refine ⟨Set.range (fun a => (r a : L v)),Set.finite_range _,?_⟩
  intro x hx
  let t : O v := ⟨x,hx⟩
  let a := Ideal.Quotient.mk J t
  have he : t-r a ∈ J := Ideal.Quotient.eq.mp (Function.surjInv_eq _ a).symm
  have val : Valued.v (x-(r a:L v)) ≤ cut n := by
    apply (GJCompletion.congr hp t (r a) n).mp
    rw [SModEq.sub_mem]
    change t-r a ∈ J*(⊤:Ideal (O v))
    rwa [Ideal.mul_top]
  refine Set.mem_iUnion₂.mpr ⟨_,⟨a,rfl⟩,x-(r a:L v),hγ ?_,by simp⟩
  simpa using val.trans_lt hn

def box (K : Type*) [Field K] [NumberField K] : Set (FiniteAdeleRing (𝓞 K) K) :=
  {x | ∀ v : PrimeAt K, x v ∈ O v}

theorem compact_box : IsCompact (box K) := by
  letI : ∀ v : PrimeAt K, CompactSpace (O v) := fun v =>
    isCompact_iff_compactSpace.mp (compact_local v)
  let h := RestrictedProduct.isOpenEmbedding_structureMap
    (A:=fun v : PrimeAt K => (O v : Set (L v))) (fun _ => Valued.valuationSubring_isOpen _)
  have c := isCompact_range h.continuous
  rw [RestrictedProduct.range_structureMap] at c
  exact c

theorem open_box : IsOpen (box K) :=
  RestrictedProduct.isOpen_forall_mem (A:=fun v : PrimeAt K => (O v : Set (L v)))
    (fun _ => Valued.valuationSubring_isOpen _)


/-- A large enough power of a prime clears the local denominator. -/
theorem exponent (v : PrimeAt K) (y : K) :
    ∃ n : ℕ, ∀ a ∈ v.asIdeal^n,
      algebraMap K (L v) (algebraMap (𝓞 K) K a*y) ∈ O v := by
  let z := algebraMap K (L v) y
  by_cases nz : z=0
  · refine ⟨0,fun a _ => ?_⟩
    rw [map_mul,show algebraMap K (L v) y=0 from nz,mul_zero]
    exact (O v).zero_mem
  obtain ⟨n,hn⟩ := below (inv_ne_zero ((Valuation.ne_zero_iff Valued.v).mpr nz))
  refine ⟨n,fun a ha => ?_⟩
  let f := algebraMap (𝓞 K) (O v)
  have le : Ideal.map f v.asIdeal ≤ maximalIdeal (O v) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => (contract v x).mpr hx
  have mem := Ideal.mem_map_of_mem f ha
  rw [Ideal.map_pow] at mem
  have m : f a ∈ maximalIdeal (O v)^n := Ideal.pow_right_mono le n mem
  obtain ⟨p,hp⟩ := uniform v
  have sm : Valued.v ((f a : O v) : L v) ≤ cut n := by
    have h := GJCompletion.congr hp (f a) 0 n
    rw [SModEq.sub_mem,sub_zero] at h
    simpa using h.mp (by change f a ∈ maximalIdeal (O v)^n*(⊤:Ideal (O v)); rwa [Ideal.mul_top])
  rw [map_mul]
  change Valued.v ((f a:L v)*z) ≤ 1
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_right (sm.trans hn.le) zero_le').trans (inv_mul_cancel₀
    ((Valuation.ne_zero_iff Valued.v).mpr nz)).le

/-- The principal part at v can be realized with no other poles. -/
theorem one_pole (v : PrimeAt K) (x : L v) :
    ∃ t : K, x-algebraMap K (L v) t ∈ O v ∧
      ∀ w : PrimeAt K, w≠v → algebraMap K (L w) t ∈ O w := by
  classical
  have dense : DenseRange (algebraMap K (L v)) :=
    UniformSpace.Completion.denseRange_coe (α:=WithVal (v.valuation K))
  obtain ⟨_,hx,⟨y,rfl⟩⟩ := mem_closure_iff_nhds.mp (dense x)
    {z | Valued.v (z-x) < 1} (Valued.mem_nhds.mpr ⟨1,Set.Subset.rfl⟩)
  choose n hn using fun w : PrimeAt K => exponent w y
  let T := (HeightOneSpectrum.Support.finite (𝓞 K) y).toFinset.erase v
  have cop : v.asIdeal^(n v) ⊔ (⨅ w ∈ T, w.asIdeal^(n w))=⊤ := by
    apply Ideal.sup_iInf_eq_top
    intro w hw
    apply Ideal.pow_sup_pow_eq_top
    exact v.isMaximal.coprime_of_ne w.isMaximal
      (fun e => (Finset.mem_erase.mp hw).1 (HeightOneSpectrum.ext e).symm)
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (cop.symm ▸ (Submodule.mem_top (x:=(1:𝓞 K))))
  refine ⟨algebraMap (𝓞 K) K b*y,?_,fun w ne => ?_⟩
  · have hi : x-algebraMap K (L v) y ∈ O v := by
      change Valued.v (x-_) ≤ 1
      rw [Valuation.map_sub_swap]
      exact le_of_lt hx
    convert (O v).toSubring.add_mem hi (hn v a ha) using 1
    rw [show b=1-a by linear_combination e]
    simp only [_root_.map_sub,map_mul,map_one]
    ring
  · by_cases bad : w ∈ HeightOneSpectrum.Support (𝓞 K) y
    · exact hn w b ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hb w)
        (Finset.mem_erase.mpr ⟨ne,(Set.Finite.mem_toFinset _).mpr bad⟩))
    rw [map_mul]
    apply (O w).toSubring.mul_mem (show algebraMap K (L w) (algebraMap (𝓞 K) K b) ∈ O w from
      (algebraMap (𝓞 K) (O w) b).property)
    change Valued.v (algebraMap K (L w) y) ≤ 1
    exact (w.valuedAdicCompletion_eq_valuation' y).le.trans (le_of_not_gt bad)


theorem reduce (x : FiniteAdeleRing (𝓞 K) K) :
    ∃ t : K, x-algebraMap K _ t ∈ box K := by
  classical
  have fin : {v : PrimeAt K | x v ∉ O v}.Finite := x.property
  let T := fin.toFinset
  choose y near good using fun v : PrimeAt K => one_pole v (x v)
  refine ⟨∑ v ∈ T, y v,fun v => ?_⟩
  change x v-algebraMap K (L v) (∑ w ∈ T, y w) ∈ O v
  by_cases h : v ∈ T
  · rw [← Finset.add_sum_erase T _ h,map_add,← sub_sub,map_sum]
    exact (O v).toSubring.sub_mem (near v)
      ((O v).toSubring.sum_mem fun w hw => good _ _ (Finset.mem_erase.mp hw).1.symm)
  · have hi : x v ∈ O v := by simpa [T] using h
    rw [map_sum]
    exact (O v).toSubring.sub_mem hi
      ((O v).toSubring.sum_mem fun w hw => good _ _ (fun e => h (e.symm ▸ hw)))

end
end MemoryProofs.GJFiniteBox

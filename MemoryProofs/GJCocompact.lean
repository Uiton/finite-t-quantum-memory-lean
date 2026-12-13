import MemoryProofs.GJReduction
namespace MemoryProofs.GJCocompact
open MemoryProofs.GJAdele MemoryProofs.GJReduction NumberField Quaternion MeasureTheory
open scoped Quaternion Pointwise NumberField
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000
variable {K : Type*} [Field K] [NumberField K]

local instance haus : T2Space (Ad K) := by
  unfold Ad AdeleRing InfiniteAdeleRing
  infer_instance

def invQ (x : ℍ[K]) := (↑(normSq x)⁻¹ : ℍ[K])*star x

omit [NumberField K] in
theorem inv_norm (x : ℍ[K]) (nz : normSq x≠0) : normSq (invQ x)=(normSq x)⁻¹ := by
  rw [invQ,map_mul,normSq_coe,normSq_star,sq,mul_assoc,inv_mul_cancel₀ nz,mul_one]

theorem finite_norms (C : Set (Space K)) (hc : IsCompact C) :
    {t : K | ∃ (x : ℍ[K]) (v : Space K), v ∈ oneSet K ∧ left x v ∈ C ∧
      x≠0 ∧ normSq x=t}.Finite := by
  letI : TopologicalSpace K := ⊥
  letI : DiscreteTopology K := ⟨rfl⟩
  let f : K → MemoryProofs.GJQuaternion.B (-1:K) (-1) := fun t => (↑t : ℍ[K])
  have inj : Function.Injective f := fun _ _ e => congrArg QuaternionAlgebra.re e
  have small := ((closed_embedding f inj).isCompact_preimage
    (hc.image continuous_norms)).finite_of_discrete
  apply small.subset
  rintro _ ⟨x,v,hv,hc',_,rfl⟩
  refine ⟨left x v,hc',?_⟩
  change norms (left x v) = embed (a:=(-1:K)) (b:=(-1:K)) (↑(normSq x) : ℍ[K])
  rw [norms,norm_left,show normSq (unpack v)=1 from hv,mul_one,← pack_scalar]
  apply congrArg (Quaternion.equivTuple (Ad K))
  ext <;> simp [scalar]

/-- Compact representatives for the multiplicative norm-one quotient
from a single compact set of nonzero short vectors in additive space. -/
theorem compact_representatives [IsTotallyReal K] (C : Set (Space K)) (hc : IsCompact C)
    (short : ∀ v ∈ oneSet K, ∃ x : ℍ[K], x≠0 ∧ left x v ∈ C) :
    ∃ S : Set (Space K), IsCompact S ∧ S ⊆ oneSet K ∧
      ∀ v ∈ oneSet K, ∃ x : ℍ[K], normSq x=1 ∧ left x v ∈ S := by
  let N := {t : K | ∃ (x : ℍ[K]) (v : Space K), v ∈ oneSet K ∧ left x v ∈ C ∧
      x≠0 ∧ normSq x=t}
  have finite : N.Finite := finite_norms C hc
  letI : Finite N := finite.to_subtype
  let rep (t : N) := t.property.choose
  have norm (t : N) : normSq (rep t)=t.val := t.property.choose_spec.choose_spec.2.2.2
  let U := ⋃ t : N, left (invQ (rep t)) '' C
  have uc : IsCompact U := isCompact_iUnion fun _ => hc.image (continuous_left _)
  have cl : IsClosed (oneSet K) := isClosed_eq continuous_norm continuous_const
  refine ⟨U ∩ oneSet K,uc.inter_right cl,Set.inter_subset_right,fun v hv => ?_⟩
  obtain ⟨x,ne,h⟩ := short v hv
  let t : N := ⟨normSq x,x,v,hv,h,ne,rfl⟩
  have nz : normSq (rep t)≠0 := by rw [norm]; exact mt (anisotropic x) ne
  have eq : normSq (invQ (rep t)*x)=1 := by
    rw [map_mul,inv_norm _ nz]
    rw [norm]
    exact inv_mul_cancel₀ (mt (anisotropic x) ne)
  refine ⟨_,eq,?_,?_⟩
  · apply Set.mem_iUnion.mpr
    exact ⟨t,_,h,(left_comp _ _ _).symm⟩
  · change normSq (unpack (left _ _))=1
    rw [norm_left,eq,map_one,one_mul]
    exact hv


theorem unpack_add (a b : Space K) : unpack (a+b)=unpack a+unpack b := by
  ext <;> rfl

theorem collision {v u w : Space K} (x y : diagonal K) (ne : x≠y)
    (h : x.val+u=y.val+w) :
    ∃ t : ℍ[K], t≠0 ∧ left t v=right w v-right u v := by
  obtain ⟨t,eq⟩ := lift_diag (x-y)
  have nz : t≠0 := by
    rintro rfl
    apply ne
    apply sub_eq_zero.mp
    apply Subtype.ext
    rw [← eq,map_zero]
    funext i
    fin_cases i <;> rfl
  have a : scalar K t + unpack u = unpack w := by
    have z : (x-y).val+u=w := by
      change x.val-y.val+u=w
      rw [sub_add_eq_add_sub,h,add_sub_cancel_left]
    rw [← eq] at z
    have e := congrArg (unpack (K:=K)) z
    rw [unpack_add] at e
    exact (show unpack (pack (scalar K t))=scalar K t from Equiv.symm_apply_apply _ _) ▸ e
  refine ⟨t,nz,eq_sub_iff_add_eq.mpr ?_⟩
  unfold left right
  rw [← a,add_mul]
  funext i
  fin_cases i <;> simp [pack]

section Measure
variable [MeasurableSpace (Space K)] [MeasurableSpace (diagonal K)]
  [Countable (diagonal K)] [MeasurableVAdd (diagonal K) (Space K)]
  {μ : Measure (Space K)} [VAddInvariantMeasure (diagonal K) (Space K) μ]

/-- Blichfeldt on the additive quaternion lattice. Only the volume
of one compact test set and its norm-one translates is needed. -/
theorem adelic [IsTotallyReal K] {F C : Set (Space K)}
    (fund : IsAddFundamentalDomain (diagonal K) F μ) (hc : IsCompact C)
    (large : μ F < μ C)
    (meas : ∀ v ∈ oneSet K, NullMeasurableSet ((fun w => right w v) ⁻¹' C) μ)
    (vol : ∀ v ∈ oneSet K, μ ((fun w => right w v) ⁻¹' C)=μ C) :
    ∃ S : Set (Space K), IsCompact S ∧ S ⊆ oneSet K ∧
      ∀ v ∈ oneSet K, ∃ x : ℍ[K], normSq x=1 ∧ left x v ∈ S := by
  apply compact_representatives ((fun xy : Space K × Space K => xy.1-xy.2) '' (C ×ˢ C))
    ((hc.prod hc).image (continuous_fst.sub continuous_snd))
  intro v hv
  obtain ⟨x,y,ne,h⟩ := exists_pair_mem_lattice_not_disjoint_vadd fund (meas v hv)
    (by rw [vol v hv]; exact large)
  obtain ⟨_,⟨u,hu,rfl⟩,w,hw,e⟩ := Set.not_disjoint_iff.mp h
  obtain ⟨t,nt,eq⟩ := collision (v:=v) x y ne (show x.val+u=y.val+w from e.symm)
  exact ⟨t,nt,(right w v,right u v),⟨hw,hu⟩,eq.symm⟩

end Measure

end
end MemoryProofs.GJCocompact

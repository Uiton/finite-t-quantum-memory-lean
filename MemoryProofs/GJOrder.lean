import MemoryProofs.GJQuaternion

namespace MemoryProofs.GJOrder
open QuaternionAlgebra MemoryProofs.GJQuaternion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable {a b : K}

def i (a b : K) : B a b := ⟨0,1,0,0⟩
def j (a b : K) : B a b := ⟨0,0,1,0⟩
def k (a b : K) : B a b := ⟨0,0,0,1⟩
local notation "S" => (RingHom.range (algebraMap R K))

def standard (ha : a ∈ S) (hb : b ∈ S) : Subalgebra R (B a b) where
  carrier := {x | x.re ∈ S ∧ x.imI ∈ S ∧ x.imJ ∈ S ∧ x.imK ∈ S}
  algebraMap_mem' r := ⟨⟨r,rfl⟩,(S).zero_mem,(S).zero_mem,(S).zero_mem⟩
  zero_mem' := ⟨(S).zero_mem,(S).zero_mem,(S).zero_mem,(S).zero_mem⟩
  one_mem' := ⟨(S).one_mem,(S).zero_mem,(S).zero_mem,(S).zero_mem⟩
  add_mem' := by
    rintro x y ⟨u,v,w,z⟩ ⟨p,q,r,s⟩
    exact ⟨(S).add_mem u p,(S).add_mem v q,(S).add_mem w r,(S).add_mem z s⟩
  mul_mem' := by
    rintro x y ⟨u,v,w,z⟩ ⟨p,q,r,s⟩
    simp only [Set.mem_setOf_eq,mul_re,mul_imI,mul_imJ,mul_imK]
    repeat' first | apply And.intro | assumption | apply (S).zero_mem | apply (S).add_mem |
      apply (S).sub_mem | apply (S).mul_mem

def hull (R : Type*) [CommRing R] [Algebra R K] (a b d : K) :=
  Submodule.span R ({d⁻¹ • (1 : B a b),d⁻¹ • i a b,d⁻¹ • j a b,d⁻¹ • k a b} : Set (B a b))

theorem in_hull {d : K} (hd : d ≠ 0) (x : B a b)
    (u : d*x.re ∈ S) (v : d*x.imI ∈ S) (w : d*x.imJ ∈ S) (z : d*x.imK ∈ S) :
    x ∈ hull R a b d := by
  obtain ⟨u,hu⟩ := u
  obtain ⟨v,hv⟩ := v
  obtain ⟨w,hw⟩ := w
  obtain ⟨z,hz⟩ := z
  let H := hull R a b d
  have e : x = u • (d⁻¹ • (1 : B a b)) + v • (d⁻¹ • i a b) +
      w • (d⁻¹ • j a b) + z • (d⁻¹ • k a b) := by
    have sm (r : R) (y : K) : r • y=algebraMap R K r*y := Algebra.smul_def _ _
    ext <;> simp [i,j,k,sm,hu,hv,hw,hz] <;> field_simp
  rw [e]
  exact H.add_mem (H.add_mem (H.add_mem
    (H.smul_mem _ (Submodule.subset_span (by simp)))
    (H.smul_mem _ (Submodule.subset_span (by simp))))
    (H.smul_mem _ (Submodule.subset_span (by simp))))
    (H.smul_mem _ (Submodule.subset_span (by simp)))

theorem spans (ha : a ∈ S) (hb : b ∈ S) :
    Submodule.span K (standard ha hb : Set (B a b))=⊤ := by
  apply top_unique
  intro x _
  let M := Submodule.span K (standard ha hb : Set (B a b))
  have e : x=x.re • (1 : B a b)+x.imI • i a b+x.imJ • j a b+x.imK • k a b := by
    ext <;> simp [i,j,k]
  rw [e]
  exact M.add_mem (M.add_mem (M.add_mem (M.smul_mem _ (Submodule.subset_span (standard ha hb).one_mem))
    (M.smul_mem _ (Submodule.subset_span (show i a b ∈ standard ha hb from
      ⟨(S).zero_mem,(S).one_mem,(S).zero_mem,(S).zero_mem⟩))))
    (M.smul_mem _ (Submodule.subset_span (show j a b ∈ standard ha hb from
      ⟨(S).zero_mem,(S).zero_mem,(S).one_mem,(S).zero_mem⟩))))
    (M.smul_mem _ (Submodule.subset_span (show k a b ∈ standard ha hb from
      ⟨(S).zero_mem,(S).zero_mem,(S).zero_mem,(S).one_mem⟩)))


variable [IsFractionRing R K] [IsIntegrallyClosed R]
  (ha : a ∈ (algebraMap R K).range) (hb : b ∈ (algebraMap R K).range) (M : Subalgebra R (B a b))
  (over : standard ha hb ≤ M) (fin : Module.Finite R M)

include over fin in
theorem clear_real (x : B a b) (hx : x ∈ M) : 4*a*b*x.re ∈ S := by
  have hi := over (show i a b ∈ standard ha hb from
    ⟨(S).zero_mem,(S).one_mem,(S).zero_mem,(S).zero_mem⟩)
  have hj := over (show j a b ∈ standard ha hb from
    ⟨(S).zero_mem,(S).zero_mem,(S).one_mem,(S).zero_mem⟩)
  have scalar (t : K) (h : t ∈ S) : algebraMap K (B a b) t ∈ M := by
    obtain ⟨r,rfl⟩ := h
    exact M.algebraMap_mem r
  let y := algebraMap K (B a b) a*x+i a b*x*i a b
  have hy : y ∈ M := M.add_mem (M.mul_mem (scalar _ ha) hx) (M.mul_mem (M.mul_mem hi hx) hi)
  have eq : algebraMap K (B a b) (4*a*b*x.re) =
      algebraMap K (B a b) b*y+j a b*y*j a b := by
    ext <;> simp [y,i,j,algebraMap_eq] <;> ring
  have belong : algebraMap K (B a b) (4*a*b*x.re) ∈ M := by
    rw [eq]
    exact M.add_mem (M.mul_mem (scalar _ hb) hy) (M.mul_mem (M.mul_mem hj hy) hj)
  apply IsIntegrallyClosed.isIntegral_iff.mp
  apply (isIntegral_algebraMap_iff (B:=B a b) QuaternionAlgebra.algebraMap_injective).mp
  exact (IsIntegral.of_finite R (⟨_,belong⟩ : M)).map M.val

include over fin in
theorem bound [CharZero K] (an : a≠0) (bn : b≠0) :
    M.toSubmodule ≤ hull R a b (4*a*b*(a*b)) := by
  have hi := over (show i a b ∈ standard ha hb from
    ⟨(S).zero_mem,(S).one_mem,(S).zero_mem,(S).zero_mem⟩)
  have hj := over (show j a b ∈ standard ha hb from
    ⟨(S).zero_mem,(S).zero_mem,(S).one_mem,(S).zero_mem⟩)
  have hk := over (show k a b ∈ standard ha hb from
    ⟨(S).zero_mem,(S).zero_mem,(S).zero_mem,(S).one_mem⟩)
  intro x hx
  have real := clear_real ha hb M over fin
  apply in_hull (by simp [an,bn])
  · convert (S).mul_mem ((S).mul_mem ha hb) (real x hx) using 1
    ring
  · convert (S).mul_mem hb (real _ (M.mul_mem hi hx)) using 1
    simp [i]; ring
  · convert (S).mul_mem ha (real _ (M.mul_mem hj hx)) using 1
    simp [j]; ring
  · convert (S).neg_mem (real _ (M.mul_mem hk hx)) using 1
    simp [k]; ring


variable [IsNoetherianRing R]

omit [IsFractionRing R K] [IsIntegrallyClosed R] in
theorem finite_hull (d : K) : IsNoetherian R (hull R a b d) :=
  by
    unfold hull
    exact isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span
      (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))))

omit [IsFractionRing R K] [IsIntegrallyClosed R] in
theorem finite_standard (ha : a ∈ S) (hb : b ∈ S) : Module.Finite R (standard ha hb) := by
  letI : IsNoetherian R (hull R a b 1) := finite_hull 1
  have le : (standard ha hb).toSubmodule ≤ hull R a b 1 := by
    rintro x ⟨u,v,w,z⟩
    exact in_hull one_ne_zero x (by simpa) (by simpa) (by simpa) (by simpa)
  letI := isNoetherian_of_le le
  change Module.Finite R (standard ha hb).toSubmodule
  infer_instance

/-- Construct a maximal order by taking a maximal submodule in the
common denominator lattice of all finite overorders. -/
theorem maximal_order [CharZero K] (ha : a ∈ S) (hb : b ∈ S) (an : a≠0) (bn : b≠0) :
    ∃ M : Subalgebra R (B a b), standard ha hb ≤ M ∧ Module.Finite R M ∧
      Submodule.span K (M : Set (B a b))=⊤ ∧
      ∀ N : Subalgebra R (B a b), M ≤ N → Module.Finite R N → N=M := by
  let H := hull R a b (4*a*b*(a*b))
  let T (N : Subalgebra R (B a b)) := N.toSubmodule.comap H.subtype
  let s := {U : Submodule R H | ∃ N, standard ha hb ≤ N ∧ Module.Finite R N ∧ T N=U}
  have ne : s.Nonempty := ⟨_,standard ha hb,le_rfl,finite_standard ha hb,rfl⟩
  obtain ⟨_,⟨M,le,f,rfl⟩,maximal⟩ :=
    (IsNoetherian.wf (show IsNoetherian R H from finite_hull _)).has_min s ne
  refine ⟨M,le,f,top_unique ((spans ha hb).symm.le.trans (Submodule.span_mono le)),?_⟩
  intro N inc fn
  have lift : N.toSubmodule ≤ H := bound ha hb N (le.trans inc) fn an bn
  have sub : T M ≤ T N := Submodule.comap_mono inc
  have eq := sub.eq_or_lt.resolve_right (maximal (T N) ⟨N,le.trans inc,fn,rfl⟩)
  apply le_antisymm _ inc
  intro x hx
  exact (show (⟨x,lift hx⟩ : H) ∈ T M by rw [eq]; exact hx)

end
end MemoryProofs.GJOrder

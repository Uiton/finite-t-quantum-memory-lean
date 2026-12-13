import MemoryProofs.GJActual

namespace MemoryProofs.GJIntegral
open scoped NumberField WithZero Quaternion
open NumberField IsLocalRing MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJQuaternion
open MemoryProofs.GJActual MemoryProofs.GJOrder MemoryProofs.GJHamilton MemoryProofs.GJCompletion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1500
variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ} (A : Data I d K)


local notation "S" => (RingHom.range (algebraMap (𝓞 K) K))

theorem clear (x : B (-1:K) (-1)) (hx : x ∈ A.order) :
    4*x.re ∈ S ∧ 4*x.imI ∈ S ∧ 4*x.imJ ∈ S ∧ 4*x.imK ∈ S := by
  have hi := A.contains (show i (-1:K) (-1) ∈ standard _ _ from
    ⟨(S).zero_mem,(S).one_mem,(S).zero_mem,(S).zero_mem⟩)
  have hj := A.contains (show j (-1:K) (-1) ∈ standard _ _ from
    ⟨(S).zero_mem,(S).zero_mem,(S).one_mem,(S).zero_mem⟩)
  have hk := A.contains (show k (-1:K) (-1) ∈ standard _ _ from
    ⟨(S).zero_mem,(S).zero_mem,(S).zero_mem,(S).one_mem⟩)
  have h := clear_real _ _ A.order A.contains A.finite
  refine ⟨by simpa using h _ hx,?_,?_,?_⟩
  · simpa [i] using (S).neg_mem (h _ (A.order.mul_mem hi hx))
  · simpa [j] using (S).neg_mem (h _ (A.order.mul_mem hj hx))
  · simpa [k] using (S).neg_mem (h _ (A.order.mul_mem hk hx))

theorem odd_entry (v : PrimeAt K) (hu : IsUnit (2:O v)) (x : K) (h : 4*x ∈ S) :
    algebraMap K (L v) x ∈ (algebraMap (O v) (L v)).range := by
  obtain ⟨a,ha⟩ := h
  have u : IsUnit (4:O v) := by convert hu.pow 2 using 1; norm_num
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp u
  let j := algebraMap (O v) (L v)
  refine ⟨y*algebraMap (𝓞 K) (O v) a,?_⟩
  have e : j (algebraMap (𝓞 K) (O v) a)=algebraMap K (L v) (4*x) :=
    congrArg (algebraMap K (L v)) ha
  have eq : 4*j y=1 := by simpa only [map_mul,map_one,map_ofNat] using congrArg j hy
  change j _=_
  rw [map_mul,e,map_mul,map_ofNat,← mul_assoc,mul_comm (j y),eq,one_mul]

def baseChange (v : PrimeAt K) :=
  Algebra.adjoin (O v) (localize v '' (A.order : Set (B (-1:K) (-1))))

def standardAt (v : PrimeAt K) :=
  standard (show (-1:L v) ∈ (algebraMap (O v) (L v)).range from ⟨-1,by simp⟩)
    (show (-1:L v) ∈ (algebraMap (O v) (L v)).range from ⟨-1,by simp⟩)

theorem odd_order (v : PrimeAt K) (hu : IsUnit (2:O v)) :
    baseChange A v=standardAt v := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,b,c,d⟩ := clear A x hx
    exact ⟨odd_entry v hu _ a,odd_entry v hu _ b,odd_entry v hu _ c,odd_entry v hu _ d⟩
  · let M := baseChange A v
    have hi : i (-1: L v) (-1) ∈ M := by
      have h := A.contains (show i (-1:K) (-1) ∈ standard _ _ from
        ⟨(S).zero_mem,(S).one_mem,(S).zero_mem,(S).zero_mem⟩)
      exact Algebra.subset_adjoin ⟨_,h,by ext <;> simp [i,localize]⟩
    have hj : j (-1: L v) (-1) ∈ M := by
      have h := A.contains (show j (-1:K) (-1) ∈ standard _ _ from
        ⟨(S).zero_mem,(S).zero_mem,(S).one_mem,(S).zero_mem⟩)
      exact Algebra.subset_adjoin ⟨_,h,by ext <;> simp [j,localize]⟩
    have hk : k (-1: L v) (-1) ∈ M := by
      have h := A.contains (show k (-1:K) (-1) ∈ standard _ _ from
        ⟨(S).zero_mem,(S).zero_mem,(S).zero_mem,(S).one_mem⟩)
      exact Algebra.subset_adjoin ⟨_,h,by ext <;> simp [k,localize]⟩
    rintro x ⟨⟨r,hr⟩,⟨s,hs⟩,⟨t,ht⟩,⟨u,hu'⟩⟩
    change B (-1:L v) (-1) at x
    have e : x=r • (1 : B (-1:L v) (-1))+s • i (-1) (-1)+t • j (-1) (-1)+u • k (-1) (-1) := by
      have sm (r : O v) (y : L v) : r • y=algebraMap (O v) (L v) r*y := Algebra.smul_def _ _
      ext <;> simp [i,j,k,sm,hr,hs,ht,hu',QuaternionAlgebra.add_re,
        QuaternionAlgebra.add_imI,QuaternionAlgebra.add_imJ,QuaternionAlgebra.add_imK]
    rw [e]
    exact M.add_mem (M.add_mem (M.add_mem (M.toSubmodule.smul_mem _ M.one_mem)
      (M.toSubmodule.smul_mem _ hi)) (M.toSubmodule.smul_mem _ hj)) (M.toSubmodule.smul_mem _ hk)


open MemoryProofs.GJThree

theorem block_map {T W : Type*} [CommRing T] [CommRing W] (j : T →+* W)
    (r : T) (x : Fin 4 → T) :
    j.mapMatrix (block r 1 x)=block (j r) 1 ![j (x 0), j (x 1), j (x 2), j (x 3)] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [block]

theorem full_matrix :
    ∃ Q : Split (-1:L A.three) (-1) (L A.three),
      (∀ x, Q.matrix (localize A.three x)=(group A).split.matrix x) ∧
      Q.matrix '' (baseChange A A.three : Set ℍ[L A.three]) =
        Set.range (group A).incl.mapMatrix := by
  letI := three_char A
  have u2 : IsUnit (2:O A.three) := by
    rw [← residue_ne_zero_iff_isUnit,map_ofNat]
    exact mt (CharP.cast_eq_zero_iff _ 3 2).mp (by decide)
  have spec : (group A).incl=(O A.three).toSubring.subtype ∧
      (group A).split.ι=algebraMap K _ ∧ (group A).split.s=1 ∧
      ∃ r : O A.three, (group A).split.r=r.val ∧ Function.Surjective (block r 1) :=
    (group_exists A).choose_spec.2
  obtain ⟨incl,hι,hs,r,hr,sur⟩ := spec
  let j := (group A).incl
  have jr : (group A).split.r=j r := by rw [hr]; unfold j; rw [incl]; rfl
  have rel : r^2+1^2= -1 := by
    apply (group A).inj
    have h := (group A).split.rel
    rw [jr,hs] at h
    simpa [j,sub_neg_eq_add] using h
  let Q := GJHamilton.split (RingHom.id (L A.three)) j r 1 rel
  have evalQ (x : ℍ[L A.three]) :
      Q.matrix x=block (j r) 1 ![x.re,x.imI,x.imJ,x.imK] := by
    simpa only [map_one,RingHom.id_apply] using agrees (RingHom.id (L A.three)) j r 1 rel x
  have coeJ (a : O A.three) : algebraMap (O A.three) (L A.three) a=j a := by
    unfold j
    rw [incl]
    rfl
  refine ⟨Q,?_,?_⟩
  · intro x
    rw [evalQ]
    change _=(group A).split.table x
    ext m n
    fin_cases m <;> fin_cases n <;> simp [block,Split.table,localize,hι,hs,jr] <;> ring
  · rw [odd_order A _ u2]
    apply Set.Subset.antisymm
    · rintro _ ⟨x,⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩,rfl⟩
      refine ⟨block r 1 ![a,b,c,d],?_⟩
      rw [evalQ,block_map]
      change block (j r) 1 ![j a,j b,j c,j d]=_
      rw [← coeJ a,← coeJ b,← coeJ c,← coeJ d,ha,hb,hc,hd]
    · rintro _ ⟨m,rfl⟩
      obtain ⟨x,rfl⟩ := sur m
      exact ⟨⟨j (x 0),j (x 1),j (x 2),j (x 3)⟩,
        ⟨⟨_,coeJ _⟩,⟨_,coeJ _⟩,⟨_,coeJ _⟩,⟨_,coeJ _⟩⟩,
        (evalQ _).trans (block_map j r x).symm⟩

end
end MemoryProofs.GJIntegral

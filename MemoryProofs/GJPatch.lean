import MemoryProofs.GJFiniteBox
import MemoryProofs.GJIntegral

namespace MemoryProofs.GJPatch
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

open MemoryProofs.GJIntegral

theorem inside (v : PrimeAt K) : standardAt v ≤ baseChange A v := by
  let M := baseChange A v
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

def boundedAt (v : PrimeAt K) (q : ℍ[L v]) : Prop :=
  4*q.re ∈ O v ∧ 4*q.imI ∈ O v ∧ 4*q.imJ ∈ O v ∧ 4*q.imK ∈ O v

theorem bounded (v : PrimeAt K) (q : ℍ[L v]) (h : q ∈ baseChange A v) : boundedAt v q := by
  let P := (A.order.toSubring.map (localize v)).toSubsemiring.toSubmonoid
  change q ∈ (Algebra.adjoin (O v) (P : Set ℍ[L v])).toSubmodule at h
  rw [Algebra.adjoin_eq_span,Submonoid.closure_eq] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht,rfl⟩ := (show ∃ t ∈ A.order, localize v t=x from hx)
    have u (a : K) (ha : 4*a ∈ S) : 4*algebraMap K (L v) a ∈ O v := by
      obtain ⟨r,hr⟩ := ha
      rw [← map_ofNat (algebraMap K (L v)),← map_mul,← hr]
      exact (algebraMap (𝓞 K) (O v) r).property
    obtain ⟨r,s,t,w⟩ := GJIntegral.clear A t ht
    exact ⟨u _ r,u _ s,u _ t,u _ w⟩
  | zero => simp [boundedAt,(O v).zero_mem]
  | add x y _ _ hx hy =>
    simp only [boundedAt,Quaternion.add_re,Quaternion.add_imI,Quaternion.add_imJ,
      Quaternion.add_imK,mul_add]
    exact ⟨(O v).toSubring.add_mem hx.1 hy.1,(O v).toSubring.add_mem hx.2.1 hy.2.1,
      (O v).toSubring.add_mem hx.2.2.1 hy.2.2.1,(O v).toSubring.add_mem hx.2.2.2 hy.2.2.2⟩
  | smul a x _ hx =>
    have sm (y : L v) (h : 4*y ∈ O v) : 4*(a • y) ∈ O v := by
      change 4*((a:L v)*y) ∈ O v
      rw [mul_left_comm]
      exact (O v).toSubring.mul_mem a.property h
    exact ⟨sm _ hx.1,sm _ hx.2.1,sm _ hx.2.2.1,sm _ hx.2.2.2⟩

theorem recover (N : ∀ v : PrimeAt K, Subring ℍ[L v])
    (over : ∀ v, (baseChange A v).toSubring ≤ N v)
    (bd : ∀ v, ∀ x ∈ N v, boundedAt v x) (q : ℍ[K])
    (hq : ∀ v, localize v q ∈ N v) : q ∈ A.order := by
  let T := ⨅ v, (N v).comap (localize v)
  have inc : A.order.toSubring ≤ T := le_iInf fun v =>
    (GJActual.contained A v).trans (fun _ h => over v h)
  let M : Subalgebra (𝓞 K) (B (-1:K) (-1)) :=
    { T.toSubsemiring with algebraMap_mem' := fun r => inc (A.order.algebraMap_mem r) }
  have small : M.toSubmodule ≤ hull (𝓞 K) (-1:K) (-1) 4 := by
    intro x hx
    have all (v : PrimeAt K) := bd v (localize v x) ((Subring.mem_iInf.mp (show x ∈ T from hx)) v)
    have entry (a : K) (h : ∀ v : PrimeAt K, 4*algebraMap K (L v) a ∈ O v) : 4*a ∈ S := by
      apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      intro v
      apply (v.valuedAdicCompletion_eq_valuation' _).symm.le.trans
      change Valued.v (algebraMap K (L v) (4*a)) ≤ 1
      rw [map_mul,map_ofNat]
      exact h v
    exact in_hull (by norm_num) x (entry _ (fun v => (all v).1)) (entry _ (fun v => (all v).2.1))
      (entry _ (fun v => (all v).2.2.1)) (entry _ (fun v => (all v).2.2.2))
  haveI := finite_hull (R:=𝓞 K) (a:=(-1:K)) (b:=(-1:K)) 4
  have f : Module.Finite (𝓞 K) M := Module.Finite.of_injective
    (Submodule.inclusion small) (Submodule.inclusion_injective _)
  rw [← A.maximal M inc f]
  exact (show q ∈ T from Subring.mem_iInf.mpr hq)


theorem maximal (v : PrimeAt K) (N : Subring ℍ[L v])
    (over : (baseChange A v).toSubring ≤ N)
    (bd : ∀ x ∈ N, boundedAt v x) : N=(baseChange A v).toSubring := by
  classical
  let U := Function.update (fun w : PrimeAt K => (baseChange A w).toSubring) v N
  have large (w : PrimeAt K) : (baseChange A w).toSubring ≤ U w := by
    by_cases e : w=v
    · subst w; simpa [U] using over
    · simp [U,e]
  have small (w : PrimeAt K) : ∀ x ∈ U w, boundedAt w x := by
    by_cases e : w=v
    · subst w; simpa [U] using bd
    · rw [show U w=(baseChange A w).toSubring from Function.update_of_ne e _ _]
      exact bounded A w
  refine le_antisymm ?_ over
  intro x hx
  obtain ⟨a,ha,ea⟩ := GJFiniteBox.one_pole v x.re
  obtain ⟨b,hb,eb⟩ := GJFiniteBox.one_pole v x.imI
  obtain ⟨c,hc,ec⟩ := GJFiniteBox.one_pole v x.imJ
  obtain ⟨d,hd,ed⟩ := GJFiniteBox.one_pole v x.imK
  let y : ℍ[K] := ⟨a,b,c,d⟩
  have rem : x-localize v y ∈ (baseChange A v).toSubring :=
    inside A v (show x-localize v y ∈ standardAt v from
      ⟨⟨⟨_,ha⟩,rfl⟩,⟨⟨_,hb⟩,rfl⟩,⟨⟨_,hc⟩,rfl⟩,⟨⟨_,hd⟩,rfl⟩⟩)
  have mem : y ∈ A.order := by
    apply recover A U large small
    intro w
    by_cases e : w=v
    · subst w
      rw [show U v=N from Function.update_self ..]
      simpa using N.sub_mem hx (over rem)
    exact large w (inside A w (show localize w y ∈ standardAt w from
      ⟨⟨⟨_,ea w e⟩,rfl⟩,⟨⟨_,eb w e⟩,rfl⟩,⟨⟨_,ec w e⟩,rfl⟩,⟨⟨_,ed w e⟩,rfl⟩⟩))
  have hy : localize v y ∈ (baseChange A v).toSubring := GJActual.contained A v mem
  simpa using (baseChange A v).toSubring.add_mem rem hy

end
end MemoryProofs.GJPatch

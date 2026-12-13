import MemoryProofs.GJPatch
import MemoryProofs.GJFrame
namespace MemoryProofs.GJConjugate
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


open GJPatch GJThree
section
variable {F : Type*} [Field F] (V : ValuationSubring F)

def rotate (C : (Mat F)ˣ) : Mat F →+* Mat F where
  toFun m := C.inv*m*C.val
  map_one' := by rw [mul_one,C.inv_val]
  map_zero' := by rw [mul_zero,zero_mul]
  map_add' m n := by rw [mul_add,add_mul]
  map_mul' m n := by rw [mul_assoc (C.inv*m),← mul_assoc C.val,← mul_assoc C.val,C.val_inv,one_mul,← mul_assoc,← mul_assoc]

def matrices : Subring (Mat F) := V.toSubring.subtype.mapMatrix.range

theorem entries (m : Mat F) : m ∈ matrices V ↔ ∀ i j, m i j ∈ V := by
  constructor
  · rintro ⟨x,rfl⟩ i j
    exact (x i j).property
  · intro h
    exact ⟨fun i j => ⟨_,h i j⟩,rfl⟩

theorem scale (a : F) : ∃ t : V, (t:F)≠0 ∧ (t:F)*a ∈ V := by
  by_cases h : a ∈ V
  · exact ⟨1,by simp,by simpa using h⟩
  have nz : a≠0 := fun e => h (e.symm ▸ V.zero_mem)
  exact ⟨⟨_,(V.mem_or_inv_mem a).resolve_left h⟩,inv_ne_zero nz,
    show a⁻¹*a ∈ V by rw [inv_mul_cancel₀ nz]; exact V.one_mem⟩

theorem denominator [CharZero F] (Q : Split (-1:F) (-1) F) (id : Q.ι=RingHom.id _) :
    ∃ t : F, t≠0 ∧ ∀ x : ℍ[F], 4*x.re ∈ V → 4*x.imI ∈ V → 4*x.imJ ∈ V → 4*x.imK ∈ V →
      ∀ i j, t*Q.matrix x i j ∈ V := by
  obtain ⟨u,nu,hu⟩ := scale V Q.r
  obtain ⟨w,nw,hw⟩ := scale V Q.s
  let t := (u:F)*w
  have mt : t ∈ V := V.toSubring.mul_mem u.property w.property
  have mr : t*Q.r ∈ V := by
    unfold t; rw [mul_comm (u:F),mul_assoc]; exact V.toSubring.mul_mem w.property hu
  have ms : t*Q.s ∈ V := by
    unfold t; rw [mul_assoc]; exact V.toSubring.mul_mem u.property hw
  refine ⟨t*4,mul_ne_zero (mul_ne_zero nu nw) (by norm_num),fun x a b c d i j => ?_⟩
  change t*4*Q.table x i j ∈ V
  fin_cases i <;> fin_cases j <;> simp [Split.table,id]
  · convert V.toSubring.sub_mem (V.toSubring.add_mem (V.toSubring.mul_mem mt a)
      (V.toSubring.mul_mem mr c)) (V.toSubring.mul_mem ms d) using 1; ring
  · convert V.toSubring.neg_mem (V.toSubring.sub_mem (V.toSubring.sub_mem (V.toSubring.mul_mem mt b)
      (V.toSubring.mul_mem ms c)) (V.toSubring.mul_mem mr d)) using 1; ring
  · convert V.toSubring.add_mem (V.toSubring.add_mem (V.toSubring.mul_mem mt b)
      (V.toSubring.mul_mem ms c)) (V.toSubring.mul_mem mr d) using 1; ring
  · convert V.toSubring.add_mem (V.toSubring.sub_mem (V.toSubring.mul_mem mt a)
      (V.toSubring.mul_mem mr c)) (V.toSubring.mul_mem ms d) using 1; ring

def pre (Q : Split (-1:F) (-1) F) (C : (Mat F)ˣ) : Subring ℍ[F] :=
  (matrices V).comap ((rotate C).comp Q.matrix)

theorem center (Q : Split (-1:F) (-1) F) (id : Q.ι=RingHom.id _) (C : (Mat F)ˣ)
    (r : F) (h : (r : ℍ[F]) ∈ pre V Q C) : r ∈ V := by
  have e : Q.matrix (r : ℍ[F])=Matrix.scalar (Fin 2) r := by
    change Q.table _=_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Split.table,id,Matrix.scalar_apply,Matrix.diagonal_apply]
  change C.inv*Q.matrix (r : ℍ[F])*C.val ∈ matrices V at h
  rw [e,mul_assoc,(Matrix.scalar_commute _ (fun y => mul_comm r y) _).eq,← mul_assoc,
    C.inv_val,one_mul] at h
  simpa using (entries V _).mp h 0 0

theorem extract (N : Subring ℍ[F]) (hi : i (-1:F) (-1) ∈ N)
    (hj : j (-1:F) (-1) ∈ N) (sc : ∀ r : F, (r:ℍ[F]) ∈ N → r ∈ V)
    (x : ℍ[F]) (hx : x ∈ N) : 4*x.re ∈ V := by
  let u : ℍ[F] := i (-1:F) (-1)
  let y := x-u*x*u
  have hy : y ∈ N := N.sub_mem hx (N.mul_mem (N.mul_mem hi hx) hi)
  apply sc
  convert N.sub_mem hy (N.mul_mem (N.mul_mem hj hy) hj) using 1
  ext <;> simp [y,u,i,j]
  ring
end


theorem integral (v : PrimeAt K) (Q : Split (-1:L v) (-1) (L v)) (id : Q.ι=RingHom.id _)
    (bij : Function.Bijective Q.matrix) :
    ∃ C : (Mat (L v))ˣ,
      (rotate C ∘ Q.matrix) '' (baseChange A v : Set ℍ[L v]) = (matrices (O v) : Set _) := by
  letI := pid v
  letI := zero_char v
  obtain ⟨t,nt,bd⟩ := denominator (O v) Q id
  let M := (baseChange A v).toSubring
  obtain ⟨C,hC⟩ := GJFrame.stable (O v) (M.map Q.matrix) nt (by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,b,c,d⟩ := bounded A v x hx
    exact bd _ a b c d)
  let N := pre (O v) Q C
  have inc : M ≤ N := fun x hx => (entries (O v) _).mpr (hC _ ⟨x,hx,rfl⟩)
  have st : (standardAt v).toSubring ≤ N := (show (standardAt v).toSubring ≤ M from
    inside A v).trans inc
  let R := (algebraMap (O v) (L v)).range
  have hi := st (show i (-1:L v) (-1) ∈ standardAt v from
    ⟨R.zero_mem,R.one_mem,R.zero_mem,R.zero_mem⟩)
  have hj := st (show j (-1:L v) (-1) ∈ standardAt v from
    ⟨R.zero_mem,R.zero_mem,R.one_mem,R.zero_mem⟩)
  have hk := st (show k (-1:L v) (-1) ∈ standardAt v from
    ⟨R.zero_mem,R.zero_mem,R.zero_mem,R.one_mem⟩)
  have get := extract (O v) N hi hj (center _ Q id C)
  have eq : N=M := GJPatch.maximal A v N inc (by
    intro x hx
    refine ⟨get _ hx,?_,?_,?_⟩
    · simpa [i] using (O v).toSubring.neg_mem (get _ (N.mul_mem hi hx))
    · simpa [j] using (O v).toSubring.neg_mem (get _ (N.mul_mem hj hx))
    · simpa [k] using (O v).toSubring.neg_mem (get _ (N.mul_mem hk hx)))
  refine ⟨C,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact inc hx
  · intro m hm
    obtain ⟨x,hx⟩ := bij.2 (C.val*m*C.inv)
    have rot : rotate C (Q.matrix x)=m := by
      change C.inv*Q.matrix x*C.val=m
      rw [hx,← mul_assoc,← mul_assoc,C.inv_val,one_mul,mul_assoc,C.inv_val,mul_one]
    exact ⟨x,show x ∈ M from eq ▸ (show x ∈ N from
      (show rotate C (Q.matrix x) ∈ matrices (O v) from rot.symm ▸ hm)),rot⟩


theorem selected (ev : ∀ i, Even (d i)) (i : I) :
    let v := A.dyadic (some i)
    ∃ (Q : Split (-1:L v) (-1) (L v)) (C : (Mat (L v))ˣ),
      Function.Bijective Q.matrix ∧ Q.ι=RingHom.id _ ∧
      (∀ x, Q.matrix (localize v x)=(GJActual.places A ev i).split.matrix x) ∧
      (rotate C ∘ Q.matrix) '' (baseChange A v : Set ℍ[L v]) = (matrices (O v) : Set _) := by
  let v := A.dyadic (some i)
  letI := zero_char v
  obtain ⟨Q,id,r,s,bij⟩ := GJRamification.extend_matrix (GJActual.places A ev i).split
  obtain ⟨C,hC⟩ := integral A v Q id bij
  refine ⟨Q,C,bij,id,fun x => ?_,hC⟩
  have f := (local_data A ev i).1
  change Q.table _=(GJActual.places A ev i).split.table x
  ext m n
  fin_cases m <;> fin_cases n <;> simp [Split.table,localize,id,r,s,f]

end
end MemoryProofs.GJConjugate

import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJFrame
open scoped NumberField WithZero Pointwise Quaternion
open Valuation IsLocalRing Filter Topology Multiplicative MeasureTheory NumberField IsDedekindDomain
open MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJCompletion MemoryProofs.GJAdele MemoryProofs.GJReduction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 1300
variable {K : Type*} [Field K] [NumberField K]

open Matrix GJTree GJThree
variable {F : Type*} [Field F] (V : ValuationSubring F) [IsPrincipalIdealRing V]

theorem extreme (S : Submodule V (Vec F)) (j : Fin 2) {t : F} (nt : t≠0)
    (bd : ∀ x ∈ S, t*x j ∈ V) :
    ∃ u ∈ S, ∀ x ∈ S, ∃ a : V, x j=(a:F)*u j := by
  let I : Ideal V :=
    { carrier := {a | ∃ x ∈ S, t*x j=(a:F)}
      zero_mem' := ⟨0,S.zero_mem,by simp⟩
      add_mem' := by
        rintro a b ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
        exact ⟨x+y,S.add_mem hx hy,by simp [mul_add,ex,ey]⟩
      smul_mem' := by
        rintro a b ⟨x,hx,ex⟩
        refine ⟨a • x,S.smul_mem a hx,?_⟩
        change t*((a:F)*x j)=(a:F)*(b:F)
        rw [mul_left_comm,ex] }
  obtain ⟨u,hu,eu⟩ := (show ∃ u ∈ S, t*u j=(Submodule.IsPrincipal.generator I).val from
    Submodule.IsPrincipal.generator_mem I)
  refine ⟨u,hu,fun x hx => ?_⟩
  have h : (⟨_,bd x hx⟩ : V) ∈ I := ⟨_,hx,rfl⟩
  obtain ⟨a,ha⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp h
  refine ⟨a,mul_left_cancel₀ nt ?_⟩
  rw [mul_left_comm,eu]
  exact congrArg Subtype.val ha

theorem basis (S : Submodule V (Vec F)) (full : ∀ j : Fin 2, Pi.single j 1 ∈ S)
    {t : F} (nt : t≠0) (bd : ∀ x ∈ S, ∀ i, t*x i ∈ V) :
    ∃ C : (Mat F)ˣ, (∀ j, C.val.transpose j ∈ S) ∧
      ∀ x ∈ S, ∀ i, (C.inv *ᵥ x) i ∈ V := by
  obtain ⟨u,hu,eu⟩ := extreme V S 0 nt (fun x h => bd x h 0)
  let T : Submodule V (Vec F) := S ⊓ LinearMap.ker (LinearMap.proj 0)
  obtain ⟨w,hw,ew⟩ := extreme V T 1 nt (fun x h => bd x h.1 1)
  have z : w 0=0 := hw.2
  have un : u 0≠0 := by
    obtain ⟨a,h⟩ := eu _ (full 0)
    intro n; simp [n] at h
  have wn : w 1≠0 := by
    obtain ⟨a,h⟩ := ew (Pi.single 1 1) ⟨full 1,show (Pi.single 1 (1:F) : Vec F) 0=0 by simp⟩
    intro n; simp [n] at h
  let M : Mat F := !![u 0,w 0;u 1,w 1]
  have unit : IsUnit M := (isUnit_iff_isUnit_det _).mpr (by
    rw [isUnit_iff_ne_zero]; simp [det_fin_two,M,z,un,wn])
  obtain ⟨C,hC⟩ := unit
  refine ⟨C,?_,fun x hx => ?_⟩
  · intro j
    rw [hC]
    fin_cases j
    · convert hu using 1; ext i; fin_cases i <;> rfl
    · convert hw.1 using 1; ext i; fin_cases i <;> rfl
  obtain ⟨a,ha⟩ := eu x hx
  have hr : x-a • u ∈ T := ⟨S.sub_mem hx (S.smul_mem a hu),
    show x 0-(a:F)*u 0=0 from sub_eq_zero.mpr ha⟩
  obtain ⟨b,hb⟩ := ew _ hr
  have h : C.val *ᵥ ![(a:F),(b:F)]=x := by
    rw [hC]
    ext i
    fin_cases i <;> simp [M,mulVec,dotProduct,Fin.sum_univ_two,z]
    · rw [mul_comm,← ha]
    · change x 1-(a:F)*u 1=(b:F)*w 1 at hb
      linear_combination -hb
  rw [← h,mulVec_mulVec,C.inv_val,one_mulVec]
  intro i
  fin_cases i
  · exact a.property
  · exact b.property

theorem stable (R : Subring (Mat F))
    {t : F} (nt : t≠0) (bd : ∀ m ∈ R, ∀ i j, t*m i j ∈ V) :
    ∃ C : (Mat F)ˣ, ∀ m ∈ R, ∀ i j, (C.inv*m*C.val) i j ∈ V := by
  let U : Set (Vec F) := {x | ∃ m ∈ R, ∃ j, x=m.transpose j}
  let S := Submodule.span V U
  have full (j : Fin 2) : Pi.single j 1 ∈ S :=
    Submodule.subset_span ⟨1,R.one_mem,j,by ext; simp [one_apply,Pi.single_apply,eq_comm]⟩
  have bound : ∀ x ∈ S, ∀ i, t*x i ∈ V := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m,hm,j,rfl⟩ := hx
      exact fun i => bd _ hm i j
    | zero => simp [V.zero_mem]
    | add x y _ _ hx hy =>
      intro i
      rw [Pi.add_apply,mul_add]
      exact V.toSubring.add_mem (hx i) (hy i)
    | smul a x _ hx =>
      intro i
      change t*((a:F)*x i) ∈ V
      rw [mul_left_comm]
      exact V.toSubring.mul_mem a.property (hx i)
  obtain ⟨C,hC,coord⟩ := basis V S full nt bound
  refine ⟨C,fun m hm i j => ?_⟩
  have acts (x : Vec F) (hx : x ∈ S) : m *ᵥ x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,hn,k,rfl⟩ := hx
      exact Submodule.subset_span ⟨m*n,R.mul_mem hm hn,k,rfl⟩
    | zero => rw [mulVec_zero]; exact S.zero_mem
    | add _ _ _ _ hx hy => rw [mulVec_add]; exact S.add_mem hx hy
    | smul a _ _ hx => rw [mulVec_smul]; exact S.smul_mem a hx
  have h := coord _ (acts _ (hC j)) i
  rw [← Matrix.mulVec_single_one,mulVec_mulVec,mulVec_mulVec,mulVec_single_one] at h
  exact h

end
end MemoryProofs.GJFrame

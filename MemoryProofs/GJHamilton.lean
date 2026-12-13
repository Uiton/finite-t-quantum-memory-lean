import MemoryProofs.GJOrder
import MemoryProofs.GJTree
import Mathlib.RingTheory.Henselian

namespace MemoryProofs.GJHamilton
open Polynomial IsLocalRing MemoryProofs.GJQuaternion MemoryProofs.GJThree
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {O K L : Type*} [CommRing O] [IsLocalRing O] [HenselianRing O (maximalIdeal O)]
  [Field K] [Field L]

theorem hensel {u v x : O}
    (eq : (residue O x)^2+residue O u*residue O x+residue O v=0)
    (simple : 2*residue O x+residue O u≠0) : ∃ y : O, y^2+u*y+v=0 := by
  let f : O[X] := X^2+C u*X+C v
  have m : f.Monic := by
    unfold f
    have h : (C u*X).degree < (X^2 : O[X]).degree := by
      rw [degree_X_pow]
      simpa using (degree_C_mul_X_pow_le 1 u).trans_lt (show (1:WithBot ℕ)<↑(2:ℕ) by decide)
    apply ((monic_X_pow 2).add_of_left h).add_of_left
    rw [degree_add_eq_left_of_degree_lt h,degree_X_pow]
    exact degree_C_le.trans_lt (by decide)
  have root : f.eval x ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff]
    simpa [f] using eq
  have unit : IsUnit (Ideal.Quotient.mk (maximalIdeal O) (f.derivative.eval x)) := by
    change IsUnit (residue O (f.derivative.eval x))
    apply isUnit_iff_ne_zero.mpr
    simpa [f,derivative_pow] using simple
  obtain ⟨y,h,_⟩ := HenselianRing.is_henselian f m x root unit
  exact ⟨y,by simpa [f,IsRoot.def] using h⟩

theorem at_three [CharP (ResidueField O) 3] : ∃ r : O, r^2+1^2= -1 := by
  obtain ⟨r,hr⟩ := hensel (x:=(1:O)) (u:=0) (v:=2) (by
    have h : (3 : ResidueField O)=0 := CharP.cast_eq_zero _ 3
    simp only [map_one,map_zero,map_ofNat]
    linear_combination h) (by
    have h : (2 : ResidueField O) ≠ 0 := by
      exact mt (CharP.cast_eq_zero_iff _ 3 2).mp (by decide)
    simpa using h)
  exact ⟨r,by linear_combination hr⟩

theorem at_two [CharP (ResidueField O) 2] [Fintype (ResidueField O)]
    {d : ℕ} (size : Fintype.card (ResidueField O)=2^(2*d)) :
    ∃ r s : O, r^2+s^2= -1 := by
  classical
  have dvd : 3 ∣ Fintype.card (ResidueField O)ˣ := by
    rw [Fintype.card_units,size,pow_mul]
    exact (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ ((2:ℕ)^2)^d)).mp
      (by simpa using (show (1:ℕ) ≡ 2^2 [MOD 3] by decide).pow d)
  obtain ⟨z,ord⟩ := exists_prime_orderOf_dvd_card 3 dvd
  have neq : z.val≠1 := fun h => (by decide : (1:ℕ)≠3)
    ((orderOf_eq_one_iff.mpr (Units.ext h)).symm.trans ord)
  have e : z.val^2+z.val+1=0 := by
    have cube : z.val^3=1 := by rw [← Units.val_pow_eq_pow_val,← ord,pow_orderOf_eq_one]; rfl
    apply (mul_eq_zero.mp (show (z.val-1)*(z.val^2+z.val+1)=0 by linear_combination cube)).resolve_left
    exact sub_ne_zero.mpr neq
  obtain ⟨x,hx⟩ := residue_surjective (R:=O) z.val
  obtain ⟨y,hy⟩ := hensel (x:=x) (u:=1) (v:=1) (by simpa [hx] using e)
    (by simp [show (2 : ResidueField O)=0 from CharP.cast_eq_zero _ 2])
  exact ⟨y,y^2,by linear_combination (y^2-y+1)*hy⟩

def split (ι : K →+* L) (j : O →+* L) (r s : O) (eq : r^2+s^2= -1) :
    Split (-1:K) (-1) L where
  ι := ι
  r := j r
  s := j s
  rel := by simpa [sub_neg_eq_add] using congrArg j eq
  ha := by simp
  hb := by simp


/-- The local Hamilton table in the basis 1, i, j, ij. -/
def block (r s : O) (x : Fin 4 → O) : Mat O :=
  !![x 0+r*x 2-s*x 3,-x 1+s*x 2+r*x 3;
     x 1+s*x 2+r*x 3,x 0-r*x 2+s*x 3]

omit [IsLocalRing O] [HenselianRing O (maximalIdeal O)] in
theorem agrees (ι : K →+* L) (j : O →+* L) (r s : O) (eq : r^2+s^2= -1)
    (x : B (-1:K) (-1)) :
    (split ι j r s eq).matrix x =
      block (j r) (j s) ![ι x.re,ι x.imI,ι x.imJ,ι x.imK] := by
  change (split ι j r s eq).table x=_
  ext i l
  fin_cases i <;> fin_cases l <;> simp [Split.table,split,block] <;> ring

omit [IsLocalRing O] [HenselianRing O (maximalIdeal O)] in
theorem onto (r s : O) (eq : r^2+s^2= -1) (two : IsUnit (2:O)) :
    Function.Surjective (block r s) := by
  obtain ⟨u,hu⟩ := two
  let h := u.inv
  have half : 2*h=1 := hu ▸ u.val_inv
  intro m
  let y := m 0 0-m 1 1
  let z := m 0 1+m 1 0
  refine ⟨![h*(m 0 0+m 1 1),h*(m 1 0-m 0 1),-h*(r*y+s*z),h*(s*y-r*z)],?_⟩
  ext i l
  fin_cases i <;> fin_cases l <;> simp [block,y,z]
  · linear_combination -h*(m 0 0-m 1 1)*eq + m 0 0*half
  · linear_combination -h*(m 0 1+m 1 0)*eq + m 0 1*half
  · linear_combination -h*(m 0 1+m 1 0)*eq + m 1 0*half
  · linear_combination h*(m 0 0-m 1 1)*eq + m 1 1*half

theorem integral_three [CharP (ResidueField O) 3] (ι : K →+* L) (j : O →+* L) :
    ∃ (P : Split (-1:K) (-1) L) (r : O), P.ι=ι ∧ P.r=j r ∧ P.s=1 ∧
      Function.Surjective (block r 1) := by
  obtain ⟨r,e⟩ := at_three (O:=O)
  have two : IsUnit (2:O) := by
    rw [← residue_ne_zero_iff_isUnit,map_ofNat]
    exact mt (CharP.cast_eq_zero_iff _ 3 2).mp (by decide)
  exact ⟨split ι j r 1 e,r,rfl,rfl,map_one _,onto _ _ e two⟩

theorem place_two [CharP (ResidueField O) 2] [Fintype (ResidueField O)]
    {d : ℕ} (size : Fintype.card (ResidueField O)=2^(2*d))
    (ι : K →+* L) (j : O →+* L) (π : L)
    (nz : π ≠ 0) (nonunit : π⁻¹ ∉ j.range) (mem : π ∈ j.range) :
    ∃ P : GJTree.Place (-1:K) (-1) L, P.split.ι=ι ∧ P.R=j.range ∧ P.π=π := by
  obtain ⟨r,s,h⟩ := at_two size
  exact ⟨⟨split ι j r s h,j.range,π,nz,nonunit,mem⟩,rfl,rfl,rfl⟩

end
end MemoryProofs.GJHamilton

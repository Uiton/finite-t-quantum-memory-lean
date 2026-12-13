import MemoryProofs.CSSCubeStars
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.Filtration

namespace MemoryProofs.GJThree
open Matrix IsLocalRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

abbrev Mat (O : Type*) := Matrix (Fin 2) (Fin 2) O

private theorem expansion {A : Type*} [Ring A] (t : A) (p : ℕ) :
    ∃ z, (1+t)^p = 1+t*((p:A)+t*z) := by
  induction p with
  | zero => exact ⟨0,by simp⟩
  | succ p ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z+p+z*t,?_⟩
    rw [pow_succ,h,Nat.cast_succ]
    have e := Nat.cast_commute p t
    simp only [mul_add,add_mul,one_mul,mul_one,← mul_assoc]
    rw [mul_assoc t (p:A) t,e.eq]
    noncomm_ring

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsDomain O] [CharZero O]
  [CharP (ResidueField O) 3]

omit [IsDomain O] [CharZero O] in
theorem invertible (z : Mat O) (p : ℕ) (hp : ¬3 ∣ p) : IsUnit ((p:Mat O)+3*z) := by
  rw [Matrix.isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit, RingHom.map_det]
  have three : (3 : Mat (ResidueField O)) = 0 := by
    have e : (3 : ResidueField O)=0 := CharP.cast_eq_zero _ 3
    simpa using congrArg (Matrix.scalar (Fin 2)) e
  rw [map_add,map_natCast,map_mul,map_ofNat,three,zero_mul,add_zero]
  have ne : (p:ResidueField O) ≠ 0 := mt (CharP.cast_eq_zero_iff _ 3 p).mp hp
  have unit := (isUnit_iff_ne_zero.mpr ne).map (Matrix.scalar (Fin 2))
  rw [map_natCast] at unit
  exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero

omit [IsLocalRing O] [CharP (ResidueField O) 3] in
private theorem cancel_three (Y : Mat O) (h : 3*Y=0) : Y=0 := by
  ext i j
  have a := congrFun (congrFun h i) j
  rw [show (3 : Mat O)=1+1+1 by norm_num,add_mul,add_mul,one_mul] at a
  simp only [Matrix.add_apply,Matrix.zero_apply] at a
  exact (mul_eq_zero.mp (show (3:O)*Y i j=0 by linear_combination a)).resolve_left (by norm_num)

/-- In a mixed-characteristic integral splitting, a prime-order
element in 1 + 3M₂ must be the identity. The cubic term requires
a separate cancellation of one extra factor of three. -/
theorem prime_torsion (Y : Mat O) {p : ℕ} (hp : Nat.Prime p)
    (h : (1+3*Y)^p=1) : 1+3*Y=1 := by
  suffices Y=0 by simp [this]
  by_cases eq : p=3
  · subst p
    have a : 3*(3*(Y*(1+3*(Y+Y*Y))))=0 := by
      rw [← sub_eq_zero] at h
      convert h using 1
      noncomm_ring
    apply (show IsUnit (1+3*(Y+Y*Y)) by simpa using invertible (Y+Y*Y) 1 (by decide)).mul_right_cancel
    rw [zero_mul]
    exact cancel_three _ (cancel_three _ a)
  · obtain ⟨z,e⟩ := expansion (3*Y) p
    rw [e,add_eq_left, mul_assoc, mul_assoc] at h
    apply (invertible (Y*z) p (mt (hp.dvd_iff_eq (by decide)).mp eq)).mul_right_cancel
    rw [zero_mul]
    exact cancel_three _ h


section Reduction
variable (O : Type*) [CommRing O] [IsLocalRing O]
abbrev Factor (n : ℕ) := O ⧸ (maximalIdeal O)^n
def reduce (n : ℕ) : Mat O →+* Mat (Factor O n) := (Ideal.Quotient.mk _).mapMatrix

theorem reduce_eq (n : ℕ) (X : Mat O) :
    reduce O n X = 1 ↔ ∀ i j, (X-1) i j ∈ (maximalIdeal O)^n := by
  rw [← sub_eq_zero,← map_one (reduce O n),← map_sub]
  constructor
  · intro e i j
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun e i) j)
  · intro h
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i j)

theorem nested {m n : ℕ} (le : m ≤ n) {X : Mat O} (h : reduce O n X=1) :
    reduce O m X=1 := by
  exact (reduce_eq O m X).mpr fun i j =>
    Ideal.pow_le_pow_right le ((reduce_eq O n X).mp h i j)

theorem separated [IsNoetherianRing O] (X : Mat O) (h : ∀ n, reduce O n X=1) : X=1 := by
  apply sub_eq_zero.mp
  ext i j
  have e : (X-1) i j ∈ ⨅ n : ℕ, (maximalIdeal O)^n :=
    (Submodule.mem_iInf _).mpr fun n => (reduce_eq O n X).mp (h n) i j
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsPrime.ne_top' (I:=maximalIdeal O))] at e
  exact e

theorem finite_factor [IsNoetherianRing O] [Finite (ResidueField O)] (n : ℕ) :
    Finite (Factor O n) := by
  letI : Finite (O ⧸ maximalIdeal O) := ‹Finite (ResidueField O)›
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n

end Reduction

omit [IsDomain O] [CharZero O] [CharP (ResidueField O) 3] in
theorem first (unram : maximalIdeal O=Ideal.span {(3:O)}) (X : Mat O)
    (h : reduce O 1 X=1) : ∃ Y : Mat O, X=1+3*Y := by
  rw [reduce_eq, pow_one, unram] at h
  choose y hy using fun i j => Ideal.mem_span_singleton.mp (h i j)
  refine ⟨Matrix.of y,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  ext i j
  rw [hy,show (3 : Mat O)=1+1+1 by norm_num,add_mul,add_mul,one_mul]
  simp only [Matrix.add_apply,Matrix.of_apply]
  ring

theorem torsion_free (unram : maximalIdeal O=Ideal.span {(3:O)}) (X : Mat O)
    (h : reduce O 1 X=1) (fin : IsOfFinOrder X) : X=1 := by
  by_contra ne
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp ne)
  let Y := X^(orderOf X/p)
  have ord : orderOf Y=p := orderOf_pow_orderOf_div (orderOf_pos_iff.mpr fin).ne' dvd
  obtain ⟨Z,e⟩ := first unram Y (by simp [Y,map_pow,h])
  have pow : Y^p=1 := ord ▸ pow_orderOf_eq_one Y
  rw [e] at pow
  have id := e.trans (prime_torsion Z hp pow)
  exact hp.ne_one (ord.symm.trans (orderOf_eq_one_iff.mpr id))


section Levels
variable {R G : Type*} [CommRing R] [IsLocalRing R] [Group G]
  (ρ : G →* (Mat R)ˣ)

def reduction (n : ℕ) : G →* (Mat (Factor R n))ˣ :=
  (Units.map (reduce R n).toMonoidHom).comp ρ

abbrev level (n : ℕ) := (reduction ρ n).ker

theorem mem_level (n : ℕ) (g : G) :
    g ∈ level ρ n ↔ reduce R n (ρ g)=1 := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩

theorem level_le {m n : ℕ} (le : m ≤ n) : level ρ n ≤ level ρ m :=
  fun g h => (mem_level ρ m g).mpr (nested R le ((mem_level ρ n g).mp h))

theorem trivial_intersection [IsNoetherianRing R] (inj : Function.Injective ρ) :
    (⨅ n, level ρ n)=⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  change g=1
  apply inj
  rw [map_one]
  apply Units.ext
  exact separated R _ fun n => (mem_level ρ n g).mp (Subgroup.mem_iInf.mp hg n)

def deeper (m n : ℕ) := (reduction ρ n).comp (level ρ m).subtype

theorem finite_image [IsNoetherianRing R] [Finite (ResidueField R)] (m n : ℕ) :
    Finite (deeper ρ m n).range := by
  letI := finite_factor R n
  infer_instance

theorem deeper_kernel (m n : ℕ) (g : level ρ m) :
    (deeper ρ m n).rangeRestrict g = 1 ↔ g.val ∈ level ρ n := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩

end Levels

end
end MemoryProofs.GJThree

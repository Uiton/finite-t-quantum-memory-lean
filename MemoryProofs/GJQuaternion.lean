import MemoryProofs.GJThree
import Mathlib.Algebra.Quaternion

namespace MemoryProofs.GJQuaternion
open Matrix QuaternionAlgebra MemoryProofs.GJThree
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {K L : Type*} [Field K] [Field L] {a b : K}

abbrev B (a b : K) := QuaternionAlgebra K a 0 b

def nrd (x : B a b) : K :=
  x.re^2-a*x.imI^2-b*x.imJ^2+a*b*x.imK^2

theorem nrd_mul (x y : B a b) : nrd (x*y)=nrd x*nrd y := by
  simp only [nrd,QuaternionAlgebra.mul_re,QuaternionAlgebra.mul_imI,
    QuaternionAlgebra.mul_imJ,QuaternionAlgebra.mul_imK]
  ring

def normOne (a b : K) : Subgroup (B a b)ˣ where
  carrier := {x | nrd x.val=1}
  one_mem' := by simp [nrd]
  mul_mem' := by
    intro x y h k
    exact (nrd_mul x.val y.val).trans (by rw [show nrd x.val=1 from h,one_mul]; exact k)
  inv_mem' := by
    intro x h
    change nrd (↑(x⁻¹) : B a b)=1
    have e := nrd_mul x.val (↑(x⁻¹))
    rw [show nrd x.val=1 from h,one_mul,Units.mul_inv] at e
    rw [← e]
    simp [nrd]

/-- Local splitting parameters in a Hilbert-symbol presentation.
The second generator squares to b and anticommutes with the first. -/
structure Split (a b : K) (L : Type*) [Field L] where
  ι : K →+* L
  r : L
  s : L
  rel : r^2-ι a*s^2=ι b
  ha : a ≠ 0
  hb : b ≠ 0

namespace Split
variable (P : Split a b L)

def table (x : B a b) : Mat L :=
  !![P.ι x.re+P.r*P.ι x.imJ+P.ι a*P.s*P.ι x.imK,
    P.ι a*(P.ι x.imI-P.s*P.ι x.imJ-P.r*P.ι x.imK);
    P.ι x.imI+P.s*P.ι x.imJ+P.r*P.ι x.imK,
    P.ι x.re-P.r*P.ι x.imJ-P.ι a*P.s*P.ι x.imK]

theorem product (x y : B a b) : P.table (x*y)=P.table x*P.table y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [table,Matrix.mul_fin_two,← P.rel] <;> ring

def matrix : B a b →+* Mat L where
  toFun := P.table
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [table,Matrix.one_apply]
  map_mul' := P.product
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [table]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [table] <;> ring

theorem determinant (x : B a b) : (P.matrix x).det=P.ι (nrd x) := by
  change (P.table x).det=_
  simp [table,Matrix.det_fin_two,nrd,← P.rel]
  ring

theorem faithful [CharZero L] : Function.Injective P.matrix := by
  apply (injective_iff_map_eq_zero P.matrix).mpr
  intro x hx
  have h (i j : Fin 2) : P.table x i j=0 := congrFun (congrFun hx i) j
  have tl := h 0 0
  have tr := h 0 1
  have bl := h 1 0
  have br := h 1 1
  simp [table] at tl tr bl br
  have hb := (map_ne_zero P.ι).mpr P.hb
  have t : (2:L)≠0 := by norm_num
  have row : P.ι x.imI-P.s*P.ι x.imJ-P.r*P.ι x.imK=0 := tr.resolve_left P.ha
  ext
  · apply P.ι.injective
    rw [zero_re,map_zero]
    apply (mul_eq_zero.mp (show 2*P.ι x.re=0 by linear_combination tl+br)).resolve_left t
  · apply P.ι.injective
    rw [zero_imI,map_zero]
    exact (mul_eq_zero.mp (show 2*P.ι x.imI=0 by linear_combination row+bl)).resolve_left t
  · apply P.ι.injective
    rw [zero_imJ,map_zero]
    apply (mul_eq_zero.mp (show (2*P.ι b)*P.ι x.imJ=0 by
      rw [← P.rel]
      linear_combination P.r*tl-P.r*br-P.ι a*P.s*bl+P.ι a*P.s*row)).resolve_left (mul_ne_zero t hb)
  · apply P.ι.injective
    rw [zero_imK,map_zero]
    apply (mul_eq_zero.mp (show (2*P.ι b)*P.ι x.imK=0 by
      rw [← P.rel]
      linear_combination P.r*bl-P.r*row-P.s*tl+P.s*br)).resolve_left (mul_ne_zero t hb)

end Split

variable {O : Type*} [CommRing O]

/-- Each member of 'away' is the preimage of a local order outside
S and away from the place above 3. At 3 we use an integral splitting. -/
structure Arithmetic (a b : K) (L O : Type*) [Field L] [CommRing O] where
  split : Split a b L
  incl : O →+* L
  inj : Function.Injective incl
  away : Set (Subring (B a b))

namespace Arithmetic
variable (A : Arithmetic a b L O)

def ambient := Units.map A.split.matrix.toMonoidHom

def integral := Units.map
  (A.incl.mapMatrix : Mat O →+* Mat L).toMonoidHom

theorem integral_inj : Function.Injective A.integral := by
  apply Units.map_injective
  intro X Y e
  ext i j
  exact A.inj (congrFun (congrFun e i) j)

def group : Subgroup (B a b)ˣ where
  carrier := {g | g ∈ normOne a b ∧ A.ambient g ∈ A.integral.range ∧
    ∀ M ∈ A.away, g.val ∈ M ∧ g.inv ∈ M}
  one_mem' := ⟨(normOne a b).one_mem,by rw [map_one]; exact Subgroup.one_mem _,
    fun M _ => ⟨M.one_mem,M.one_mem⟩⟩
  mul_mem' := by
    rintro x y ⟨hx,x3,mx⟩ ⟨hy,y3,my⟩
    exact ⟨(normOne a b).mul_mem hx hy,by rw [map_mul]; exact Subgroup.mul_mem _ x3 y3,
      fun M hm => ⟨M.mul_mem (mx M hm).1 (my M hm).1,M.mul_mem (my M hm).2 (mx M hm).2⟩⟩
  inv_mem' := by
    rintro x ⟨hx,x3,mx⟩
    exact ⟨(normOne a b).inv_mem hx,by rw [map_inv]; exact Subgroup.inv_mem _ x3,
      fun M hm => ⟨(mx M hm).2,(mx M hm).1⟩⟩

def atThree : A.group →* (Mat O)ˣ :=
  (MonoidHom.ofInjective A.integral_inj).symm.toMonoidHom.comp
    ((A.ambient.comp A.group.subtype).codRestrict _ (fun g => g.property.2.1))

theorem recover (g : A.group) : A.integral (A.atThree g)=A.ambient g := by
  let e := MonoidHom.ofInjective A.integral_inj
  exact congrArg Subtype.val (e.apply_symm_apply ⟨A.ambient g,g.property.2.1⟩)

theorem injective [CharZero L] : Function.Injective A.atThree := by
  intro g h eq
  apply Subtype.ext
  apply (show Function.Injective A.ambient from Units.map_injective A.split.faithful)
  rw [← A.recover g,← A.recover h,eq]

variable [IsLocalRing O]

abbrev Gamma (n : ℕ) := level A.atThree n

theorem equation (n : ℕ) (g : A.group) :
    g ∈ A.Gamma n ↔ ∀ i j, ((A.atThree g).val-1) i j ∈ (IsLocalRing.maximalIdeal O)^n :=
  (mem_level A.atThree n g).trans (reduce_eq O n _)

theorem tower [CharZero L] [IsNoetherianRing O] :
    (⨅ n, A.Gamma n)=⊥ := trivial_intersection A.atThree A.injective

theorem no_torsion [CharZero L] [IsDomain O] [CharZero O]
    [CharP (IsLocalRing.ResidueField O) 3]
    (unram : IsLocalRing.maximalIdeal O=Ideal.span {(3:O)}) {n : ℕ} (hn : 1 ≤ n)
    (g : A.Gamma n) {k : ℕ} (pos : 0 < k) (pow : g^k=1) : g=1 := by
  have h := (mem_level A.atThree 1 g.val).mp (level_le A.atThree hn g.property)
  apply Subtype.ext
  apply A.injective
  rw [Subgroup.coe_one,map_one]
  apply Units.ext
  apply torsion_free unram _ h
  have e : (A.atThree g.val)^k=1 := by
    rw [← map_pow,← Subgroup.coe_pow,pow,Subgroup.coe_one,map_one]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,pos,by rw [← Units.val_pow_eq_pow_val,e]; rfl⟩

end Arithmetic

end
end MemoryProofs.GJQuaternion

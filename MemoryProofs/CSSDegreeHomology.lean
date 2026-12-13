import MemoryProofs.CSSMatrixDegree
import Mathlib.LinearAlgebra.Dimension.RankNullity

namespace MemoryProofs.CSSDegreeHomology
open Matrix CSSMatrixDegree LinearMap
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000

section Slice
variable {R X Y Z : Type*} [Semiring R]

abbrev Layer {T : Type*} (r : T → ℤ) (j : ℤ) := {x : T // r x=j}

def slice (M : Matrix X Y R) (r : X → ℤ) (s : Y → ℤ) (i j : ℤ) :
    Matrix (Layer r i) (Layer s j) R := M.submatrix Subtype.val Subtype.val

/-- All intermediary indices in the multiplication lie in one layer. -/
theorem slice_mul [Fintype Y] (M : Matrix X Y R) (N : Matrix Y Z R)
    (r : X → ℤ) {s : Y → ℤ} {t : Z → ℤ} (i j k : ℤ) {offset : ℤ}
    (hN : HasDegree N s t offset) (h : k+offset=j) :
    slice (M*N) r t i k=slice M r s i j * slice N s t j k := by
  ext x z
  simp only [slice,Matrix.submatrix_apply,Matrix.mul_apply]
  let p : Y → Prop := fun y => s y=j
  have e := Finset.sum_subtype (p:=fun y => s y=j) (F:=inferInstanceAs (Fintype (Layer s j))) (Finset.univ.filter p)
    (fun y => by simp only [Finset.mem_filter,Finset.mem_univ,true_and,p])
    (fun y => M x.val y*N y z.val)
  rw [← e]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro y hy ne
  have nz : N y z.val=0 := Classical.byContradiction (fun v => by
    have e : s y=t z.val+offset := hN y z.val v
    exact ne (Finset.mem_filter.mpr ⟨hy,e.trans (by rw [z.property,h])⟩))
  rw [nz,mul_zero]

end Slice

section Quotient
variable {F X V W X' V' W' : Type*} [Field F] [CharP F 2]
  [AddCommGroup X] [Module F X] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup X'] [Module F X'] [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module F W']

structure Window (F X V W : Type*) [Field F]
    [AddCommGroup X] [Module F X] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] where
  up : X →ₗ[F] V
  down : V →ₗ[F] W
  square : down.comp up=0

variable (C : Window F X V W) (D : Window F X' V' W')

def intoCycles : X →ₗ[F] ker C.down :=
  LinearMap.codRestrict _ C.up (fun v => by
    rw [mem_ker]
    exact congrFun (congrArg DFunLike.coe C.square) v)

abbrev Homology := ker C.down ⧸ LinearMap.range (intoCycles C)

structure ChainMap where
  plus : X →ₗ[F] X'
  mid : V →ₗ[F] V'
  minus : W →ₗ[F] W'
  upper_comm : D.up.comp plus=mid.comp C.up
  lower_comm : D.down.comp mid=minus.comp C.down

def mapCycles (f : ChainMap C D) : ker C.down →ₗ[F] ker D.down :=
  LinearMap.codRestrict _ (f.mid.comp (ker C.down).subtype) (fun z => by
    rw [mem_ker]
    have hz : C.down z.val=0 := z.property
    change D.down (f.mid z.val)=0
    rw [← LinearMap.comp_apply,f.lower_comm,LinearMap.comp_apply,hz,map_zero])

def mapHomology (f : ChainMap C D) : Homology C →ₗ[F] Homology D :=
  (LinearMap.range (intoCycles C)).mapQ (LinearMap.range (intoCycles D))
    (mapCycles C D f) (by
      rintro z ⟨w,rfl⟩
      refine ⟨f.plus w,Subtype.ext ?_⟩
      change D.up (f.plus w)=f.mid (C.up w)
      exact congrFun (congrArg DFunLike.coe f.upper_comm) w)

theorem cycle_composite (f : ChainMap C D) (g : ChainMap D C)
    (u : V →ₗ[F] X) (l : W →ₗ[F] V)
    (s : C.up.comp u+l.comp C.down=LinearMap.id+g.mid.comp f.mid) :
    (mapHomology D C g).comp (mapHomology C D f)=LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨z,rfl⟩ := (LinearMap.range (intoCycles C)).mkQ_surjective q
  let v := mapCycles D C g (mapCycles C D f z)
  let w := intoCycles C (u z.val)
  have hz : C.down z.val=0 := z.property
  have eq : w=z+v := by
    apply Subtype.ext
    have h := congrFun (congrArg DFunLike.coe s) z.val
    change C.up (u z.val)+l (C.down z.val)=z.val+g.mid (f.mid z.val) at h
    rw [hz,map_zero,add_zero] at h
    exact h
  let q₀ := (LinearMap.range (intoCycles C)).mkQ
  have hw : q₀ w=0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨_,rfl⟩
  have vq := congrArg q₀ eq
  rw [hw,map_add] at vq
  have twice : q₀ z + q₀ z = 0 := by
    rw [← two_smul F,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_smul]
  change q₀ v=q₀ z
  calc
    q₀ v = (q₀ z+q₀ z)+q₀ v := by rw [twice,zero_add]
    _ = q₀ z := by rw [add_assoc,← vq,add_zero]

def homologyEquiv (f : ChainMap C D) (g : ChainMap D C)
    (u : V →ₗ[F] X) (l : W →ₗ[F] V) (u' : V' →ₗ[F] X') (l' : W' →ₗ[F] V')
    (s : C.up.comp u+l.comp C.down=LinearMap.id+g.mid.comp f.mid)
    (t : D.up.comp u'+l'.comp D.down=LinearMap.id+f.mid.comp g.mid) :
    Homology C ≃ₗ[F] Homology D :=
  LinearEquiv.ofLinear (mapHomology C D f) (mapHomology D C g)
    (cycle_composite D C g f u' l' t) (cycle_composite C D f g u l s)


omit [CharP F 2] in
theorem finrank_formula [Module.Finite F X] [Module.Finite F V] :
    Module.finrank F (Homology C) + Module.finrank F (LinearMap.range C.up) +
      Module.finrank F (LinearMap.range C.down) = Module.finrank F V := by
  have equal : LinearMap.ker (intoCycles C)=LinearMap.ker C.up := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext h
  have hq := (LinearMap.range (intoCycles C)).finrank_quotient_add_finrank
  have hd := C.down.finrank_range_add_finrank_ker
  have hu := C.up.finrank_range_add_finrank_ker
  have hi := (intoCycles C).finrank_range_add_finrank_ker
  rw [equal] at hi
  change Module.finrank F (Homology C) + Module.finrank F (LinearMap.range (intoCycles C)) =
    Module.finrank F (LinearMap.ker C.down) at hq
  omega

end Quotient

section MatrixWindows
variable {F X Y : Type*} [Field F] [CharP F 2]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (r : X → ℤ) (s : Y → ℤ) (j : ℤ)

def matrixWindow (d : Matrix X X F) (hd : HasDegree d r r (-1)) (sq : d*d=0) :
    Window F (Layer r (j+1) → F) (Layer r j → F) (Layer r (j-1) → F) where
  up := Matrix.toLin' (slice d r r j (j+1))
  down := Matrix.toLin' (slice d r r (j-1) j)
  square := by
    rw [← Matrix.toLin'_mul,← slice_mul d d r (j-1) j (j+1) hd (by omega),sq]
    exact map_zero Matrix.toLin'

omit [CharP F 2] [DecidableEq X] [DecidableEq Y] in
theorem slice_chain (d : Matrix X X F) (e : Matrix Y Y F) (f : Matrix Y X F)
    (hd : HasDegree d r r (-1)) (hf : HasDegree f s r 0) (c : e*f=f*d) (i k : ℤ) (ik : k+(-1)=i) :
    slice e s s i k * slice f s r k k =
      slice f s r i i * slice d r r i k := by
  rw [← slice_mul e f s i k k hf (by omega),
    ← slice_mul f d s i i k hd ik,c]

def matrixChain (d : Matrix X X F) (e : Matrix Y Y F) (f : Matrix Y X F)
    (hd : HasDegree d r r (-1)) (he : HasDegree e s s (-1)) (hf : HasDegree f s r 0)
    (sq : d*d=0) (sq' : e*e=0) (c : e*f=f*d) :
    ChainMap (matrixWindow r j d hd sq) (matrixWindow s j e he sq') where
  plus := Matrix.toLin' (slice f s r (j+1) (j+1))
  mid := Matrix.toLin' (slice f s r j j)
  minus := Matrix.toLin' (slice f s r (j-1) (j-1))
  upper_comm := by
    change (Matrix.toLin' (slice e s s j (j+1))).comp (Matrix.toLin' (slice f s r (j+1) (j+1))) =
      (Matrix.toLin' (slice f s r j j)).comp (Matrix.toLin' (slice d r r j (j+1)))
    rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul]
    exact congrArg Matrix.toLin' (slice_chain r s d e f hd hf c j (j+1) (by omega))
  lower_comm := by
    change (Matrix.toLin' (slice e s s (j-1) j)).comp (Matrix.toLin' (slice f s r j j)) =
      (Matrix.toLin' (slice f s r (j-1) (j-1))).comp (Matrix.toLin' (slice d r r (j-1) j))
    rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,slice_chain r s d e f hd hf c (j-1) j (by omega)]

omit [CharP F 2] [DecidableEq Y] in
theorem slice_homotopy (d : Matrix X X F) (h : Matrix X X F) (f : Matrix Y X F) (g : Matrix X Y F)
    (hd : HasDegree d r r (-1)) (hh : HasDegree h r r 1) (hf : HasDegree f s r 0)
    (eq : d*h+h*d=1+g*f) :
    slice d r r j (j+1) * slice h r r (j+1) j +
      slice h r r j (j-1) * slice d r r (j-1) j =
        1 + slice g r s j j * slice f s r j j := by
  rw [← slice_mul d h r j (j+1) j hh rfl,← slice_mul h d r j (j-1) j hd (by omega),
    ← slice_mul g f r j j j hf (by omega)]
  have h' := congrArg (fun M : Matrix X X F => slice M r r j j) eq
  change slice (d*h) r r j j + slice (h*d) r r j j =
    (1 : Matrix X X F).submatrix Subtype.val Subtype.val + slice (g*f) r r j j at h'
  rw [Matrix.submatrix_one _ Subtype.val_injective] at h'
  exact h'

/-- Degreewise homology of a pair with explicit homogeneous transfers
and homotopies, using the kernels and images of adjacent maps. -/
def matrixEquivalence (d : Matrix X X F) (e : Matrix Y Y F)
    (f : Matrix Y X F) (g : Matrix X Y F) (h : Matrix X X F) (k : Matrix Y Y F)
    (hd : HasDegree d r r (-1)) (he : HasDegree e s s (-1))
    (hf : HasDegree f s r 0) (hg : HasDegree g r s 0)
    (hh : HasDegree h r r 1) (hk : HasDegree k s s 1)
    (sq : d*d=0) (sq' : e*e=0) (fc : e*f=f*d) (gc : d*g=g*e)
    (ha : d*h+h*d=1+g*f) (hb : e*k+k*e=1+f*g) :
    Homology (matrixWindow r j d hd sq) ≃ₗ[F] Homology (matrixWindow s j e he sq') := by
  refine homologyEquiv _ _ (matrixChain r s j d e f hd he hf sq sq' fc)
    (matrixChain s r j e d g he hd hg sq' sq gc)
    (Matrix.toLin' (slice h r r (j+1) j)) (Matrix.toLin' (slice h r r j (j-1)))
    (Matrix.toLin' (slice k s s (j+1) j)) (Matrix.toLin' (slice k s s j (j-1))) ?_ ?_
  · change (Matrix.toLin' (slice d r r j (j+1))).comp (Matrix.toLin' (slice h r r (j+1) j)) +
      (Matrix.toLin' (slice h r r j (j-1))).comp (Matrix.toLin' (slice d r r (j-1) j)) =
      1 + (Matrix.toLin' (slice g r s j j)).comp (Matrix.toLin' (slice f s r j j))
    rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,← Matrix.toLin'_mul,← map_add,
      slice_homotopy r s j d h f g hd hh hf ha,map_add,Matrix.toLin'_one]
    rfl
  · change (Matrix.toLin' (slice e s s j (j+1))).comp (Matrix.toLin' (slice k s s (j+1) j)) +
      (Matrix.toLin' (slice k s s j (j-1))).comp (Matrix.toLin' (slice e s s (j-1) j)) =
      1 + (Matrix.toLin' (slice f s r j j)).comp (Matrix.toLin' (slice g r s j j))
    rw [← Matrix.toLin'_mul,← Matrix.toLin'_mul,← Matrix.toLin'_mul,← map_add,
      slice_homotopy s r j e k g f he hk hg hb,map_add,Matrix.toLin'_one]
    rfl

end MatrixWindows

end
end MemoryProofs.CSSDegreeHomology

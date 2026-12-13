import MemoryProofs.CSSFlagGeometry

namespace MemoryProofs.CSSMatrixDegree
open Matrix CSSFlagContraction
open scoped BigOperators Kronecker
set_option autoImplicit false
set_option maxHeartbeats 1250000

section Support
variable {R X Y Z U V : Type*} [Semiring R]

/-- A nonzero matrix entry connects degrees with the specified offset. -/
def HasDegree (M : Matrix X Y R) (rx : X → ℤ) (ry : Y → ℤ) (k : ℤ) : Prop :=
  ∀ x y, M x y≠0 → rx x=ry y+k

namespace HasDegree

theorem zero (rx : X → ℤ) (ry : Y → ℤ) (k : ℤ) :
    HasDegree (0 : Matrix X Y R) rx ry k := fun _ _ h => (h rfl).elim

theorem one [DecidableEq X] (r : X → ℤ) : HasDegree (1 : Matrix X X R) r r 0 := by
  intro x y h
  by_cases e : x=y
  · simp [e]
  · exact (h (Matrix.one_apply_ne e)).elim

theorem add {M N : Matrix X Y R} {rx : X → ℤ} {ry : Y → ℤ} {k : ℤ}
    (hM : HasDegree M rx ry k) (hN : HasDegree N rx ry k) :
    HasDegree (M+N) rx ry k := by
  intro x y nz
  by_cases h : M x y=0
  · apply hN
    intro e
    exact nz (by rw [Matrix.add_apply,h,e,add_zero])
  · exact hM x y h

theorem nonzero_factor [Fintype Y] (M : Matrix X Y R) (N : Matrix Y Z R)
    (x : X) (z : Z) (nz : (M*N) x z≠0) :
    ∃ y, M x y≠0 ∧ N y z≠0 := by
  classical
  by_contra h
  apply nz
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases e : M x y=0
  · rw [e,zero_mul]
  · have e' : N y z=0 := by
      by_contra h'
      exact h ⟨y,e,h'⟩
    rw [e',mul_zero]

theorem mul [Fintype Y] {M : Matrix X Y R} {N : Matrix Y Z R}
    {rx : X → ℤ} {ry : Y → ℤ} {rz : Z → ℤ} {k l : ℤ}
    (hM : HasDegree M rx ry k) (hN : HasDegree N ry rz l) :
    HasDegree (M*N) rx rz (k+l) := by
  intro x z nz
  obtain ⟨y,hy,hz⟩ := nonzero_factor M N x z nz
  have a := hM x y hy
  have b := hN y z hz
  omega

theorem transpose {M : Matrix X Y R} {rx : X → ℤ} {ry : Y → ℤ} {k : ℤ}
    (h : HasDegree M rx ry k) : HasDegree Mᵀ ry rx (-k) := by
  intro x y nz
  have e := h y x nz
  omega

theorem submatrix {M : Matrix X Y R} {rx : X → ℤ} {ry : Y → ℤ} {k : ℤ}
    (h : HasDegree M rx ry k) (a : U → X) (b : V → Y) :
    HasDegree (M.submatrix a b) (rx ∘ a) (ry ∘ b) k :=
  fun x y nz => h (a x) (b y) nz

theorem sum {ι : Type*} (s : Finset ι) {M : ι → Matrix X Y R}
    {rx : X → ℤ} {ry : Y → ℤ} {k : ℤ} (h : ∀ i ∈ s, HasDegree (M i) rx ry k) :
    HasDegree (∑ i ∈ s,M i) rx ry k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (R:=R) rx ry k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem pow_zero_degree [Fintype X] [DecidableEq X] {M : Matrix X X R} {r : X → ℤ}
    (h : HasDegree M r r 0) (j : ℕ) : HasDegree (M^j) r r 0 := by
  induction j with
  | zero => simpa only [pow_zero] using one (R:=R) r
  | succ j ih => simpa only [pow_succ,add_zero] using ih.mul h

theorem kron {M : Matrix X Y R} {N : Matrix U V R}
    {rx : X → ℤ} {ry : Y → ℤ} {ru : U → ℤ} {rv : V → ℤ} {k l : ℤ}
    (hM : HasDegree M rx ry k) (hN : HasDegree N ru rv l) :
    HasDegree (M ⊗ₖ N) (fun x => rx x.1+ru x.2) (fun y => ry y.1+rv y.2) (k+l) := by
  intro x y nz
  change M x.1 y.1*N x.2 y.2≠0 at nz
  have a := hM x.1 y.1 (fun h => nz (by rw [h,zero_mul]))
  have b := hN x.2 y.2 (fun h => nz (by rw [h,mul_zero]))
  change rx x.1+ru x.2=ry y.1+rv y.2+(k+l)
  omega

theorem block {T : Type*} [DecidableEq T] {P Q : T → Type*}
    {M : ∀ t, Matrix (P t) (Q t) R}
    {rx : ∀ t, P t → ℤ} {ry : ∀ t, Q t → ℤ} {k : ℤ}
    (h : ∀ t, HasDegree (M t) (rx t) (ry t) k) :
    HasDegree (blockDiagonal' M) (fun x => rx x.1 x.2) (fun y => ry y.1 y.2) k := by
  rintro ⟨a,x⟩ ⟨b,y⟩ nz
  by_cases e : a=b
  · subst b
    rw [blockDiagonal'_apply_eq] at nz
    exact h a x y nz
  · exact (nz (blockDiagonal'_apply_ne _ _ _ e)).elim

end HasDegree
end Support

section Contractions
variable {R X Y U V : Type*} [CommRing R] [CharP R 2]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]

/-- Local differential and contracting homotopy shift opposite ways.
The retained coordinates lie in grade zero. -/
structure Exact (C : Data R X Y) (r : X → ℤ) : Prop where
  d : HasDegree C.d r r 1
  h : HasDegree C.h r r (-1)
  i : HasDegree C.i r (fun _ => 0) 0

namespace Exact

omit [CharP R 2] in
theorem p {C : Data R X Y} {r : X → ℤ} (a : Exact C r) :
    HasDegree C.p (fun _ => 0) r 0 := by
  have dd : HasDegree (C.d*C.h+C.h*C.d) r r 0 :=
    (show HasDegree (C.d*C.h) r r 0 from a.d.mul a.h).add
      (show HasDegree (C.h*C.d) r r 0 from a.h.mul a.d)
  have z : HasDegree (C.i*C.p) r r 0 := by
    intro x y nz
    by_cases e : x=y
    · simp [e]
    · have t : (C.d*C.h+C.h*C.d) x y≠0 := by
        rw [C.contract,Matrix.add_apply,Matrix.one_apply_ne e,zero_add]
        exact nz
      exact dd x y t
  intro x y nz
  have h' : (C.p*(C.i*C.p)) x y≠0 := by
    rw [← Matrix.mul_assoc,C.retract,Matrix.one_mul]
    exact nz
  obtain ⟨w,hp,hw⟩ := HasDegree.nonzero_factor _ _ x y h'
  obtain ⟨t,hi,_⟩ := HasDegree.nonzero_factor _ _ w y hw
  have r0 := a.i w t hi
  have e := z w y hw
  change r w=0 at r0
  change 0=r y+0
  omega

theorem tensor {C : Data R X Y} {D : Data R U V} {r : X → ℤ} {s : U → ℤ}
    (a : Exact C r) (b : Exact D s) :
    Exact (CSSFlagContraction.tensor C D) (fun x => r x.1+s x.2) := by
  refine ⟨?_,?_,?_⟩
  · exact (show HasDegree (C.d ⊗ₖ (1 : Matrix U U R)) _ _ 1 from a.d.kron (HasDegree.one s)).add
      (show HasDegree ((1 : Matrix X X R) ⊗ₖ D.d) _ _ 1 from (HasDegree.one r).kron b.d)
  · exact (show HasDegree (C.h ⊗ₖ (1 : Matrix U U R)) _ _ (-1) from a.h.kron (HasDegree.one s)).add
      (show HasDegree ((C.i*C.p) ⊗ₖ D.h) _ _ (-1) from (a.i.mul a.p).kron b.h)
  · exact a.i.kron b.i

theorem coefficients : Exact (CSSFlagContraction.coefficients R X) (fun _ => 0) :=
  ⟨HasDegree.zero _ _ _,HasDegree.zero _ _ _,HasDegree.one _⟩

end Exact
end Contractions
end MemoryProofs.CSSMatrixDegree

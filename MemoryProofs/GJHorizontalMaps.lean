import MemoryProofs.GJVerticalMatrix

namespace MemoryProofs.GJHorizontalMaps
open Matrix GJCubical CSSFlagContraction GJFlagRetraction GJHorizontalFiber GJFaceFlags
open GJBase GJFaces GJFaceGeometry NumberField
open scoped Classical BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

variable {F : Type*} [Field F] [CharP F 2]

theorem interval_i (s : Option Bool) (j : Fin 1) :
    (cellInterval F).i s j = if s≠none then 1 else 0 := by
  fin_cases j
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

theorem interval_p (s : Option Bool) (j : Fin 1) :
    (cellInterval F).p j s = if s=some false then 1 else 0 := by
  fin_cases j
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

theorem cube_i (m : ℕ) (s : Cube m) (j : Fin 1) :
    (contract F m).i s j = if ∀ k, s k≠none then 1 else 0 := by
  induction m generalizing j with
  | zero =>
    rw [if_pos (fun k => k.elim0)]
    change (1 : Matrix (Fin 1) (Fin 1) F) _ _=1
    simp only [Matrix.one_apply,if_pos (Subsingleton.elim _ _)]
  | succ m ih =>
    change (cellInterval F).i (s 0) (unitPair j).1 *
      (contract F m).i ((tailEquiv m s).2) (unitPair j).2 = _
    rw [interval_i,ih,if_congr Fin.forall_fin_succ rfl rfl]
    change (if s 0≠none then 1 else 0) * (if ∀ k : Fin m, s k.succ≠none then 1 else 0)=_
    by_cases h : s 0=none <;> by_cases e : ∀ k : Fin m, s k.succ≠none <;> simp [h,e]

theorem cube_p (m : ℕ) (s : Cube m) (j : Fin 1) :
    (contract F m).p j s = if s=(fun _ => some false) then 1 else 0 := by
  induction m generalizing j with
  | zero =>
    rw [if_pos (show s=(fun _ => some false) from Subsingleton.elim _ _)]
    change (1 : Matrix (Fin 1) (Fin 1) F) _ _=1
    simp only [Matrix.one_apply,if_pos (Subsingleton.elim _ _)]
  | succ m ih =>
    change (cellInterval F).p (unitPair j).1 (s 0) *
      (contract F m).p (unitPair j).2 ((tailEquiv m s).2) = _
    rw [interval_p,ih]
    have he : s=(fun _ => some false) ↔ s 0=some false ∧ ∀ k : Fin m, s k.succ=some false := by
      rw [funext_iff,Fin.forall_fin_succ]
    have ht : (tailEquiv m s).2=(fun _ => some false) ↔ ∀ k : Fin m, s k.succ=some false :=
      funext_iff
    rw [if_congr he rfl rfl,if_congr ht rfl rfl]
    by_cases h : s 0=some false <;> by_cases e : ∀ k : Fin m, s k.succ=some false <;> simp [h,e]

theorem arbitrary_i {J : Type*} [Fintype J] [DecidableEq J] (s : J → Option Bool) (j : Fin 1) :
    (arbitrary F J).i s j=if ∀ k, s k≠none then 1 else 0 := by
  change (contract F _).i (chart J s) j=_
  rw [cube_i]
  apply if_congr _ rfl rfl
  constructor
  · intro h k
    simpa [chart] using h (Fintype.equivFin J k)
  · intro h k
    exact h ((Fintype.equivFin J).symm k)

theorem arbitrary_p {J : Type*} [Fintype J] [DecidableEq J] (s : J → Option Bool) (j : Fin 1) :
    (arbitrary F J).p j s=if s=(fun _ => some false) then 1 else 0 := by
  change (contract F _).p j (chart J s)=_
  rw [cube_p]
  refine if_congr ⟨fun h => (chart J).injective (h.trans rfl),fun h => h ▸ rfl⟩ rfl rfl

section Quotient

open GJHorizontal (vertical)
attribute [local instance] GJFlagRetraction.coordsFintype GJFlagRetraction.retainedFintype
  GJFlagRetraction.coordsDecidableEq GJFlagRetraction.retainedDecidableEq

universe u w v
variable {K : Type u} {I : Type w} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (S : Table A ev n → Type v)

def retainedEquiv : Retained A ev (n:=n) S ≃ Sigma S where
  toFun x := ⟨x.1,x.2.2⟩
  invFun x := ⟨x.1,0,x.2⟩
  left_inv := by rintro ⟨q,j,t⟩; fin_cases j; rfl
  right_inv := by rintro ⟨q,t⟩; rfl

def above (x : Coords A ev (n:=n) S) : Sigma S := ⟨x.1,x.2.2⟩

def below (x : Coords A ev (n:=n) S) : Table A ev n := (subface A ev x.1 x.2.1).val

def base (x : Coords A ev (n:=n) S) : Retained A ev (n:=n) S :=
  (retainedEquiv A ev S).symm (above A ev S x)

theorem below_rank (q : Table A ev n) (s : Free A ev q → Option Bool) :
    rank A ev (subface A ev q s).val=0 ↔ ∀ i, s i≠none := by
  rw [rank_chart]
  constructor
  · intro h i hi
    have le := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => Nat.zero_le (edgeGrade (s k)))
      (Finset.mem_univ i)
    rw [h,edgeGrade,if_pos hi] at le
    omega
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    simp [edgeGrade,h i]

variable [Fintype (Table A ev n)] [∀ q, Fintype (S q)]

theorem includes (x : Coords A ev (n:=n) S) (y : Retained A ev (n:=n) S) :
    (contraction A ev S F).i x y =
      if rank A ev (below A ev S x)=0 ∧ base A ev S x=y then 1 else 0 := by
  rcases x with ⟨q,s,a⟩
  rcases y with ⟨r,j,b⟩
  have hx : rank A ev (below A ev S ⟨q,s,a⟩)=0 ↔ ∀ i, s i≠none := below_rank A ev q s
  change blockDiagonal' (fun q : Table A ev n => (atFace A ev q F (S q)).i)
    ⟨q,s,a⟩ ⟨r,j,b⟩ = _
  by_cases h : q=r
  · subst r
    fin_cases j
    rw [blockDiagonal'_apply_eq]
    change (arbitrary F (Free A ev q)).i s 0 * (1 : Matrix (S q) (S q) F) a b=_
    rw [arbitrary_i,← if_congr hx rfl rfl]
    have e : base A ev S ⟨q,s,a⟩=(⟨q,0,b⟩ : Retained A ev S) ↔ a=b := by
      constructor
      · intro hx
        exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp hx).2)
      · rintro rfl
        rfl
    have z (b' : Fin 1) : base A ev S ⟨q,s,a⟩=(⟨q,b',b⟩ : Retained A ev S) ↔ a=b := by
      have hz : b'=0 := Subsingleton.elim _ _
      rw [hz]
      exact e
    simp only [z]
    by_cases hab : a=b <;> simp [Matrix.one_apply,hab]
  · rw [blockDiagonal'_apply_ne _ _ _ h]
    have ne : base A ev S ⟨q,s,a⟩≠⟨r,j,b⟩ := fun e => h (congrArg Sigma.fst e)
    simp [ne]

theorem projects (x : Coords A ev (n:=n) S) (y : Retained A ev (n:=n) S) :
    (contraction A ev S F).p y x =
      if x.2.1=(fun _ => some false) ∧ base A ev S x=y then 1 else 0 := by
  rcases x with ⟨q,s,a⟩
  rcases y with ⟨r,j,b⟩
  change blockDiagonal' (fun q : Table A ev n => (atFace A ev q F (S q)).p)
    ⟨r,j,b⟩ ⟨q,s,a⟩ = _
  by_cases h : q=r
  · subst r
    fin_cases j
    rw [blockDiagonal'_apply_eq]
    change (arbitrary F (Free A ev q)).p 0 s * (1 : Matrix (S q) (S q) F) b a=_
    rw [arbitrary_p]
    have e : base A ev S ⟨q,s,a⟩=(⟨q,0,b⟩ : Retained A ev S) ↔ a=b := by
      constructor
      · intro hx
        exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp hx).2)
      · rintro rfl
        rfl
    have z (b' : Fin 1) : base A ev S ⟨q,s,a⟩=(⟨q,b',b⟩ : Retained A ev S) ↔ a=b := by
      have hz : b'=0 := Subsingleton.elim _ _
      rw [hz]
      exact e
    simp only [z]
    by_cases hab : a=b <;> simp [Matrix.one_apply,hab,eq_comm]
  · rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm h)]
    have ne : base A ev S ⟨q,s,a⟩≠⟨r,j,b⟩ := fun e => h (congrArg Sigma.fst e)
    simp [ne]

omit [Fintype (Table A ev n)] [∀ q, Fintype (S q)] in
theorem flag_identifies (x y : Coords A ev (n:=n) S)
    (hl : below A ev S x=below A ev S y) (hu : above A ev S x=above A ev S y) : x=y :=
  (flags A ev S).injective (Subtype.ext (Prod.ext hl hu))

omit [CharP F 2] [Fintype (Table A ev n)] [∀ q, Fintype (S q)] in
theorem vertical_entry (D : Matrix (Sigma S) (Sigma S) F) (x y : Coords A ev (n:=n) S) :
    verticalChart A ev S F D x y =
      if below A ev S x=below A ev S y then D (above A ev S x) (above A ev S y) else 0 := rfl

def withLower (q : Table A ev n) (p : Table A ev n) (hp : Below A ev p q) (v : S q) :
    Coords A ev (n:=n) S :=
  (flags A ev S).symm ⟨(p,⟨q,v⟩),hp⟩

omit [Fintype (Table A ev n)] [∀ q, Fintype (S q)] in
theorem withLower_spec (q p : Table A ev n) (hp : Below A ev p q) (v : S q) :
    below A ev S (withLower A ev S q p hp v)=p ∧
    above A ev S (withLower A ev S q p hp v)=⟨q,v⟩ := by
  have e := (flags A ev S).apply_symm_apply ⟨(p,⟨q,v⟩),hp⟩
  exact ⟨congrArg (fun x => x.val.1) e,congrArg (fun x => x.val.2) e⟩

/-- The restriction of the vertical differential to the horizontal
inclusion is exactly the one on the upper stalks. -/
theorem includes_chain (D : Matrix (Sigma S) (Sigma S) F)
    (support : ∀ q p, D q p≠0 → Step A ev q.1 p.1) :
    verticalChart A ev S F D * (contraction A ev S F).i =
      (contraction A ev S F).i * D.submatrix (retainedEquiv A ev S) (retainedEquiv A ev S) := by
  ext x y
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let a := below A ev S x
  let bx := base A ev S x
  let v := D (above A ev S x) (retainedEquiv A ev S y)
  have bspec : retainedEquiv A ev S bx=above A ev S x :=
    (retainedEquiv A ev S).apply_symm_apply _
  have right :
      (∑ z, (contraction A ev S F).i x z *
        (D.submatrix (retainedEquiv A ev S) (retainedEquiv A ev S)) z y)=
        if rank A ev a=0 then v else 0 := by
    rw [Finset.sum_eq_single bx]
    · rw [includes]
      simp only [bx,true_and,and_true]
      change (if rank A ev a=0 then 1 else 0) *
        D (retainedEquiv A ev S bx) (retainedEquiv A ev S y)=_
      rw [bspec]
      by_cases h : rank A ev a=0 <;> simp [h,v]
    · intro z _ nz
      rw [includes,if_neg (fun e => nz e.2.symm),zero_mul]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  rw [right]
  have eliminates (z : Coords A ev S)
      (h : below A ev S z≠a ∨ above A ev S z≠retainedEquiv A ev S y ∨ rank A ev a≠0) :
      verticalChart A ev S F D x z * (contraction A ev S F).i z y=0 := by
    rw [vertical_entry,includes]
    by_cases he : below A ev S x=below A ev S z
    · rw [if_pos he]
      by_cases hg : rank A ev (below A ev S z)=0 ∧ base A ev S z=y
      · exfalso
        have eb := congrArg (retainedEquiv A ev S) hg.2
        rw [base,(retainedEquiv A ev S).apply_symm_apply] at eb
        exact h.elim (fun n => n he.symm) (fun h' => h'.elim (fun n => n eb)
          (fun n => n ((congrArg (rank A ev) he).trans hg.1)))
      · rw [if_neg hg,mul_zero]
    · rw [if_neg he,zero_mul]
  by_cases ha : rank A ev a=0
  · rw [if_pos ha]
    by_cases hv : v=0
    · rw [hv]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : above A ev S z=retainedEquiv A ev S y
      · rw [vertical_entry,hz,show D (above A ev S x) (retainedEquiv A ev S y)=0 from hv]
        simp
      · exact eliminates z (Or.inr (Or.inl hz))
    · have step : Step A ev (above A ev S x).1 y.1 := support _ _ hv
      have hp0 : Below A ev a (above A ev S x).1 := (subface A ev x.1 x.2.1).property
      have hp : Below A ev a y.1 := below_trans A ev hp0 (step_below A ev step)
      let z : Coords A ev S := withLower A ev S y.1 a hp y.2.2
      have zs := withLower_spec A ev S y.1 a hp y.2.2
      have zbase : base A ev S z=y := (retainedEquiv A ev S).injective
        (((retainedEquiv A ev S).apply_symm_apply _).trans zs.2)
      rw [Finset.sum_eq_single z]
      · rw [vertical_entry,if_pos zs.1.symm,includes,zs.1,zs.2,if_pos ⟨ha,zbase⟩,mul_one]
        rfl
      · intro t _ ne
        by_cases ht : below A ev S t=a
        · apply eliminates t
          right
          left
          intro ht'
          exact ne (flag_identifies A ev S t z (ht.trans zs.1.symm) (ht'.trans zs.2.symm))
        · exact eliminates t (Or.inl ht)
      · intro h
        exact (h (Finset.mem_univ _)).elim
  · rw [if_neg ha]
    exact Finset.sum_eq_zero (fun z _ => eliminates z (Or.inr (Or.inr ha)))

theorem induced_eq (D : Matrix (Sigma S) (Sigma S) F)
    (support : ∀ q p, D q p≠0 → Step A ev q.1 p.1) :
    let x := contraction A ev S F
    x.p * verticalChart A ev S F D * x.i =
      D.submatrix (retainedEquiv A ev S) (retainedEquiv A ev S) := by
  dsimp only
  rw [Matrix.mul_assoc,includes_chain A ev S D support,← Matrix.mul_assoc,
    (contraction A ev S F).retract,Matrix.one_mul]

end Quotient

section ActualBoundary

open GJVerticalMatrix GJCoefficients
attribute [local instance] GJFlagRetraction.coordsFintype GJFlagRetraction.retainedFintype
  GJFlagRetraction.coordsDecidableEq GJFlagRetraction.retainedDecidableEq
variable {J T : Type*} [Fintype J] [DecidableEq J] [Field T] [NumberField T] {ds : J → ℕ}
  (B : GJBase.Data J ds T) (eb : ∀ i, Even (ds i)) {n : ℕ}
  (tw : J → ℕ) [Fintype (Table B eb n)]

/-- This is the transposed sheaf boundary, expressed on the retained
upper stalks. Each retained Fin 1 index is erased by the equivalence. -/
theorem physical_boundary :
    let S := StalkIndex B eb (n:=n) tw
    let D := GJVerticalMatrix.boundary B eb (n:=n) tw
    let x := contraction B eb S (Coeff ds)
    x.p * verticalChart B eb S (Coeff ds) D * x.i =
      D.submatrix (retainedEquiv B eb S) (retainedEquiv B eb S) :=
  induced_eq B eb _ _ (boundary_support B eb tw)

end ActualBoundary

end
end MemoryProofs.GJHorizontalMaps

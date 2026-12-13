import MemoryProofs.GJVerticalFlags
import Mathlib.Data.Fin.Tuple.Basic

namespace MemoryProofs.GJCubical
open Matrix CSSFlagContraction CSSFlagGeometry
open scoped BigOperators Classical Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {F : Type*} [Field F] [CharP F 2]

section Permute
variable {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']

def permute (x : Data F A B) (a : A' ≃ A) (b : B' ≃ B) : Data F A' B' where
  d := x.d.submatrix a a
  h := x.h.submatrix a a
  i := x.i.submatrix a b
  p := x.p.submatrix b a
  square := by rw [submatrix_mul_equiv,x.square,submatrix_zero]; rfl
  retract := by rw [submatrix_mul_equiv,x.retract,submatrix_one_equiv]
  closed := by rw [submatrix_mul_equiv,x.closed,submatrix_zero]; rfl
  coclosed := by rw [submatrix_mul_equiv,x.coclosed,submatrix_zero]; rfl
  side := by rw [submatrix_mul_equiv,x.side,submatrix_zero]; rfl
  contract := by
    rw [submatrix_mul_equiv,submatrix_mul_equiv,submatrix_mul_equiv]
    rw [← submatrix_one_equiv a]
    exact congrArg (fun M : Matrix A A F => M.submatrix a a) x.contract

omit [CharP F 2] in
theorem permute_graded (x : Data F A B) (a : A' ≃ A) (b : B' ≃ B)
    (r : A → ℕ) (g : Graded x r) : Graded (permute x a b) (r ∘ a) := by
  exact ⟨fun i j h => g.hom (a i) (a j) h,fun i j h => g.base (a i) (b j) h⟩

end Permute

/-- The edge is none and the two endpoints are some false and some true. -/
def intervalIndex : Option Bool ≃ Fin 3 :=
  Equiv.ofBijective (fun s => match s with | none => 2 | some false => 0 | some true => 1) (by
    constructor
    · intro a b h
      cases a with
      | none => cases b with | none => rfl | some b => cases b <;> contradiction
      | some a =>
        cases b with
        | none => cases a <;> contradiction
        | some b => cases a <;> cases b <;> first | rfl | contradiction
    · intro j
      fin_cases j
      · exact ⟨some false,rfl⟩
      · exact ⟨some true,rfl⟩
      · exact ⟨none,rfl⟩)

def cellInterval (F : Type*) [Field F] [CharP F 2] : Data F (Option Bool) (Fin 1) :=
  permute (CSSFlagContraction.interval F) intervalIndex (Equiv.refl _)

def edgeGrade (c : Option Bool) : ℕ := if c=none then 1 else 0

theorem interval_d (a b : Option Bool) :
    (cellInterval F).d a b = if a=none ∧ b≠none then 1 else 0 := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => cases b <;> rfl
  | some a =>
    cases b with
    | none => cases a <;> rfl
    | some b => cases a <;> cases b <;> rfl

theorem interval_grade : Graded (cellInterval F) edgeGrade := by
  have g := permute_graded (CSSFlagContraction.interval F) intervalIndex (Equiv.refl _)
    intervalRank (interval_graded (K:=F))
  have eq : intervalRank ∘ intervalIndex=edgeGrade := by
    funext s
    cases s with | none => rfl | some b => cases b <;> rfl
  rwa [eq] at g

abbrev Cube (m : ℕ) := Fin m → Option Bool

def tailEquiv (m : ℕ) : Cube (m+1) ≃ Option Bool × Cube m :=
  (Fin.consEquiv (fun _ : Fin (m+1) => Option Bool)).symm

def dGrade {m : ℕ} (a : Cube m) := ∑ i, edgeGrade (a i)

def Arrow {J : Type*} [DecidableEq J] (a b : J → Option Bool) : Prop :=
  ∃ i c, a i=none ∧ b=Function.update a i (some c)

theorem arrow_ne {J : Type*} [DecidableEq J] {a b : J → Option Bool} (h : Arrow a b) : a≠b := by
  obtain ⟨i,c,h,rfl⟩ := h
  intro e
  have t := congrFun e i
  rw [h,Function.update_self] at t
  cases t

def unitPair : Fin 1 ≃ Fin 1 × Fin 1 :=
  Equiv.ofBijective (fun _ => (0,0))
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun p => ⟨0,Subsingleton.elim _ p⟩⟩

def contract (F : Type*) [Field F] [CharP F 2] : (m : ℕ) → Data F (Cube m) (Fin 1)
  | 0 => permute (coefficients F (Fin 1)) (Equiv.ofUnique _ _) (Equiv.refl _)
  | m+1 => permute (tensor (cellInterval F) (contract F m)) (tailEquiv m)
      unitPair

theorem contract_graded (m : ℕ) : Graded (contract F m) dGrade := by
  induction m with
  | zero =>
    have h := permute_graded (coefficients F (Fin 1)) (Equiv.ofUnique (Cube 0) (Fin 1))
      (Equiv.refl _) (fun _ => 0) (coefficient_graded (K:=F) (A:=Fin 1))
    exact (show (fun _ : Cube 0 => 0)=dGrade by funext a; simp [dGrade]) ▸ h
  | succ m ih =>
    have g := tensor_grading (cellInterval F) (contract F m) _ _ interval_grade ih
    have h := permute_graded _ (tailEquiv m) unitPair _ g
    have q : (fun x : Option Bool × Cube m => edgeGrade x.1 + dGrade x.2) ∘ tailEquiv m =
        dGrade := by
      funext a
      simp [tailEquiv,dGrade,Fin.sum_univ_succ,Fin.tail]
    exact q ▸ h

theorem head_tail (m : ℕ) (a : Cube (m+1)) :
    tailEquiv m a=(a 0,fun i => a i.succ) := rfl

theorem arrow_succ {m : ℕ} (a b : Cube (m+1)) :
    Arrow a b ↔ (a 0=none ∧ b 0≠none) ∧ (tailEquiv m a).2=(tailEquiv m b).2 ∨
      a 0=b 0 ∧ Arrow (tailEquiv m a).2 (tailEquiv m b).2 := by
  simp only [head_tail]
  constructor
  · rintro ⟨i,c,hi,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro h
      left
      exact ⟨⟨h,by simp⟩,funext fun j => (Function.update_of_ne j.succ_ne_zero _ _).symm⟩
    · intro h
      right
      refine ⟨(Function.update_of_ne (Fin.succ_ne_zero _).symm _ _).symm,j,c,h,funext fun k => ?_⟩
      by_cases e : k=j
      · subst k
        rw [Function.update_self,Function.update_self]
      · rw [Function.update_of_ne e,Function.update_of_ne (fun z => e (Fin.succ_injective _ z))]
  · rintro (⟨⟨h,g⟩,eq⟩ | ⟨h,⟨j,c,hj,e⟩⟩)
    · cases hb : b 0 with
      | none => exact (g hb).elim
      | some c =>
        refine ⟨0,c,h,funext fun i => Fin.cases ?_ (fun j => ?_) i⟩
        · simpa only [Function.update_self] using hb
        · rw [Function.update_of_ne j.succ_ne_zero]
          exact (congrFun eq j).symm
    · refine ⟨j.succ,c,hj,funext fun i => Fin.cases ?_ (fun k => ?_) i⟩
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
        exact h.symm
      · have eq := congrFun e k
        by_cases he : k=j
        · subst k
          simpa only [Function.update_self] using eq
        · rw [Function.update_of_ne (fun z => he (Fin.succ_injective _ z))]
          simpa only [Function.update_of_ne he] using eq

theorem contract_d (m : ℕ) (a b : Cube m) :
    (contract F m).d a b = if Arrow a b then 1 else 0 := by
  induction m with
  | zero =>
    have h : ¬ Arrow a b := by rintro ⟨i,_,_,_⟩; exact i.elim0
    simp [h,contract,permute,coefficients]
  | succ m ih =>
    let a' := (tailEquiv m a).2
    let b' := (tailEquiv m b).2
    change (cellInterval F).d (a 0) (b 0) * (1 : Matrix (Cube m) (Cube m) F) a' b' +
      (1 : Matrix (Option Bool) (Option Bool) F) (a 0) (b 0) * (contract F m).d a' b' = _
    rw [interval_d,ih,arrow_succ]
    by_cases H : a 0=b 0
    · have z : ¬ (a 0=none ∧ b 0≠none) := fun q => q.2 (H.symm.trans q.1)
      simp [H,z,Matrix.one_apply,a',b']
    · by_cases q : a'=b' <;> simp [Matrix.one_apply,H,q,a',b']

section ArbitraryDirections

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] in
theorem arrow_congr {L : Type*} [DecidableEq L] (e : J ≃ L) (a b : J → Option Bool) :
    Arrow (a ∘ e.symm) (b ∘ e.symm) ↔ Arrow a b := by
  constructor
  · rintro ⟨i,c,h,he⟩
    refine ⟨e.symm i,c,h,funext fun j => ?_⟩
    have atj := congrFun he (e j)
    change b (e.symm (e j))=Function.update (a ∘ e.symm) i (some c) (e j) at atj
    rw [e.symm_apply_apply] at atj
    by_cases hj : j=e.symm i
    · subst j
      rw [e.apply_symm_apply,Function.update_self] at atj
      simpa only [Function.update_self] using atj
    · have nj : e j≠i := fun eq => hj (e.apply_eq_iff_eq_symm_apply.mp eq)
      rw [Function.update_of_ne nj] at atj
      simpa [Function.update_of_ne hj] using atj
  · rintro ⟨i,c,h,rfl⟩
    refine ⟨e i,c,by simp [h],funext fun j => ?_⟩
    by_cases hj : j=e i
    · subst j
      rw [Function.comp_apply,e.symm_apply_apply,Function.update_self,Function.update_self]
    · have nj : e.symm j≠i := fun eq => hj (e.symm_apply_eq.mp eq)
      rw [Function.comp_apply,Function.update_of_ne nj,Function.update_of_ne hj]
      rfl

def chart (J : Type*) [Fintype J] : (J → Option Bool) ≃ Cube (Fintype.card J) :=
  Equiv.arrowCongr (Fintype.equivFin J) (Equiv.refl _)

def arbitrary (F J : Type*) [Field F] [CharP F 2] [Fintype J] [DecidableEq J] :
    Data F (J → Option Bool) (Fin 1) :=
  permute (contract F (Fintype.card J)) (chart J) (Equiv.refl _)

theorem arbitrary_d (a b : J → Option Bool) :
    (arbitrary F J).d a b=if Arrow a b then 1 else 0 := by
  change (contract F (Fintype.card J)).d (chart J a) (chart J b)=_
  rw [contract_d]
  exact if_congr (arrow_congr (Fintype.equivFin J) a b) rfl rfl

theorem arbitrary_grade : Graded (arbitrary F J) (fun a => ∑ i, edgeGrade (a i)) := by
  have g := permute_graded (contract F (Fintype.card J)) (chart J) (Equiv.refl _)
    dGrade (contract_graded (F:=F) _)
  have eq : dGrade ∘ chart J=(fun a => ∑ i, edgeGrade (a i)) := by
    funext a
    exact (Fintype.equivFin J).symm.sum_comp (fun i => edgeGrade (a i))
  exact eq ▸ g

end ArbitraryDirections

end
end MemoryProofs.GJCubical

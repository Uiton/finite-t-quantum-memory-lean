import MemoryProofs.SafeSwap
import Mathlib.Data.Matrix.ConjTranspose

namespace MemoryProofs.CSSFrame
open Matrix MemoryProofs.SafeSwap
open scoped BigOperators
noncomputable section

variable {I L S T P : Type*} [AddCommGroup S] [AddCommGroup T]

def xword (xs : List I) : Word I := xs.map (fun i => (i, Axis.X))
def zword (zs : List I) : Word I := zs.map (fun i => (i, Axis.Z))

theorem separate_representatives (hx : I → S) (hz : I → T) (xs zs : List I) :
    let w := xword xs ++ zword zs
    syndrome hx hz w = ((xs.map hx).sum,(zs.map hz).sum) ∧
      wx w = xs.length ∧ wz w = zs.length := by
  have z : syndrome hx hz (zword zs) = (0,(zs.map hz).sum) ∧
      wx (zword zs) = 0 ∧ wz (zword zs) = zs.length := by
    induction zs with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons i t ih =>
      change syndrome hx hz ((i,.Z)::zword t) = _ ∧ wx ((i,.Z)::zword t) = _ ∧ wz ((i,.Z)::zword t) = _
      simp [syndrome,wx,wz,xbit,zbit,ih.1,ih.2.1,ih.2.2,Nat.add_comm]
  induction xs with
  | nil => simpa [xword] using z
  | cons i t ih =>
    change syndrome hx hz ((i,.X)::(xword t ++ zword zs)) = _ ∧
      wx ((i,.X)::(xword t ++ zword zs)) = _ ∧ wz ((i,.X)::(xword t ++ zword zs)) = _
    simp [syndrome,wx,wz,xbit,zbit,ih.1,ih.2.1,ih.2.2,Nat.add_comm]

theorem safe_of_sectors (hx : I → S) (hz : I → T) (r : ℝ) (s : S × T)
    (x : ∃ xs : List I, (xs.map hx).sum = s.1 ∧ (xs.length : ℝ) ≤ r)
    (z : ∃ zs : List I, (zs.map hz).sum = s.2 ∧ (zs.length : ℝ) ≤ r) :
    Safe hx hz r s := by
  obtain ⟨xs,sx,hx'⟩ := x
  obtain ⟨zs,sz,hz'⟩ := z
  obtain ⟨h,h₁,h₂⟩ := separate_representatives hx hz xs zs
  exact ⟨_,by simpa [sx,sz] using h,h₁.symm ▸ hx',h₂.symm ▸ hz'⟩

variable [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  [Fintype P] [DecidableEq P]
abbrev C (L S T : Type*) := Chip L S T

def selectCol (s : S × T) : Matrix (C L S T) L ℂ :=
  fun j l => if j=(l,s) then 1 else 0

def physicalWord (a : I × Axis → Matrix P P ℂ) : Word I → Matrix P P ℂ
  | [] => 1
  | e :: w => a e * physicalWord a w

def decoded (F : Matrix P (C L S T) ℂ) (a : I × Axis → Matrix P P ℂ) (e : I × Axis) :=
  Fᴴ * a e * F

omit [AddCommGroup S] [AddCommGroup T] in
theorem change_frame (F : Matrix P (C L S T) ℂ) (a : I × Axis → Matrix P P ℂ)
    (left : Fᴴ*F=1) (right : F*Fᴴ=1) (w : Word I) :
    wordMatrix (decoded F a) w = Fᴴ*physicalWord a w*F := by
  induction w with
  | nil => simp [wordMatrix,physicalWord,left]
  | cons e w ih =>
    rw [wordMatrix,ih,decoded,physicalWord]
    calc _ = Fᴴ*a e*(F*Fᴴ)*physicalWord a w*F := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [right,Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- A physical word is corrected if its discrepancy with the chosen section fixes
the encoded subspace, up to a common phase. Derive the operational column condition
in the decoder frame. No condition is required on the other columns of the discrepancy. -/
theorem corrects_of_stabilizer_section (F : Matrix P (C L S T) ℂ)
    (a : I × Axis → Matrix P P ℂ) (hx : I → S) (hz : I → T) (radius : ℝ)
    (left : Fᴴ*F=1) (right : F*Fᴴ=1) (rep : S × T → Matrix P P ℂ)
    (sections : ∀ s, rep s*(F*selectCol (L := L) (S := S) (T := T) 0)=F*selectCol (L := L) s)
    (correct : ∀ w : Word I, (wx w : ℝ) < radius → (wz w : ℝ) < radius →
      ∃ u : ℂ, u ≠ 0 ∧ ∃ D : Matrix P P ℂ, D*(F*selectCol (L := L) (S := S) (T := T) 0)=F*selectCol (L := L) (S := S) (T := T) 0 ∧
        physicalWord a w = u • (rep (syndrome hx hz w)*D)) :
    Corrects (decoded F a) hx hz radius := by
  intro w h₁ h₂
  obtain ⟨u,hu,D,fixD,hw⟩ := correct w h₁ h₂
  have columns : wordMatrix (decoded F a) w * selectCol (L := L) (S := S) (T := T) 0 =
      u • (selectCol (L := L) (syndrome hx hz w)) := by
    rw [change_frame F a left right,Matrix.mul_assoc,Matrix.mul_assoc,hw,
      Matrix.smul_mul,Matrix.mul_assoc,fixD,sections,Matrix.mul_smul,← Matrix.mul_assoc,left,Matrix.one_mul]
  refine ⟨u,hu,?_⟩
  intro l j
  have entry := congrFun (congrFun columns j) l
  simpa [Matrix.mul_apply,selectCol,mul_ite] using entry

variable {B : Type*} [Ring B] [Algebra ℂ B]
omit [Fintype P] [DecidableEq P] in
theorem site_safe_commutes (a : I × Axis → Matrix (C L S T) (C L S T) ℂ)
    (hx : I → S) (hz : I → T) {r R : ℝ} (margin : r+1<R) (dec : Corrects a hx hz R)
    (i : I × Axis) (b : B) :
    (liftTerm (a i) b * swap - swap * liftTerm (a i) b) * proj (Safe hx hz r)=0 :=
  projected_commutator (lift_invariant _ (a i) b (fun _ hs => safe_edge a hx hz margin dec hs i))

end
end MemoryProofs.CSSFrame

import MemoryProofs.CSSProjectiveStalk

namespace MemoryProofs.CSSStalkAction
open Matrix Finset MemoryProofs.CSSProjectiveStalk
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {F K : Type*} [Field F] [CharP F 2] [Field K] [CharP K 2]
variable (φ : F →+* K)

def point (h u : ℕ) (v : Fin 2 → F) : Matrix Unit (Fin (u+1)) K :=
  fun _ => evaluate φ h u (v 0) (v 1)

private def bin (a b : F) (h n k : ℕ) :=
  (a^(2^h))^k * (b^(2^h))^(n-k) * n.choose k

/-- Homogeneous substitution by a two-by-two matrix, on the monomial
basis with the Frobenius applied only to the argument coordinates. -/
def chart (h u : ℕ) (g : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin (u+1)) (Fin (u+1)) K := fun i j =>
  ∑ k ∈ range (j.val+1), ∑ l ∈ range (u-j.val+1),
    if i.val=k+l then φ (bin (g 0 0) (g 0 1) h j.val k *
      bin (g 1 0) (g 1 1) h (u-j.val) l) else 0

private theorem linear_power (a b x y : F) (h n : ℕ) :
    ((a*x+b*y)^(2^h))^n =
      ∑ k ∈ range (n+1), ((x^(2^h))^k * (y^(2^h))^(n-k)) * bin a b h n k := by
  rw [add_pow_expChar_pow,mul_pow,mul_pow b y,add_pow]
  apply sum_congr rfl
  intro k _
  simp only [bin,mul_pow]
  ring

omit [CharP K 2] in
theorem equivariant (h u : ℕ) (g : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F) :
    point φ h u v * chart φ h u g=point φ h u (g *ᵥ v) := by
  ext _ j
  rw [Matrix.mul_apply]
  simp only [point,evaluate,chart,Matrix.mulVec,dotProduct,Fin.sum_univ_two,linear_power,
    sum_mul,mul_sum,map_sum,map_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro l hl
  have hj := j.isLt
  simp only [mem_range] at hk hl
  let i : Fin (u+1) := ⟨k+l,by omega⟩
  rw [Finset.sum_eq_single i]
  · simp only [i,ite_true,map_pow]
    rw [show u-(k+l)=j.val-k+(u-j.val-l) by omega,pow_add,pow_add]
    ring
  · intro m _ ne
    have neq : m.val ≠ k+l := fun e => ne (Fin.ext e)
    simp [neq]
  · simp

variable [Fintype F]
omit [CharP K 2] in
theorem separate {u h : ℕ} (le : u < Fintype.card F)
    (a b : Matrix (Fin (u+1)) (Fin (u+1)) K)
    (test : ∀ v, point φ h u v*a=point φ h u v*b) : a=b := by
  ext i j
  have eval : encoder φ h u *ᵥ (fun t => a t j) = encoder φ h u *ᵥ (fun t => b t j) := by
    funext x
    cases x with
    | none => exact congrFun (congrFun (test ![1,0]) ()) j
    | some x => exact congrFun (congrFun (test ![x,1]) ()) j
  exact congrFun (injective φ h u le eval) i

omit [CharP K 2] in
theorem chart_comp (h u : ℕ) (le : u < Fintype.card F) (g f : Matrix (Fin 2) (Fin 2) F) :
    chart φ h u (g*f)=chart φ h u f*chart φ h u g := by
  apply separate φ (h := h) le
  intro v
  rw [equivariant,← Matrix.mul_assoc,equivariant,equivariant,Matrix.mulVec_mulVec]

omit [CharP K 2] in
theorem chart_one (h u : ℕ) (le : u < Fintype.card F) : chart φ h u 1=1 := by
  apply separate φ (h := h) le
  intro v
  rw [equivariant,Matrix.one_mulVec,Matrix.mul_one]

omit [CharP K 2] in
theorem chart_inverse (h u : ℕ) (le : u < Fintype.card F)
    (g f : Matrix (Fin 2) (Fin 2) F) (inv : g*f=1) :
    chart φ h u f*chart φ h u g=1 ∧ chart φ h u g*chart φ h u f=1 := by
  rw [← chart_comp φ h u le,← chart_comp φ h u le,inv,mul_eq_one_comm.mp inv,chart_one φ h u le]
  exact ⟨rfl,rfl⟩

def rep (x : Option F) : Fin 2 → F :=
  match x with
  | none => ![1,0]
  | some a => ![a,1]

open scoped Classical

def coord (v : Fin 2 → F) : Option F :=
  if v 1=0 then none else some (v 0/v 1)

def scale (v : Fin 2 → F) := if v 1=0 then v 0 else v 1

omit [CharP F 2] [Fintype F] in
theorem reconstruct (v : Fin 2 → F) : v=scale v • rep (coord v) := by
  funext i
  by_cases h : v 1=0
  · fin_cases i <;> simp [scale,rep,coord,h]
  · fin_cases i <;> simp [scale,rep,coord,h,mul_div_cancel₀ _ h]

omit [CharP F 2] [Fintype F] in
theorem coord_smul (a : F) (nz : a≠0) (v : Fin 2 → F) : coord (a • v)=coord v := by
  by_cases h : v 1=0
  · simp [coord,h]
  · simp [coord,nz,h,mul_div_mul_left _ _ nz]

def move (g : Matrix (Fin 2) (Fin 2) F) (x : Option F) := coord (g *ᵥ rep x)

omit [CharP F 2] [Fintype F] in
theorem scale_ne (g f : Matrix (Fin 2) (Fin 2) F) (inv : f*g=1) (x : Option F) :
    scale (g *ᵥ rep x)≠0 := by
  intro h
  have k := reconstruct (g *ᵥ rep x)
  rw [h,zero_smul] at k
  have zero : rep x=0 := by
    have t := congrArg f.mulVec k
    simpa [Matrix.mulVec_mulVec,inv] using t
  cases x with
  | none => exact one_ne_zero (congrFun zero 0)
  | some a => exact one_ne_zero (congrFun zero 1)

omit [CharP F 2] [Fintype F] in
theorem move_back (g f : Matrix (Fin 2) (Fin 2) F) (inv : f*g=1) (x : Option F) :
    move f (move g x)=x := by
  have eq : coord (f *ᵥ (g *ᵥ rep x))=x := by
    rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
    cases x <;> simp [coord,rep]
  rw [reconstruct (g *ᵥ rep x),Matrix.mulVec_smul,coord_smul _ (scale_ne g f inv x)] at eq
  exact eq

omit [CharP F 2] [Fintype F] in
theorem permutation (g f : Matrix (Fin 2) (Fin 2) F) (inv : f*g=1) :
    Function.Bijective (move g) :=
  ⟨Function.LeftInverse.injective (move_back g f inv),
   Function.RightInverse.surjective (move_back f g (mul_eq_one_comm.mp inv))⟩

omit [CharP K 2] [Fintype F] in
/-- Coordinate change in the actual projective stalk. Each incident
edge row moves by the projective permutation and its homogeneous scalar. -/
theorem incident_action (h u : ℕ) (g : Matrix (Fin 2) (Fin 2) F)
    (x : Option F) (j : Fin (u+1)) :
    (encoder φ h u * chart φ h u g) x j =
      φ (scale (g *ᵥ rep x)^(2^h*u)) * encoder φ h u (move g x) j := by
  have eq := congrFun (congrFun (equivariant φ h u g (rep x)) ()) j
  have rows (y : Option F) (k : Fin (u+1)) :
      encoder φ h u y k = point φ h u (rep y) () k := by cases y <;> rfl
  have e : (encoder φ h u*chart φ h u g) x j = point φ h u (g *ᵥ rep x) () j := by
    rw [← eq,Matrix.mul_apply,Matrix.mul_apply]
    simp only [rows]
  rw [e,rows]
  conv_lhs => rw [reconstruct (g *ᵥ rep x)]
  exact homogeneous φ h u _ _ _ _

def action (h u : ℕ) (g : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Option F) (Option F) K :=
  fun x y => if move g x=y then φ (scale (g *ᵥ rep x)^(2^h*u)) else 0

omit [CharP K 2] in
theorem intertwined (h u : ℕ) (g : Matrix (Fin 2) (Fin 2) F) :
    action φ h u g * encoder φ h u=encoder φ h u * chart φ h u g := by
  ext x j
  rw [incident_action,Matrix.mul_apply]
  simp [action,ite_mul]

omit [CharP F 2] [CharP K 2] in
theorem inverse_action (h u : ℕ) (g f : Matrix (Fin 2) (Fin 2) F) (inv : f*g=1) :
    action φ h u g * action φ h u f=1 := by
  have smul_rep (x : Option F) :
      scale (g *ᵥ rep x) * scale (f *ᵥ rep (move g x)) = 1 := by
    have eq : f *ᵥ (g *ᵥ rep x)=rep x := by rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
    rw [reconstruct (g *ᵥ rep x),Matrix.mulVec_smul] at eq
    change scale (g *ᵥ rep x) • (f *ᵥ rep (move g x))=rep x at eq
    rw [reconstruct (f *ᵥ rep (move g x)),smul_smul] at eq
    have back : coord (f *ᵥ rep (move g x))=x := move_back g f inv x
    rw [back] at eq
    cases x with
    | none => simpa [rep] using congrFun eq 0
    | some a => simpa [rep] using congrFun eq 1
  ext x y
  rw [Matrix.mul_apply]
  simp only [action,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true]
  simp only [move_back g f inv x,mul_ite,mul_zero,← map_mul,← mul_pow,smul_rep,map_one,one_pow,
    Matrix.one_apply]

omit [CharP K 2] in
/-- The second stalk is the annihilator. The inverse transpose on the
edge register preserves its exact kernel equation in both directions. -/
theorem dual_transport (h u : ℕ) (g f : Matrix (Fin 2) (Fin 2) F) (inv : f*g=1)
    (v : Option F → K) :
    (encoder φ h u)ᵀ *ᵥ ((action φ h u f)ᵀ *ᵥ v)=0 ↔ (encoder φ h u)ᵀ *ᵥ v=0 := by
  have keep (a : Matrix (Fin 2) (Fin 2) F) (w : Option F → K)
      (z : (encoder φ h u)ᵀ *ᵥ w=0) :
      (encoder φ h u)ᵀ *ᵥ ((action φ h u a)ᵀ *ᵥ w)=0 := by
    rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,intertwined,Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec,z,Matrix.mulVec_zero]
  refine ⟨fun hz => ?_,keep f v⟩
  have b := keep g _ hz
  have undo : (action φ h u g)ᵀ *ᵥ ((action φ h u f)ᵀ *ᵥ v)=v := by
    rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,
      inverse_action φ h u f g (mul_eq_one_comm.mp inv),Matrix.transpose_one,Matrix.one_mulVec]
  rwa [undo] at b

end
end MemoryProofs.CSSStalkAction

import MemoryProofs.CSSFrame
import MemoryProofs.TensorDynamics
namespace MemoryProofs.DecodedSafety
open Matrix MemoryProofs.Thermal MemoryProofs.SafeSwap
open scoped Kronecker BigOperators
noncomputable section
variable {I L S T B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

theorem wx_append (a b : Word I) : wx (a++b)=wx a+wx b := by
  induction a with
  | nil => simp [wx]
  | cons i a ih => simp [wx,ih,Nat.add_assoc]
theorem wz_append (a b : Word I) : wz (a++b)=wz a+wz b := by
  induction a with
  | nil => simp [wz]
  | cons i a ih => simp [wz,ih,Nat.add_assoc]

variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [AddCommGroup S] [AddCommGroup T]
variable (A : I × Axis → Mat (Chip L S T))
omit [AddCommGroup S] [AddCommGroup T] in
theorem word_append (a b : Word I) : wordMatrix A (a++b)=wordMatrix A a*wordMatrix A b := by
  induction a with
  | nil => simp [wordMatrix]
  | cons i a ih => simp only [List.cons_append,wordMatrix,ih,Matrix.mul_assoc]

/-- The joint syndrome radius is charged by each sector weight of a whole
local word. The outgoing syndrome can be outside the safe set. -/
theorem safe_word (hx : I → S) (hz : I → T) {r R : ℝ} (w : Word I)
    (dx : r+wx w<R) (dz : r+wz w<R) (dec : Corrects A hx hz R) {s : S×T} (hs : Safe hx hz r s) :
    ∃ t : S×T, ∃ u : ℂ, ∀ l j, wordMatrix A w j (l,s)=if j=(l,t) then u else 0 := by
  classical
  obtain ⟨v,e,hxv,hzv⟩ := hs
  obtain ⟨a,ha,ca⟩ := dec v (by linarith [Nat.cast_nonneg (α := ℝ) (wx w)]) (by linarith [Nat.cast_nonneg (α := ℝ) (wz w)])
  obtain ⟨b,_,cb⟩ := dec (w++v) (by rw [wx_append,Nat.cast_add]; linarith) (by rw [wz_append,Nat.cast_add]; linarith)
  refine ⟨syndrome hx hz (w++v),b/a,?_⟩
  intro l j; have eq := cb l j
  simp only [word_append,Matrix.mul_apply,ca,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,e] at eq
  by_cases h : j=(l,syndrome hx hz (w++v))
  · rw [if_pos h] at eq ⊢; exact (eq_div_iff ha).mpr eq
  · rw [if_neg h] at eq ⊢; exact (mul_eq_zero.mp eq).resolve_right ha

open MemoryProofs.CarrierSwap MemoryProofs.TensorDynamics
theorem spectator_comm (V : Mat B) : Commute (CarrierSwap.swap (L := L) (B := B)) (lift L ((1:Mat L) ⊗ₖ V)) := by
  show _*_=_*_
  ext ⟨a,b,c⟩ ⟨i,j,k⟩; rw [swap_left,swap_right]
  simp only [lift,CarrierSwap.flip,Matrix.kronecker_apply,Matrix.one_apply]
  by_cases eq : a=j <;> by_cases eq' : b=i <;> simp [eq,eq']

theorem gate_intertwines (G : Mat L) (U : Mat B) (g : gramUnit G) :
    lift L (G ⊗ₖ U)*CarrierSwap.swap=twist G*lift L (G ⊗ₖ U) := by
  let f := lift L (G ⊗ₖ (1:Mat B))
  let b := lift L ((1:Mat L) ⊗ₖ U)
  let i := lift L (Gᴴ ⊗ₖ (1:Mat B))
  have factor : lift L (G ⊗ₖ U)=f*b := by
    dsimp [f,b]; rw [← lift_product,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have inverse : i*f=1 := by dsimp [i,f]; rw [← lift_product,← Matrix.mul_kronecker_mul,g,Matrix.one_mul,Matrix.one_kronecker_one]; exact Matrix.one_kronecker_one
  rw [factor]; change f*b*CarrierSwap.swap=f*CarrierSwap.swap*i*(f*b)
  rw [Matrix.mul_assoc f b,← (spectator_comm U).eq,Matrix.mul_assoc (f*CarrierSwap.swap) i,
    ← Matrix.mul_assoc i f,inverse,Matrix.one_mul,Matrix.mul_assoc]

/-- On the safe band it suffices to identify the physical gate columns with a
logical gate times a syndrome operator. No condition is placed on outgoing rows. -/
theorem endpoint_safe (D : Mat (L×B)) (G : Mat L) (V F : Mat B) (g : gramUnit G)
    (columns : D*((1:Mat L) ⊗ₖ F)=(G ⊗ₖ V)*((1:Mat L) ⊗ₖ F)) :
    (lift L D*CarrierSwap.swap-twist G*lift L D)*(1-lift L (1-((1:Mat L) ⊗ₖ F)))=0 := by
  let c := lift L ((1:Mat L) ⊗ₖ F)
  have sf : 1-lift L (1-((1:Mat L) ⊗ₖ F))=c := by
    change 1-reservoir L (1-((1:Mat L) ⊗ₖ F))=_
    rw [map_sub,map_one,sub_sub_cancel]
    rfl
  have eq : lift L D*c=lift L (G ⊗ₖ V)*c := by
    dsimp [c]; rw [← lift_product,← lift_product,columns]
  have sc : Commute (CarrierSwap.swap (L := L) (B := B)) c := spectator_comm F
  rw [sf,Matrix.sub_mul,sub_eq_zero,Matrix.mul_assoc,sc.eq,← Matrix.mul_assoc,eq,
    Matrix.mul_assoc,← sc.eq,← Matrix.mul_assoc,gate_intertwines _ _ g,
    Matrix.mul_assoc,Matrix.mul_assoc,eq]

end
end MemoryProofs.DecodedSafety

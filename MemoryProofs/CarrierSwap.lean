import MemoryProofs.ReducedChannel
import MemoryProofs.Thermal
import Mathlib.Data.Matrix.Kronecker
namespace MemoryProofs.CarrierSwap
open Matrix Finset MemoryProofs.Thermal MemoryProofs.ReducedChannel MemoryProofs.Diagonal
open scoped Matrix.L2OpNorm Kronecker BigOperators ComplexConjugate
noncomputable section
variable {L B C : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

def mass {A : Type*} [Fintype A] (ψ : A → ℂ) := ∑ i, ‖ψ i‖^2
def prep (L : Type*) [DecidableEq L] {A : Type*} (ψ : A → ℂ) : Matrix (L × A) L ℂ :=
  fun p i => if p.1=i then ψ p.2 else 0
def lift (L : Type*) [DecidableEq L] {A : Type*} (U : Mat A) : Mat (L × A) := (1 : Mat L) ⊗ₖ U
def gramUnit {A : Type*} [Fintype A] [DecidableEq A] (U : Mat A) := Uᴴ*U=1

theorem mass_nonneg {A : Type*} [Fintype A] (ψ : A → ℂ) : 0≤mass ψ := sum_nonneg fun _ _ => sq_nonneg _
theorem mass_eq {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (mass ψ:ℂ)=∑ i, conj (ψ i)*ψ i := by
  simp only [mass,Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]

omit [DecidableEq B] in
theorem gram_prep (ψ : B → ℂ) : (prep L ψ)ᴴ*prep L ψ=(mass ψ:ℂ) • (1:Mat L) := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,Complex.star_def,prep,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : i=j
  · subst j; simp [ite_mul,mul_ite,apply_ite,mass_eq]
  · simp [ite_mul,mul_ite,apply_ite,h,Ne.symm h]

theorem opnorm_of_gram {A D : Type*} [Fintype A] [Fintype D] [DecidableEq D] (V : Matrix A D ℂ)
    (hu : Vᴴ*V=1) : ‖V‖≤1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self V
  rw [hu] at h
  have one := norm_unitary_le (G := (1:Mat D)) (by simp)
  nlinarith [norm_nonneg V]

omit [DecidableEq B] in
theorem norm_prep (ψ : B → ℂ) : ‖prep L ψ‖≤Real.sqrt (mass ψ) := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (prep L ψ)
  rw [gram_prep,norm_smul,Complex.norm_real,Real.norm_of_nonneg (mass_nonneg ψ)] at h
  have one := norm_unitary_le (G := (1:Mat L)) (by simp)
  nlinarith [Real.sq_sqrt (mass_nonneg ψ),Real.sqrt_nonneg (mass ψ),norm_nonneg (prep L ψ),
    mul_le_mul_of_nonneg_left one (mass_nonneg ψ)]

theorem adj_tensor {A D : Type*} (U : Mat A) (V : Mat D) : (U ⊗ₖ V)ᴴ=Uᴴ ⊗ₖ Vᴴ := by
  ext ⟨a,d⟩ ⟨b,e⟩; simp [Matrix.conjTranspose_apply,Complex.star_def]

theorem tensor_unit (A : Mat L) (B' : Mat B) (a : gramUnit A) (b : gramUnit B') : gramUnit (A ⊗ₖ B') := by
  unfold gramUnit at *; rw [adj_tensor,← Matrix.mul_kronecker_mul,a,b,Matrix.one_kronecker_one]

theorem lift_unit (A : Mat B) (a : gramUnit A) : gramUnit (lift L A) := tensor_unit _ _ (by simp [gramUnit]) a

omit [DecidableEq B] in
theorem lift_prep (A : Mat B) (ψ : B → ℂ) : lift L A*prep L ψ=prep L (A *ᵥ ψ) := by
  ext ⟨j,b⟩ i
  simp only [lift,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,prep,
    ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
  by_cases eq : j=i <;> simp [eq,Matrix.mulVec,dotProduct,Finset.sum_ite_irrel,ite_mul]

omit [DecidableEq B] in
theorem lift_product (A B' : Mat B) : lift L (A*B')=lift L A*lift L B' := by
  simpa only [lift,Matrix.one_mul] using Matrix.mul_kronecker_mul (1:Mat L) 1 A B'

theorem mass_unit (A : Mat B) (h : gramUnit A) (ψ : B → ℂ) : mass (A *ᵥ ψ)=mass ψ := by
  have e : star (A *ᵥ ψ) ᵥ* A = star ψ := by
    rw [Matrix.star_mulVec,Matrix.vecMul_vecMul]; change star ψ ᵥ* (Aᴴ*A)=_
    rw [h,Matrix.vecMul_one]
  apply Complex.ofReal_injective
  rw [mass_eq,mass_eq]
  change dotProduct (star (A *ᵥ ψ)) (A *ᵥ ψ)=dotProduct (star ψ) ψ
  rw [Matrix.dotProduct_mulVec,e]

def flip (x : L × (L × B)) := (x.2.1,x.1,x.2.2)
def swap : Mat (L × (L × B)) := fun a b => if b=flip a then 1 else 0

theorem swap_left {A : Type*} (V : Matrix (L × (L × B)) A ℂ) (x : L × (L × B)) (i : A) :
    ((swap (L := L) (B := B))*V) x i=V (flip x) i := by simp [Matrix.mul_apply,swap,ite_mul]
omit [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B] in
private theorem flip_iff (a b : L × (L × B)) : b=flip a ↔ a=flip b := by
  have h (u : L × (L × B)) : flip (flip u)=u := rfl
  constructor <;> rintro rfl <;> simp [h]

theorem swap_right {A : Type*} (V : Matrix A (L × (L × B)) ℂ) (x : A) (i : L×(L×B)) :
    (V*swap (L := L) (B := B)) x i=V x (flip i) := by
  simp only [Matrix.mul_apply,swap,flip_iff _ i,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]

theorem swap_self : gramUnit (swap (L := L) (B := B)) := by
  have eq : (swap (L := L) (B := B))ᴴ=swap := by
    ext ⟨a,b,c⟩ ⟨i,j,k⟩; simp [Matrix.conjTranspose_apply,swap,flip,Prod.mk.injEq,and_comm,and_left_comm,eq_comm]
  unfold gramUnit; rw [eq]; ext x y; rw [swap_left]; simp [swap,flip,Matrix.one_apply,eq_comm]

def twist (G : Mat L) : Mat (L × (L × B)) :=
  lift L (G ⊗ₖ (1:Mat B))*swap*lift L (Gᴴ ⊗ₖ (1:Mat B))

theorem gram_mul {A : Type*} [Fintype A] [DecidableEq A] {U V : Mat A} (hU : gramUnit U) (hV : gramUnit V) :
    gramUnit (U*V) := by
  unfold gramUnit at *; rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hU,Matrix.one_mul,hV]

theorem twist_unit (G : Mat L) (left : gramUnit G) (right : gramUnit Gᴴ) : gramUnit (twist (B := B) G) := by
  have idB : gramUnit (1:Mat B) := by simp [gramUnit]
  have f := lift_unit (L := L) (G ⊗ₖ (1:Mat B)) (tensor_unit G 1 left idB)
  have b := lift_unit (L := L) (Gᴴ ⊗ₖ (1:Mat B)) (tensor_unit Gᴴ 1 right idB)
  exact gram_mul (gram_mul f (swap_self (L := L) (B := B))) b

theorem promote (G : Mat L) :
    swap*lift L (G ⊗ₖ (1:Mat B))*swap=G ⊗ₖ (1:Mat (L × B)) := by
  ext ⟨a,b,c⟩ ⟨i,j,k⟩
  rw [swap_right,swap_left]
  simp only [flip,lift,Matrix.kronecker_apply,Matrix.one_apply,Prod.mk.injEq]
  by_cases h : b=j <;> by_cases hc : c=k <;> simp [h,hc]

/-- Trace over the displaced register, syndrome, bath and purification after
the twisted output swap. Any unit carrier gives exactly the target channel. -/
theorem ideal_channel (G : Mat L) (hu : gramUnit Gᴴ) (χ : L×B → ℂ) (hn : mass χ=1) :
    reduced (swap*twist G*prep L χ) = fun i j a b => G a i*conj (G b j) := by
  let ξ := (Gᴴ ⊗ₖ (1:Mat B)) *ᵥ χ
  have hξ : mass ξ=1 := (mass_unit _ (tensor_unit _ _ hu (by simp [gramUnit])) χ).trans hn
  have eq : swap*twist G*prep L χ=(G ⊗ₖ (1:Mat (L×B)))*prep L ξ := by
    unfold twist; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,promote,Matrix.mul_assoc,lift_prep]
  have col a (e : L×B) i : ((G ⊗ₖ (1:Mat (L×B)))*prep L ξ) (a,e) i = G a i*ξ e := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,prep,mul_ite,ite_mul,sum_ite_irrel]
  have norm : ∑ e, ξ e * conj (ξ e)=1 := by
    have h := mass_eq ξ; rw [hξ] at h; simpa [mul_comm] using h.symm
  rw [eq]; funext i j a b; unfold reduced cross
  simp only [col,map_mul]
  calc _ = (G a i*conj (G b j))*(∑ e, ξ e*conj (ξ e)) := by rw [mul_sum]; apply sum_congr rfl; intro e _; ring
       _ = _ := by rw [norm,mul_one]

end
end MemoryProofs.CarrierSwap

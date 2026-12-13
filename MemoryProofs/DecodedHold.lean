import MemoryProofs.DecodedSafety
import MemoryProofs.AnalyticProtocol
import MemoryProofs.PurifiedCollar
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace MemoryProofs.DecodedHold
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.SafeSwap
open MemoryProofs.CarrierSwap MemoryProofs.TensorDynamics
open scoped Matrix.L2OpNorm BigOperators Kronecker
noncomputable section
set_option maxHeartbeats 3000000

variable {L S T B : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]

abbrev Gauge (S T B : Type*) := (S × T) × B

/-- Put a spin operator and a bath operator in the decoder's
logical, syndrome, bath order. -/
def siteTensor (A : Mat (Chip L S T)) (V : Mat B) : Mat (L × Gauge S T B) :=
  Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc L (S × T) B) (A ⊗ₖ V)

theorem siteTensor_apply (A : Mat (Chip L S T)) (V : Mat B)
    (i j : L) (s t : S × T) (b c : B) :
    siteTensor A V (i,s,b) (j,t,c) = A (i,s) (j,t)*V b c := rfl

def safeGauge (good : S × T → Prop) : Mat (Gauge S T B) :=
  by classical exact Matrix.diagonal (fun i => if good i.1 then 1 else 0)

omit [Fintype L] [Fintype S] [Fintype T] [Fintype B] in
theorem safe_input_diagonal (good : S × T → Prop) [DecidablePred good] :
    (1:Mat L) ⊗ₖ (safeGauge (B := B) good) =
      Matrix.diagonal (fun i : L × Gauge S T B => if good i.2.1 then (1:ℂ) else 0) := by
  ext ⟨i,s,b⟩ ⟨j,t,c⟩
  by_cases h : i=j <;> by_cases k : (s,b)=(t,c) <;>
    simp [safeGauge, Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply, h, k]

/-- A gauge-only operator commutes with the logical swap even after it
is twisted by the desired logical gate. -/
theorem spectator_twist_comm (G : Mat L) (V : Mat (Gauge S T B)) :
    Commute (twist G) (lift L ((1:Mat L) ⊗ₖ V)) := by
  have logic (U : Mat L) :
      Commute (lift L (U ⊗ₖ (1:Mat (Gauge S T B)))) (lift L ((1:Mat L) ⊗ₖ V)) :=
    (TensorDynamics.independent U V).map (reservoir L)
  exact ((logic G).mul_left (DecodedSafety.spectator_comm V)).mul_left (logic Gᴴ)

theorem completed_safe_columns (A : Mat (Chip L S T)) (V : Mat B)
    (base : L) (good : S × T → Prop)
    (columns : ∀ s, good s → ∃ t : S × T, ∃ u : ℂ, ∀ l j,
      A j (l,s) = if j=(l,t) then u else 0) :
    let F := (1:Mat L) ⊗ₖ safeGauge (B := B) good
    let W : Mat (Gauge S T B) := (fun i j => A (base,i) (base,j)) ⊗ₖ V
    siteTensor A V * F = ((1:Mat L) ⊗ₖ W)*F := by
  classical
  dsimp only
  rw [safe_input_diagonal]
  ext ⟨i,s,b⟩ ⟨j,t,c⟩
  simp only [Matrix.mul_diagonal, siteTensor_apply, Matrix.kronecker_apply]
  by_cases ok : good t
  · obtain ⟨u,d,h⟩ := columns t ok
    by_cases same : i=j <;> by_cases syn : s=u <;>
      simp [ok,h,Matrix.one_apply,same,syn,Prod.mk.injEq]
  · simp [ok]

/-- The safe input projection suffices to commute a physical site term
with either the swap or the logical-gate-twisted swap. -/
theorem site_twist_safe (A : Mat (Chip L S T)) (V : Mat B)
    (G : Mat L) (base : L) (good : S × T → Prop)
    (columns : ∀ s, good s → ∃ t : S × T, ∃ u : ℂ, ∀ l j,
      A j (l,s) = if j=(l,t) then u else 0) :
    let F := (1:Mat L) ⊗ₖ safeGauge (B := B) good
    let D := lift L (siteTensor A V)
    (D*twist G-twist G*D)*lift L F=0 := by
  dsimp only
  let F := (1:Mat L) ⊗ₖ safeGauge (B := B) good
  let W : Mat (Gauge S T B) := (fun i j => A (base,i) (base,j)) ⊗ₖ V
  let D := lift L (siteTensor A V)
  let D₀ := lift L ((1:Mat L) ⊗ₖ W)
  have eq : D*lift L F=D₀*lift L F := by
    dsimp only [D,D₀]
    rw [← lift_product,← lift_product]
    exact congrArg (lift L) (completed_safe_columns A V base good columns)
  have hF : Commute (twist G) (lift L F) := spectator_twist_comm G _
  have hD : Commute (twist G) D₀ := spectator_twist_comm G _
  change (D*twist G-twist G*D)*lift L F=0
  rw [Matrix.sub_mul,sub_eq_zero,Matrix.mul_assoc D,hF.eq,← Matrix.mul_assoc D,
    eq,Matrix.mul_assoc,← hF.eq,← Matrix.mul_assoc,← hD.eq,
    Matrix.mul_assoc (twist G) D₀, Matrix.mul_assoc (twist G) D,eq]

section Frame
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A rectangular unitary decoder maps the physical carrier to its
logical and syndrome coordinates while retaining the purification index. -/
def decodedCarrier (U : Matrix A (Chip L S T) ℂ) (W : Mat A) :
    L × Gauge S T A → ℂ := fun i => (Uᴴ*W) (i.1,i.2.1) i.2.2

omit [DecidableEq L] [DecidableEq S] [DecidableEq T] in
theorem decoded_carrier_mass (U : Matrix A (Chip L S T) ℂ) (left : U*Uᴴ=1) (W : Mat A) :
    mass (decodedCarrier U W) = hs W := by
  have column (p : A) :
      mass (Uᴴ *ᵥ (fun i => W i p)) = mass (fun i => W i p) := by
    apply Complex.ofReal_injective
    rw [mass_eq,mass_eq]
    change dotProduct (star (Uᴴ *ᵥ (fun i => W i p))) (Uᴴ *ᵥ (fun i => W i p)) =
      dotProduct (star (fun i => W i p)) (fun i => W i p)
    rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,
      Matrix.conjTranspose_conjTranspose,left,Matrix.vecMul_one]
  calc
    _ = ∑ i : (Chip L S T) × A, ‖(Uᴴ*W) i.1 i.2‖^2 := by
      unfold mass
      exact (Fintype.sum_equiv (Equiv.prodAssoc L (S × T) A).symm _ _ (fun i => rfl))
    _ = ∑ p : A, mass (Uᴴ *ᵥ (fun i => W i p)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    _ = _ := by
      simp_rw [column]
      exact Finset.sum_comm

theorem decoded_carrier_action (U : Matrix A (Chip L S T) ℂ) (left : U*Uᴴ=1) (O W : Mat A) :
    siteTensor (Uᴴ*O*U) (1:Mat A) *ᵥ decodedCarrier U W = decodedCarrier U (O*W) := by
  have eq : (Uᴴ*O*U)*(Uᴴ*W)=Uᴴ*(O*W) := by
    rw [Matrix.mul_assoc (Uᴴ*O),← Matrix.mul_assoc U,left,Matrix.one_mul,Matrix.mul_assoc]
  funext ⟨i,s,b⟩
  change _ = (Uᴴ*(O*W)) (i,s) b
  rw [← eq]
  simp only [Matrix.mulVec,dotProduct,decodedCarrier,Fintype.sum_prod_type,siteTensor_apply,
    Matrix.one_apply]
  simp only [mul_ite,mul_zero,ite_mul,mul_one,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type]

/-- The native trace bound controls the physical column in the decoder
frame with exactly the same constant. -/
theorem decoder_pinned_mass (U : Matrix A (Chip L S T) ℂ) (left : U*Uᴴ=1) (O W : Mat A) :
    Real.sqrt (mass (siteTensor (Uᴴ*O*U) (1:Mat A) *ᵥ decodedCarrier U W)) =
      Real.sqrt (mass (PurifiedCollar.vector (O*W))) := by
  rw [decoded_carrier_action U left, decoded_carrier_mass U left, PurifiedCollar.mass_vector]

/-- Putting the collar and field on the decoder carrier in their actual
operator order gives the same physical pinned mass. -/
theorem decoder_collar_field_mass (U : Matrix A (Chip L S T) ℂ) (left : U*Uᴴ=1) (Q F W : Mat A) :
    Real.sqrt (mass (siteTensor (Uᴴ*Q*U) (1:Mat A) *ᵥ
      (siteTensor (Uᴴ*F*U) (1:Mat A) *ᵥ decodedCarrier U W))) =
      Real.sqrt (mass (PurifiedCollar.vector ((Q*F)*W))) := by
  rw [decoded_carrier_action U left, decoded_carrier_action U left,
    decoded_carrier_mass U left, Matrix.mul_assoc, PurifiedCollar.mass_vector]

end Frame

theorem twist_identity : twist (B := Gauge S T B) (1:Mat L)=CarrierSwap.swap := by
  simp [twist,lift,Matrix.one_kronecker_one]

variable {I : Type*} [AddCommGroup S] [AddCommGroup T]

/-- Every syndrome below the energy collar admits a low-weight section.
A one-site Pauli, including Y, has one logical-independent column
on the whole band, with no restriction on its outgoing syndrome. -/
theorem pauli_twist_safe (P : I × Axis → Mat (Chip L S T))
    (hx : I → S) (hz : I → T) {r R : ℝ} (margin : r+1<R) (dec : Corrects P hx hz R)
    (e : S × T → ℝ) (cut : ℝ) (band : ∀ s, e s < cut → Safe hx hz r s)
    (base : L) (G : Mat L) (a : I × Axis) (V : Mat B) :
    let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag (fun i : Gauge S T B => if cut ≤ e i.1 then 1 else 0)
    let D := lift L (siteTensor (P a) V)
    (D*twist G-twist G*D)*(1-lift L Q)=0 := by
  classical
  dsimp only
  let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag (fun i : Gauge S T B => if cut ≤ e i.1 then 1 else 0)
  let good := fun s => e s < cut
  have part : 1-Q=(1:Mat L) ⊗ₖ safeGauge (B := B) good := by
    rw [safe_input_diagonal]
    ext ⟨i,s,b⟩ ⟨j,t,c⟩
    by_cases same : i=j <;> by_cases syn : (s,b)=(t,c) <;> by_cases en : cut ≤ e t <;>
      simp [Q,good,Matrix.one_apply,Matrix.diagonal_apply,Diagonal.realDiag,
        Matrix.kronecker_apply,same,syn,en,not_lt.mpr,lt_of_not_ge]
  have liftPart : 1-lift L Q=lift L ((1:Mat L) ⊗ₖ safeGauge (B := B) good) := by
    change 1-reservoir L Q = reservoir L _
    rw [← map_one (reservoir L),← map_sub,part]
  change _*(1-lift L Q)=0
  rw [liftPart]
  exact site_twist_safe (P a) V G base good (fun s h => safe_edge P hx hz margin dec (band s h) a)

omit [AddCommGroup S] [AddCommGroup T] in
private theorem site_product (A : Mat (Chip L S T)) (V : Mat B) :
    siteTensor A 1*((1:Mat L) ⊗ₖ ((1:Mat (S × T)) ⊗ₖ V))=siteTensor A V := by
  have eq : (1:Mat L) ⊗ₖ ((1:Mat (S × T)) ⊗ₖ V) = siteTensor 1 V := by
    ext ⟨i,s,b⟩ ⟨j,t,c⟩
    by_cases a : i=j <;> by_cases z : s=t <;>
      simp [Matrix.kronecker_apply,Matrix.one_apply,siteTensor_apply,a,z]
  rw [eq,siteTensor,siteTensor,siteTensor,← map_mul,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]

/-- The static transport rate for the physical sum of Pauli couplings
in decoder coordinates. The coefficients (including scalar disorder)
are part of the corresponding bath matrices. -/
theorem static_rate [Fintype I] (P : I × Axis → Mat (Chip L S T))
    (hx : I → S) (hz : I → T) {r R : ℝ} (margin : r+1<R) (dec : Corrects P hx hz R)
    (e : S × T → ℝ) (cut : ℝ) (band : ∀ s, e s < cut → Safe hx hz r s)
    (base : L) (G : Mat L) (g : gramUnit G) (gi : gramUnit Gᴴ)
    (bg : Mat (Gauge S T B)) (V : I × Axis → Mat B)
    (H : Mat (L × Gauge S T B)) (herm : Hᴴ=H)
    (decomp : H=(1:Mat L) ⊗ₖ bg + ∑ a, siteTensor (P a) (V a))
    (χ : L × Gauge S T B → ℂ) (t : ℝ) :
    let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag (fun i : Gauge S T B => if cut ≤ e i.1 then 1 else 0)
    let F := fun a => (1:Mat L) ⊗ₖ ((1:Mat (S × T)) ⊗ₖ V a)
    ProtocolSwapBound.columnRate (SwapTransport.hold H herm) (twist G) χ t ≤
      ∑ a, 2*‖lift L (siteTensor (P a) (1:Mat B))‖*
        Real.sqrt (mass (Q *ᵥ (F a *ᵥ (evolution H t *ᵥ χ)))) := by
  dsimp only
  let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag (fun i : Gauge S T B => if cut ≤ e i.1 then 1 else 0)
  let F := fun a => (1:Mat L) ⊗ₖ ((1:Mat (S × T)) ⊗ₖ V a)
  let D := fun a => lift L (siteTensor (P a) (1:Mat B))
  let K := twist (B := Gauge S T B) G
  let Y := evolution H t *ᵥ χ
  let W := prep L Y
  let bgLift := lift L ((1:Mat L) ⊗ₖ bg)
  have actual : lift L H=bgLift+∑ a, D a*lift L (F a) := by
    change reservoir L H=reservoir L ((1:Mat L) ⊗ₖ bg)+∑ a,
      reservoir L (siteTensor (P a) 1)*reservoir L (F a)
    rw [decomp,map_add,map_sum]
    simp only [F,← map_mul,site_product]
  change ‖(K*reservoir L (DrivenContour.Chip.negI • H)-
    reservoir L (DrivenContour.Chip.negI • H)*K)*W‖ ≤ _
  rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,Matrix.smul_mul,norm_smul]
  simp only [DrivenContour.Chip.negI,norm_neg,Complex.norm_I,one_mul]
  change ‖(K*lift L H-lift L H*K)*W‖ ≤ _
  have step := DecodedProtocol.local_sum bgLift K (lift L Q) D (fun a => lift L (F a)) W
    (opnorm_of_gram _ (twist_unit G g gi)) (spectator_twist_comm G bg).symm
    (fun a => pauli_twist_safe P hx hz margin dec e cut band base G a 1)
    (fun a => (spectator_twist_comm G _).symm)
  dsimp only at step
  rw [← actual] at step
  apply step.trans
  apply Finset.sum_le_sum
  intro a _
  change 2*‖D a‖*‖lift L Q*(lift L (F a)*prep L Y)‖ ≤
    2*‖D a‖*Real.sqrt (mass (Q *ᵥ (F a *ᵥ Y)))
  rw [lift_prep,lift_prep]
  exact mul_le_mul_of_nonneg_left (norm_prep _) (by positivity)

end
end MemoryProofs.DecodedHold

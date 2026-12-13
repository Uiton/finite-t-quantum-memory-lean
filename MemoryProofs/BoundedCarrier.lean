import MemoryProofs.BoundedClean
import MemoryProofs.CSSStaticStore

namespace MemoryProofs.BoundedCarrier
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.BranchExpansion
open MemoryProofs.DrivenContour MemoryProofs.ProtocolMoments MemoryProofs.BoundedBathWork
open MemoryProofs.BoundedCNOTWork MemoryProofs.PhysicalCNOT MemoryProofs.NativeCNOTWork
open MemoryProofs.PhysicalMoments MemoryProofs.Diagonal MemoryProofs.PurifiedCollar
open MemoryProofs.BoundedClean MemoryProofs.BoundedStrip MemoryProofs.CarrierSwap
open scoped Matrix.L2OpNorm Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 768

variable {I A F C J T : Type*} [Fintype I] [DecidableEq I] [Fintype C] [Fintype J]
  [Fintype T] [DecidableEq T]
variable (D : Hardware I A F C J) {Λ m : ℝ} (B : Bath F T Λ m)

def root (u : Params) (R : Mat (Space I)) :=
  ((Real.sqrt (WorkNormalization.freeZ B.energy u.β):ℂ)⁻¹) •
    (R ⊗ₖ heat (realDiag B.energy) (-(u.β:ℂ)/2))

theorem root_square (u : Params) (R : Mat (Space I)) :
    density (root B u R) = prepared B u (R*Rᴴ) := by
  have zp : 0 ≤ WorkNormalization.freeZ B.energy u.β := sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  simp only [density,root,prepared,Matrix.conjTranspose_smul,CarrierSwap.adj_tensor,
    ThermalHistories.heat_adj _ (diag_adj B.energy),Complex.star_def,map_inv₀,map_div₀,map_neg,
    Complex.conj_ofReal,map_ofNat,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← Matrix.mul_kronecker_mul,BathFrames.heat_add]
  rw [show -(u.β:ℂ)/2 + -u.β/2= -u.β by ring,← pow_two,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt zp]

def decay (u : Params) (Λ m : ℝ) :=
  Real.exp (-((rate u m-2*ell₀ u Λ m-ellP D u.β u.ε u.g u.τ Λ m)/8)*u.M)

variable [Fintype A] [Fintype F] [DecidableEq C] [Nonempty T]

/-- Purified mass for any bounded Hermitian pin. Taking the identity
controls the bare collar. Real-time rotated fields are allowed as well. -/
theorem orbit (u : Params) (h : Conditions D u) (R : Mat (Space I))
    (one : (R*Rᴴ).trace=1) (clean : (R*Rᴴ)*realDiag (energy D)=0)
    (hτ : 0 < u.τ) (phys : Bool) {t : ℝ} (ht : 0 ≤ t) (stop : t ≤ u.τ)
    (finish : phys=true → t=u.τ) (t₁ t₂ : ℝ) (Y : Mat T) (hy : Yᴴ=Y) :
    let P := device D B u.τ
    let W := evolution P.H t₂*(P.X phys t*(evolution P.H t₁*root B u R))
    Real.sqrt (hs ((projector D u ⊗ₖ Y)*W)) ≤ ‖Y‖ * decay D u Λ m := by
  let P := device D B u.τ
  let Q := collar (T := T) D u
  let V := TensorDynamics.reservoir (Space I) Y
  have adj : Vᴴ=V := by
    change ((1:Mat (Space I)) ⊗ₖ Y)ᴴ=_
    rw [adj_tensor,hy,Matrix.conjTranspose_one]
    rfl
  have prod (X : Mat T) :
      Q * TensorDynamics.reservoir (Space I) X = projector D u ⊗ₖ X := by
    change (projector D u ⊗ₖ (1:Mat T))*((1:Mat (Space I)) ⊗ₖ X) = _
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have co : Commute Q V := by
    change Q*TensorDynamics.reservoir (Space I) Y = ((1:Mat (Space I)) ⊗ₖ Y)*Q
    rw [prod]
    unfold Q collar
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have one' : (R*Rᴴ).trace.re = 1 := by rw [one]; rfl
  obtain ⟨a,code⟩ := ground_column D _ one' clean
  have first := clean_moment D B u h _ (Matrix.posSemidef_self_mul_conjTranspose R) one' clean
  dsimp only at first
  rw [← root_square] at first
  have work := work_moment D B h.size h.siteCount h.fieldCount (h.time.trans h.strip) h.ep h.gp
    h.drift h.field hτ phys ht stop finish a code
  have tail : Thermal.expect (equilibrium P.H u.β (partition P u.β)) (Q*V^8) ≤
      ‖Y‖^8 * Real.exp (-rate u m*u.M) := by
    unfold V
    rw [← map_pow,prod]
    exact (equilibrium_tail D B u h a code (Y^8)).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (Real.exp_pos _).le)
  obtain ⟨qa,qs⟩ := collar_projection (T := T) D u
  have res := pin_after P.H (P.X phys t) Q V (root B u R) (hermitian D B u.τ).eq
    (X_unitary D B u.τ phys t) qa qs adj co (partition_pos D B u.τ u.β a) (norm_nonneg Y)
    first work tail t₁ t₂
  rw [mass_vector,show Q*V=_ from prod Y] at res
  exact res


def small (u : Params) (W : Mat (Space I × T)) : Prop :=
  ∀ Y : Mat T, Yᴴ=Y → Real.sqrt (hs ((projector D u ⊗ₖ Y)*W)) ≤ ‖Y‖ * decay D u Λ m

/-- The same root works along the first hold, the moving pulse and the
second hold, including the actual lab-frame endpoint. -/
theorem all_stages (u : Params) (h : Conditions D u) (R : Mat (Space I))
    (one : (R*Rᴴ).trace=1) (clean : (R*Rᴴ)*realDiag (energy D)=0) (hτ : 0 < u.τ) :
    let P := device D B u.τ
    let W := root B u R
    (∀ t₁, small D (Λ := Λ) (m := m) u (evolution P.H t₁ * W)) ∧
    (∀ t₁ t, 0 ≤ t → t ≤ u.τ → small D (Λ := Λ) (m := m) u (P.R t * (evolution P.H t₁ * W))) ∧
    (∀ t₁ t₂, small D (Λ := Λ) (m := m) u
      (evolution P.H t₂ * (P.U u.τ * (evolution P.H t₁ * W)))) := by
  let P := device D B u.τ
  have ev0 : evolution P.H 0=1 := by simp [evolution]
  have mov (t₁ t : ℝ) (ht : 0 ≤ t) (stop : t ≤ u.τ) :
      small D (Λ := Λ) (m := m) u (P.R t * (evolution P.H t₁ * root B u R)) := by
    intro Y hy
    have b := orbit D B u h R one clean hτ false ht stop (by intro e; cases e) t₁ 0 Y hy
    dsimp only at b
    rw [Chip.moving_X,ev0,Matrix.one_mul] at b
    exact b
  refine ⟨?_,mov,?_⟩
  · intro t₁
    have b := mov t₁ 0 le_rfl hτ.le
    have iden : P.R 0 = 1 := by simp [Chip.R,Chip.D,Chip.U,evolution]
    rw [iden,Matrix.one_mul] at b
    exact b
  · intro t₁ t₂ Y hy
    have b := orbit D B u h R one clean hτ true hτ.le le_rfl (fun _ => rfl) t₁ t₂ Y hy
    dsimp only at b
    rw [Chip.physical_X _ (drive_adj D B u.τ)] at b
    exact b

section Rows
open MemoryProofs.SafeSwap MemoryProofs.CSSStaticHardware

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable (rx : X → CNOT.Bits I) (rz : Z → CNOT.Bits I)
local notation "Sites" => Bool × I
local notation "Fields" => Sites × Axis

/-- Binary CSS input. The check basis, trial vector, site supports,
per-label norms and both label counts are internal to this statement. -/
theorem from_rows (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    {width q : ℕ} (geometry : Geometry rx rz width q)
    (A : Sites ⊕ Fields → Mat Bool) (herm : ∀ l, (A l)ᴴ=A l)
    (bath : Bath Fields T Λ m) (u : Params)
    (size : u.M=2*Fintype.card I) (degree : u.q=q)
    (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g)
    (disorder : ∀ a, ‖A (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖A (.inr j)‖ ≤ u.g)
    (gamma : u.γ*u.q ≤ u.b/2) (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (hz : 1 ≤ u.z) (hτ : 0 < u.τ) :
    let D := hardware rx rz orth geometry A herm
    let P := device D bath u.τ
    ∃ R : Mat (Space I), (R*Rᴴ).trace=1 ∧ (R*Rᴴ)*realDiag (energy D)=0 ∧
      let W := root bath u R
      (∀ t₁, small D (Λ := Λ) (m := m) u (evolution P.H t₁ * W)) ∧
      (∀ t₁ t, 0 ≤ t → t ≤ u.τ → small D (Λ := Λ) (m := m) u (P.R t * (evolution P.H t₁ * W))) ∧
      (∀ t₁ t₂, small D (Λ := Λ) (m := m) u
        (evolution P.H t₂ * (P.U u.τ * (evolution P.H t₁ * W)))) := by
  intro D P
  obtain ⟨a,ha⟩ := zero_column rx rz orth
  obtain ⟨R,one,clean⟩ := CSSStaticStore.clean_column D.e a ha
  rw [← energy_eq D] at clean
  have sc : Fintype.card Sites=u.M := by rw [size,Fintype.card_prod,Fintype.card_bool]
  have fc : Fintype.card Fields=3*u.M := by
    rw [Fintype.card_prod,sc,show Fintype.card Axis=3 by decide,mul_comm]
  have h : Conditions D u := ⟨size,sc,fc,degree,(fun _ => le_rfl),
    (fun a => (insertion_norm _ _).trans (disorder a)),
    (fun j => (insertion_norm _ _).trans (field j)),gamma,hT,hTβ,ep,gp,hz⟩
  exact ⟨R,one,clean,all_stages D bath u h R one clean hτ⟩

end Rows

end
end MemoryProofs.BoundedCarrier

import MemoryProofs.SyndromeEnergy
import MemoryProofs.NativeCNOTWork

namespace MemoryProofs.DecodedPulse
open Matrix Finset MemoryProofs.Thermal MemoryProofs.SafeSwap
open MemoryProofs.CarrierSwap MemoryProofs.DecodedHold MemoryProofs.TensorDynamics
open MemoryProofs.SwapTransport
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 3000000

variable {I L S T B : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B] [AddCommGroup S] [AddCommGroup T]

/-- A common polynomial decoder radius gives one safe-input identity
for the entire coherent Pauli expansion. The rotated operator retains
its own norm, independently of the sum of the expansion coefficients. -/
theorem expanded_twist_safe {N : Type*} [Fintype N]
    (P : I × Axis → Mat (Chip L S T)) (hx : I → S) (hz : I → T) {r R : ℝ}
    (dec : Corrects P hx hz R) (base : L) (G : Mat L)
    (good : S × T → Prop) (band : ∀ s, good s → Safe hx hz r s)
    (w : N → Word I) (coef : N → ℂ)
    (shortX : ∀ n, r+wx (w n)<R) (shortZ : ∀ n, r+wz (w n)<R)
    (D : Mat (Chip L S T)) (expansion : D=∑ n, coef n • wordMatrix P (w n)) (V : Mat B) :
    let F := (1:Mat L) ⊗ₖ safeGauge (B := B) good
    let A := lift L (siteTensor D V)
    (A*twist G-twist G*A)*lift L F=0 := by
  dsimp only
  let F := (1:Mat L) ⊗ₖ safeGauge (B := B) good
  let A := fun n => lift L (siteTensor (wordMatrix P (w n)) V)
  have linear : lift L (siteTensor D V)=∑ n, coef n • A n := by
    rw [expansion]
    change reservoir L (siteTensor (∑ n, coef n • wordMatrix P (w n)) V) = _
    have tens : ((∑ n, coef n • wordMatrix P (w n)) ⊗ₖ V) =
        ∑ n, coef n • (wordMatrix P (w n) ⊗ₖ V) := by
      ext ⟨i,b⟩ ⟨j,c⟩
      simp only [Matrix.kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
        Finset.sum_mul,mul_assoc]
    simp only [siteTensor,tens,map_sum,map_smul,A]
    rfl
  rw [linear]
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,← sum_sub_distrib,
    ← smul_sub]
  apply sum_eq_zero
  intro n _
  rw [site_twist_safe (wordMatrix P (w n)) V G base good
    (fun s hs => DecodedSafety.safe_word P hx hz (w n) (shortX n) (shortZ n) dec (band s hs))]
  simp

/-- A decomposed moving-frame generator obeys the pinned rate bound once
each rotated spin letter has a short Pauli expansion. The bath factors may
be time dependent and the carrier is arbitrary. -/
theorem moving_column_rate {J N : Type*} [Fintype J] [Fintype N]
    (P : I × Axis → Mat (Chip L S T)) (hx : I → S) (hz : I → T) {r R : ℝ}
    (dec : Corrects P hx hz R) (base : L)
    (good : S × T → Prop) (band : ∀ s, good s → Safe hx hz r s)
    (w : J → N → Word I) (coef : J → N → ℂ)
    (shortX : ∀ j n, r+wx (w j n)<R) (shortZ : ∀ j n, r+wz (w j n)<R)
    (A : J → Mat (Chip L S T)) (expand : ∀ j, A j=∑ n, coef j n • wordMatrix P (w j n))
    (V : J → Mat B) (path : Path (L × Gauge S T B)) (s : ℝ)
    (generator : path.gen s=∑ j, siteTensor (A j) (V j))
    (χ : L × Gauge S T B → ℂ) :
    let Q := 1-((1:Mat L) ⊗ₖ safeGauge (B := B) good)
    let F := fun j => (1:Mat L) ⊗ₖ ((1:Mat (S × T)) ⊗ₖ V j)
    ProtocolSwapBound.columnRate path CarrierSwap.swap χ s ≤
      ∑ j, 2*‖lift L (siteTensor (A j) (1:Mat B))‖*
        Real.sqrt (mass (Q *ᵥ (F j *ᵥ (path.u s *ᵥ χ)))) := by
  dsimp only
  let Q := 1-((1:Mat L) ⊗ₖ safeGauge (B := B) good)
  let F := fun j => (1:Mat L) ⊗ₖ ((1:Mat (S × T)) ⊗ₖ V j)
  let D := fun j => lift L (siteTensor (A j) (1:Mat B))
  have prod (j : J) : siteTensor (A j) (1:Mat B)*F j=siteTensor (A j) (V j) := by
    have eq : F j=siteTensor 1 (V j) := by
      ext ⟨i,u,b⟩ ⟨l,v,c⟩
      by_cases hl : i=l <;> by_cases hs : u=v <;>
        simp [F,siteTensor_apply,Matrix.kronecker_apply,Matrix.one_apply,hl,hs]
    rw [eq,siteTensor,siteTensor,siteTensor,← map_mul,← Matrix.mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul]
  have actual : lift L (path.gen s)=(0:Mat (L × (L × Gauge S T B)))+∑ j, D j*lift L (F j) := by
    rw [generator,zero_add]
    change reservoir L (∑ j, siteTensor (A j) (V j))=_
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    change lift L (siteTensor (A j) (V j))=lift L (siteTensor (A j) (1:Mat B))*lift L (F j)
    rw [← lift_product,prod]
  have complement : 1-lift L Q=lift L ((1:Mat L) ⊗ₖ safeGauge (B := B) good) := by
    change 1-reservoir L Q=_
    simp only [Q,map_sub,map_one,sub_sub_cancel]
    rfl
  have safe (j : J) : (D j*CarrierSwap.swap-CarrierSwap.swap*D j)*(1-lift L Q)=0 := by
    rw [complement]
    have h := expanded_twist_safe P hx hz dec base (1:Mat L) good band (w j) (coef j)
      (shortX j) (shortZ j) (A j) (expand j) (1:Mat B)
    simpa only [D,twist_identity] using h
  exact AnalyticProtocol.local_rate path CarrierSwap.swap χ s Q 0 D F
    (opnorm_of_gram _ swap_self) (Commute.zero_left _) actual safe
    (fun j => (DecodedSafety.spectator_comm ((1:Mat (S × T)) ⊗ₖ V j)).symm)

/-- Integrating the moving column rate yields the full pulse displacement
in terms of bounds for the actual evolving pinned columns. -/
theorem moving_displacement {J N : Type*} [Fintype J] [Fintype N]
    (P : I × Axis → Mat (Chip L S T)) (hx : I → S) (hz : I → T) {r R : ℝ}
    (dec : Corrects P hx hz R) (base : L)
    (good : S × T → Prop) (band : ∀ s, good s → Safe hx hz r s)
    (A : ℝ → J → Mat (Chip L S T)) (V : ℝ → J → Mat B)
    (path : Path (L × Gauge S T B)) (χ : L × Gauge S T B → ℂ) {τ rate : ℝ}
    (hτ : 0 ≤ τ)
    (generator : ∀ s ∈ Set.Ico 0 τ, path.gen s=∑ j, siteTensor (A s j) (V s j))
    (expand : ∀ s ∈ Set.Ico 0 τ, ∃ (w : J → N → Word I) (coef : J → N → ℂ),
      (∀ j n, r+wx (w j n)<R) ∧ (∀ j n, r+wz (w j n)<R) ∧
        (∀ j, A s j=∑ n, coef j n • wordMatrix P (w j n)))
    (major : ∀ s ∈ Set.Ico 0 τ,
      let Q := 1-((1:Mat L) ⊗ₖ safeGauge (B := B) good)
      let F := fun j => (1:Mat L) ⊗ₖ ((1:Mat (S × T)) ⊗ₖ V s j)
      (∑ j, 2*‖lift L (siteTensor (A s j) (1:Mat B))‖*
        Real.sqrt (mass (Q *ᵥ (F j *ᵥ (path.u s *ᵥ χ))))) ≤ rate) :
    ‖(lift L (path.u τ)*CarrierSwap.swap-CarrierSwap.swap*lift L (path.u τ))*prep L χ‖ ≤ rate*τ := by
  apply ProtocolSwapBound.segment path CarrierSwap.swap χ hτ
  intro s hs
  obtain ⟨w,coef,hxw,hzw,eq⟩ := expand s hs
  exact (moving_column_rate P hx hz dec base good band w coef hxw hzw (A s)
    eq (V s) path s (generator s hs) χ).trans (major s hs)

section TensorGenerator
open MemoryProofs.Gibbs MemoryProofs.DrivenContour
variable {X E A C : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [Fintype A] [Fintype C]

/-- The native tensor Hamiltonian has one moving spin and reservoir
letter per original label. The inverse rotation uses the physical free
spin drive and free bath on both sides of the same letter. -/
theorem tensor_moving_generator
    (Hbath : Mat E) (drive : Mat X) (check : C → Mat X) (site : A → Mat X) (field : A → Mat E)
    (h₁ : ((TensorDynamics.chip Hbath drive check site field).H+
      (TensorDynamics.chip Hbath drive check site field).control)ᴴ =
      (TensorDynamics.chip Hbath drive check site field).H+
      (TensorDynamics.chip Hbath drive check site field).control)
    (h₂ : (TensorDynamics.chip Hbath drive check site field).driveFreeᴴ =
      (TensorDynamics.chip Hbath drive check site field).driveFree)
    (s : ℝ) :
    let P := TensorDynamics.chip Hbath drive check site field
    let Ds := evolution drive s
    let Db := evolution Hbath s
    let Ls : C ⊕ A → Mat X := Sum.elim check site
    let Lb : C ⊕ A → Mat E := Sum.elim (fun _ => 1) field
    (moving (P.H+P.control) P.driveFree h₁ h₂).gen s =
      ∑ j : C ⊕ A, (Dsᴴ*(Chip.negI • Ls j)*Ds) ⊗ₖ (Dbᴴ*Lb j*Db) := by
  dsimp only
  let P := TensorDynamics.chip Hbath drive check site field
  rw [(driven_orbit P h₁ h₂ s).2,TensorDynamics.pulse_free]
  rw [Finset.smul_sum,Matrix.mul_sum,Matrix.sum_mul]
  apply sum_congr rfl
  intro j _
  have letters : P.driveTerms j =
      (Sum.elim check site j) ⊗ₖ (Sum.elim (fun _ => (1:Mat E)) field j) := by
    cases j <;> rfl
  rw [letters,← Matrix.smul_kronecker,TensorDynamics.conjugate]

end TensorGenerator

section Native
open MeasureTheory MemoryProofs.Gibbs MemoryProofs.PhysicalCNOT
open MemoryProofs.NativeCNOTWork MemoryProofs.PhysicalBank MemoryProofs.DrivenContour
variable {Q A C J E : Type*} [Fintype Q] [DecidableEq Q] [Fintype A]
  [Fintype C] [DecidableEq C] [Fintype J] [Fintype E] [DecidableEq E]

omit [DecidableEq C] in
/-- The exact finite Gaussian pulse carries checks and scalar disorder
as well as independently rotated bath fields in the physical
check eigenbasis used by the native contour. -/
theorem gaussian_moving_generator (D : Hardware Q A E C J)
    (μ : E → Measure ℝ) (β τ s : ℝ) (m k : ℕ) :
    let P := D.finiteChip μ β τ m k
    let Ds := evolution (D.drive τ) s
    let Db := evolution (PhysicalBank.free E m (k+1)) s
    let Ls : C ⊕ (A ⊕ E) → Mat (Space Q) := Sum.elim (fun j => Diagonal.realDiag (D.e j)) D.bareSite
    let Lb : C ⊕ (A ⊕ E) → Mat (Config E m (k+1)) :=
      fun l => WorkSamples.fieldAt μ β m k 0 (NativeGaussianWork.realLabel l)
    (moving (P.H+P.control) P.driveFree (D.finiteChip_total_hermitian μ β τ m k)
      (D.finiteChip_drive_hermitian μ β τ m k)).gen s =
      ∑ j : C ⊕ (A ⊕ E), (Dsᴴ*(Chip.negI • Ls j)*Ds) ⊗ₖ (Dbᴴ*Lb j*Db) := by
  dsimp only
  have h := tensor_moving_generator (PhysicalBank.free E m (k+1)) (D.drive τ)
    (fun j => Diagonal.realDiag (D.e j)) D.bareSite
    (fun l => WorkSamples.fieldAt μ β m k 0 (NativeGaussianWork.heatLabel l))
    (D.finiteChip_total_hermitian μ β τ m k) (D.finiteChip_drive_hermitian μ β τ m k) s
  dsimp only at h
  refine h.trans ?_
  apply sum_congr rfl
  intro j _
  cases j <;> rfl

end Native

end
end MemoryProofs.DecodedPulse

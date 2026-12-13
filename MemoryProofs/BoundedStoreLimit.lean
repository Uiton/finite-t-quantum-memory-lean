import MemoryProofs.BathTraceLimit

namespace MemoryProofs.BoundedStoreLimit
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalCNOT MemoryProofs.PhysicalMoments MemoryProofs.NativeCNOTWork
open MemoryProofs.BoundedCarrier MemoryProofs.BoundedStore MemoryProofs.BoundedCNOTWork
open MemoryProofs.NormalBath MemoryProofs.BathRows MemoryProofs.BathTraceLimit
open MemoryProofs.SafeSwap MemoryProofs.GaussianEndpoint MemoryProofs.CarrierSwap
open MemoryProofs.OperationalLimit MemoryProofs.DecodedSpinRepresentation
open scoped Topology Matrix.L2OpNorm ComplexConjugate ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024
variable {Ω : Type*} [DecidableEq Ω] {Λ m : ℝ}

section Physical
variable {I A F C J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [Fintype C] [Fintype J]
variable (D : Hardware I A F C J) (u : Params) (b : Model F Ω u.β Λ m)

def program (t₁ t₂ : ℝ) : Family (Space I) Ω := fun d =>
  let P := device D (b.box d) u.τ
  evolution P.H t₂*P.U u.τ*evolution P.H t₁

theorem stages {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (hτ : 0 < u.τ) :
    Regular (program D u b t₁ t₂) ∧ Regular (fun d => (program D u b t₁ t₂ d)ᴴ) := by
  let A₀ (j : F) := D.bareSite (.inr j)
  let P (d : Finset Ω) := device D (b.box d) u.τ
  have wait (d) : b.joint D.spinHamiltonian A₀ d = (P d).H := (joint D (b.box d) _).symm
  have pulse (d) : b.joint (D.spinHamiltonian + D.drive u.τ) A₀ d =
      (P d).H + (P d).control := by
    rw [← wait d]
    change _ = _ + TensorDynamics.system (↥d) (D.drive u.τ)
    unfold Model.joint SpinPartition.joint
    rw [map_add]
    abel
  have hold {t : ℝ} (ht : 0 ≤ t) := b.real_time D.spinHamiltonian A₀ ht
    (fun d => by rw [wait]; exact hermitian D (b.box d) _)
  have gate := b.real_time (D.spinHamiltonian+D.drive u.τ) A₀ hτ.le
    (fun d => by rw [pulse]; exact total_adj D (b.box d) _)
  simp only [wait] at hold
  simp only [pulse] at gate
  constructor
  · exact ((hold h₂).1.mul gate.1).mul (hold h₁).1
  · simp only [program,Matrix.conjTranspose_mul]
    exact (hold h₁).2.mul (gate.2.mul (hold h₂).2)

variable {L S T : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T]
variable (U : Matrix (Space I) (Chip L S T) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
  (R : Mat (Space I))

def finiteChannel (t₁ t₂ : ℝ) (d : Finset Ω) : Channel L L :=
  let ψ := carrier (jointFrame (B := ↥d) (D.Vᴴ*U)) (root (b.box d) u R)
  let frame := bathFrame D (b.box d) U left right
  ReducedChannel.reduced (DecodedProtocol.output (frame (program D u b t₁ t₂ d)) ψ)

/-- The operational infinite-bath channel is specified by an absolutely
dominated thermal sum of the limiting matrix elements of the protocol. -/
def channel (t₁ t₂ : ℝ) : Channel L L :=
  DecodedThermalLimit.post (readout (D.Vᴴ*U))
    (BathTraceLimit.output b (program D u b t₁ t₂) (R*Rᴴ) (inputOp (D.Vᴴ*U)))

theorem identify (t₁ t₂ : ℝ) (d : Finset Ω) :
    let op := inputOp (D.Vᴴ*U)
    let X := fun r i => program D u b t₁ t₂ d * TensorDynamics.system (↥d) (op r i) * root (b.box d) u R
    finiteChannel D u b U left right R t₁ t₂ d =
      DecodedThermalLimit.post (readout (D.Vᴴ*U)) (ReducedChannel.reduced (SpinInstruments.columns X)) := by
  have l : (D.Vᴴ*U)ᴴ*(D.Vᴴ*U)=1 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc D.V D.Vᴴ,mul_eq_one_comm.mp D.unit,Matrix.one_mul,left]
  have r : (D.Vᴴ*U)*(D.Vᴴ*U)ᴴ=1 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ,right,Matrix.one_mul,D.unit]
  exact (finite_representation (D.Vᴴ*U) l r (program D u b t₁ t₂ d) (root (b.box d) u R)).symm

theorem entries [Nonempty Ω] {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (hτ : 0 < u.τ)
    (i j a c : L) :
    Tendsto (fun d => finiteChannel D u b U left right R t₁ t₂ d i j a c)
      atTop (𝓝 (channel D u b U R t₁ t₂ i j a c)) := by
  obtain ⟨v,w⟩ := stages D u b h₁ h₂ hτ
  have lim := spin_entries b _ v w (R*Rᴴ) (inputOp (D.Vᴴ*U))
    (fun d => root (b.box d) u R) (fun d => root_square (b.box d) u R) i j
  simp only [identify,channel,DecodedThermalLimit.post]
  exact tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun l _ => (lim k l).mul_const _

theorem diamond_limit [Nonempty Ω] {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (hτ : 0 < u.τ) :
    Tendsto (fun d => diamond (finiteChannel D u b U left right R t₁ t₂ d - channel D u b U R t₁ t₂))
      atTop (𝓝 0) := diamond_net _ _ (entries D u b U left right R h₁ h₂ hτ)

end Physical

open MemoryProofs.CSSBoundedStore

private theorem gate_unique {L S T : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq S] [DecidableEq T] (s : S × T) (G H : Mat L)
    (eq : CSSFrame.selectCol s*G = CSSFrame.selectCol s*H) : G=H := by
  ext i j
  simpa [Matrix.mul_apply,CSSFrame.selectCol,ite_mul] using congrFun (congrFun eq (i,s)) j

open MemoryProofs.CSSBinaryDistance MemoryProofs.CSSStaticHardware
open MemoryProofs.CSSDecoderOrbit MemoryProofs.CSSConePauli MemoryProofs.Barrier MemoryProofs.SyndromeEnergy
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSPulseChart MemoryProofs.CSSPairedEnergy
variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z]
variable (rx : X → CNOT.Bits I) (rz : Z → CNOT.Bits I)
local notation "Sites" => Bool × I
local notation "Fields" => Sites × Axis
local notation "Checks" => (X × Bool) ⊕ (Z × Bool)
local notation "R₁" => fun a : X × Bool => bankRow (Prod.snd a) (rx (Prod.fst a))
local notation "R₂" => fun a : Z × Bool => bankRow (Prod.snd a) (rz (Prod.fst a))
variable (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
local notation "Cb" => CSSSyndromeBasis.labeledBasis R₁ R₂ (paired_orth rx rz orth)
local notation "Log" => Logical R₁ R₂ Cb
local notation "Dec" => decoder R₁ R₂ Cb (minimumWords R₁ R₂)

/-- Normal bounded baths. A single decoded gate works for every
normalized clean root and every finite-coordinate exhaustion. -/
theorem normal_from_rows [Nonempty Ω] [Fintype (rowMap R₁).range] [Fintype (rowMap R₂).range]
    {width q : ℕ} (geometry : Geometry rx rz width q)
    (A : Sites ⊕ Fields → Mat Bool) (herm : ∀ l, (A l)ᴴ=A l)
    (u : Params) (b : Model Fields Ω u.β Λ m)
    (size : u.M=2*Fintype.card I) (degree : u.q=q)
    (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g)
    (disorder : ∀ a, ‖A (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖A (.inr j)‖ ≤ u.g)
    (gamma : u.γ*u.q ≤ u.b/2) (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (hz : 1 ≤ u.z) (hτ : 0 < u.τ)
    {κ R : ℝ} (κ₀ : 0 < κ) (hx : Sound (rowMap rz) κ) (hzSound : Sound (rowMap rx) κ)
    (speed : u.b*u.M/κ+2*(width:ℝ)<R) (endpoint : 2*(u.b*u.M/κ)<R)
    (d : ℕ) (margin : 2*R ≤ d)
    (dx : Distance rz rx d) (dz : Distance rx rz d)
    (t₁ t₂ : ℝ) (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) :
    let D := hardware rx rz orth geometry A herm
    let U := decoderLift Dec
    ∃ (left : Uᴴ*U=1) (right : U*Uᴴ=1) (G : Mat Log),
      gramUnit G ∧ DecodedCNOT.spinGate U*CSSFrame.selectCol 0=CSSFrame.selectCol 0*G ∧
      (∃ R₀ : Mat (Space I), (R₀*R₀ᴴ).trace=1 ∧ (R₀*R₀ᴴ)*Diagonal.realDiag (BoundedClean.energy D)=0) ∧
      ∀ R₀ : Mat (Space I), (R₀*R₀ᴴ).trace=1 → (R₀*R₀ᴴ)*Diagonal.realDiag (BoundedClean.energy D)=0 →
        let out := channel D u b U R₀ t₁ t₂
      CP out ∧ TP out ∧
      Tendsto (fun k => diamond (finiteChannel D u b U left right R₀ t₁ t₂ k - out)) atTop (𝓝 0) ∧
      diamond (out-(fun i j a c => G a i*conj (G c j))) ≤ budget D u t₁ t₂ Λ m := by
  intro D U
  have boxes (k : Finset Ω) [Nonempty (↥k)] :=
    CSSBoundedStore.channel_from_rows rx rz orth geometry A herm (b.box k) u size degree ep gp
      disorder field gamma hT hTβ hz hτ κ₀ hx hzSound speed endpoint d margin dx dz t₁ t₂ h₁ h₂
  let k₀ : Finset Ω := {Classical.arbitrary Ω}
  letI : Nonempty (↥k₀) := ⟨⟨_,mem_singleton_self _⟩⟩
  obtain ⟨left,right,G,g,enc,exist,_⟩ := boxes k₀
  refine ⟨left,right,G,g,enc,exist,?_⟩
  intro R₀ one clean
  apply inherit_bound b _ _ _ (entries D u b U left right R₀ h₁ h₂ hτ)
  intro k hk
  letI : Nonempty (↥k) := hk.to_subtype
  obtain ⟨l,r,G',_,enc',_,finite⟩ := boxes k
  have eq : G=G' := gate_unique _ G G' (enc.symm.trans enc')
  subst G'
  exact finite R₀ one clean

end
end MemoryProofs.BoundedStoreLimit

import MemoryProofs.BoundedStoreLimit

namespace MemoryProofs.BoundedLadder
open MemoryProofs.NormalBath MemoryProofs.Thermal
open Matrix Finset
open scoped Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024

/-- Two interleaved matchings on all energy levels. The unmatched
vacuum in the odd matching is fixed. -/
def flip (b : Bool) (n : ℕ) := if n%2=b.toNat then n+1 else n-1

theorem involutive (b : Bool) : Function.Involutive (flip b) := by
  intro n
  cases b <;> simp only [flip,Bool.toNat_false,Bool.toNat_true] <;> split_ifs <;> omega

def entry (b : Bool) (x y : ℕ) : ℂ := if flip b x=y then 1 else 0

theorem herm (b : Bool) (x y : ℕ) : star (entry b y x)=entry b x y := by
  have iff : flip b y=x ↔ flip b x=y := by
    constructor <;> rintro rfl <;> exact involutive b _
  simp [entry,iff]

/-- Uniform contraction even for boxes cutting through matched pairs. -/
theorem contraction (b : Bool) (d : Finset ℕ) :
    ‖Matrix.of (fun x y : ↥d => entry b x y)‖ ≤ 1 := by
  let A := Matrix.of (fun x y : ↥d => entry b x y)
  let w : ↥d → ℂ := fun x => if flip b x ∈ d then 1 else 0
  have gram : Aᴴ*A=Matrix.diagonal w := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,A,Matrix.of_apply,herm]
    by_cases h : flip b x ∈ d
    · let t : ↥d := ⟨flip b x,h⟩
      rw [sum_eq_single t]
      · have e : flip b t=x.val := involutive b x
        have first : entry b x t = 1 := if_pos rfl
        rw [first,one_mul]
        simp [entry,e,Matrix.diagonal_apply,w,h,Subtype.val_inj]
      · intro k _ ne
        have n : flip b x ≠ k.val := fun he => ne (Subtype.ext he.symm)
        simp [entry,n]
      · simp
    · have zero (k : ↥d) : entry b x k=0 := by
        have ne : flip b x ≠ k.val := fun he => h (he.symm ▸ k.property)
        simp [entry,ne]
      simp [zero,Matrix.diagonal_apply,w,h]
  have bound : ‖Matrix.diagonal w‖ ≤ 1 := by
    apply Diagonal.diag_norm_le _ zero_le_one
    intro i
    unfold w
    split <;> simp
  rw [← gram,Matrix.l2_opNorm_conjTranspose_mul_self] at bound
  change ‖A‖ ≤ 1
  nlinarith [norm_nonneg A]

theorem normal {β : ℝ} (h : 0 < β) : Summable (fun n : ℕ => Real.exp (-β*n)) := by
  have lt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simpa only [← Real.exp_nat_mul,mul_comm] using
    summable_geometric_of_lt_one (Real.exp_pos _).le lt


variable {F : Type*} {β : ℝ}

def ladder (tag : F → Bool) (h : 0 < β) : Model F ℕ β 1 1 where
  E n := n
  field j := entry (tag j)
  herm j := herm (tag j)
  bound j := contraction (tag j)
  near j n := (n:ℝ) - (min n (flip (tag j) n) : ℕ)
  low _ _ := sub_nonneg.mpr (by exact_mod_cast min_le_left _ _)
  high j n := by
    have le : n ≤ 1 + min n (flip (tag j) n) := by unfold flip; split <;> omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast le)
  remote j x y nz := by
    have eq : flip (tag j) x=y := by by_contra e; simp [entry,e] at nz
    subst y
    rw [involutive _ _,min_comm]
    ring
  width := zero_le_one
  amplitude := zero_le_one
  temp := h
  normal := normal h

/-- With both matchings present no nonempty finite energy cutoff is
invariant under the field family. -/
theorem escapes (tag : F → Bool) (onto : Function.Surjective tag) (h : 0 < β)
    (d : Finset ℕ) (hd : d.Nonempty) :
    ∃ j, ∃ x ∈ d, ∃ y ∉ d, (ladder tag h).field j x y=1 := by
  let x := d.max' hd
  have pick : ∃ b : Bool, x%2=b.toNat := by
    by_cases e : x%2=0
    · exact ⟨false,e⟩
    · exact ⟨true,by simp; omega⟩
  obtain ⟨b,hb⟩ := pick
  obtain ⟨j,hj⟩ := onto b
  exact ⟨j,x,d.max'_mem hd,x+1,fun hy => (Nat.not_succ_le_self x) (d.le_max' _ hy),
    by simp [ladder,entry,flip,hj,hb]⟩

open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalCNOT MemoryProofs.PhysicalMoments MemoryProofs.NativeCNOTWork
open MemoryProofs.BoundedCarrier MemoryProofs.BoundedStore MemoryProofs.BoundedCNOTWork
open MemoryProofs.NormalBath MemoryProofs.BathRows MemoryProofs.BathTraceLimit
open MemoryProofs.SafeSwap MemoryProofs.GaussianEndpoint MemoryProofs.CarrierSwap
open MemoryProofs.OperationalLimit MemoryProofs.DecodedSpinRepresentation
open scoped Topology Matrix.L2OpNorm ComplexConjugate ComplexOrder Kronecker
open MemoryProofs.BoundedStoreLimit MemoryProofs.CSSBoundedStore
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

/-- A concrete infinite reservoir with fields for all three axes, with no
invariant finite coordinate box. The two banks use different matchings. -/
theorem ladder_from_rows [Nonempty I] [Fintype (rowMap R₁).range] [Fintype (rowMap R₂).range]
    {width q : ℕ} (geometry : Geometry rx rz width q)
    (A : Sites ⊕ Fields → Mat Bool) (herm : ∀ l, (A l)ᴴ=A l)
    (u : Params) (temp : 0 < u.β)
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
    let b := ladder (fun j : Fields => j.1.1) temp
    (∀ k : Finset ℕ, k.Nonempty → ∃ j, ∃ n ∈ k, ∃ y ∉ k, b.field j n y=1) ∧
    ∃ (left : Uᴴ*U=1) (right : U*Uᴴ=1) (G : Mat Log),
      gramUnit G ∧ DecodedCNOT.spinGate U*CSSFrame.selectCol 0=CSSFrame.selectCol 0*G ∧
      (∃ R₀ : Mat (Space I), (R₀*R₀ᴴ).trace=1 ∧ (R₀*R₀ᴴ)*Diagonal.realDiag (BoundedClean.energy D)=0) ∧
      ∀ R₀ : Mat (Space I), (R₀*R₀ᴴ).trace=1 → (R₀*R₀ᴴ)*Diagonal.realDiag (BoundedClean.energy D)=0 →
        let out := channel D u b U R₀ t₁ t₂
      CP out ∧ TP out ∧
      Tendsto (fun k => diamond (finiteChannel D u b U left right R₀ t₁ t₂ k - out)) atTop (𝓝 0) ∧
      diamond (out-(fun i j a c => G a i*conj (G c j))) ≤ budget D u t₁ t₂ 1 1 := by
  intro D U b
  refine ⟨escapes _ ?_ temp,normal_from_rows rx rz orth geometry A herm u b size degree ep gp
    disorder field gamma hT hTβ hz hτ κ₀ hx hzSound speed endpoint d margin dx dz t₁ t₂ h₁ h₂⟩
  exact fun a => ⟨((a,Classical.arbitrary I),Axis.X),rfl⟩

end
end MemoryProofs.BoundedLadder

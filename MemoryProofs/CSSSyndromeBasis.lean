import MemoryProofs.CSSPacketFrequencies
import MemoryProofs.CheckEigenbasis

namespace MemoryProofs.CSSSyndromeBasis
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSDecodedPauli MemoryProofs.LogisticLocal
open MemoryProofs.PacketCheckReadout
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

private def bitOf (x : Bool) : ZMod 2 := if x then 1 else 0

private def had : Mat Bool := fun a b => if a && b then -1 else 1

private theorem had_inverse : ((1/2:ℂ) • had)*had=1 := by
  ext x y
  cases x <;> cases y <;>
    norm_num [had,Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,Fintype.univ_bool]

private theorem had_move : had*spin .X=spin .Z*had := by
  ext x y
  cases x <;> cases y <;>
    norm_num [had,spin,zSpin,PrivatePacket.flip,Matrix.mul_apply,Matrix.diagonal_apply,Fintype.univ_bool]

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem z_factor (r : Bits I) (i : I) :
    factor (Function.Embedding.refl I) r .Z i =
      Matrix.diagonal (fun b => PhysicalCNOT.sign (r i*bitOf b)) := by
  have mem : i ∈ patch (Function.Embedding.refl I) r ↔ r i ≠ 0 :=
    chip_mem_patch (Function.Embedding.refl I) r i
  unfold factor
  by_cases zero : r i=0
  · rw [if_neg (fun h => (mem.mp h) zero)]
    simp [zero]
  · rw [if_pos (mem.mpr zero)]
    have one : r i=1 := by
      generalize r i=a at zero ⊢
      fin_cases a <;> simp_all
    ext x y
    cases x <;> cases y <;> simp [one,spin,zSpin,bitOf,PhysicalCNOT.sign,Matrix.diagonal_apply]

/-- In the computational basis every Z-row sign is the character of
the actual binary dot product with that basis word. -/
theorem z_check_diagonal (r : Bits I) :
    check (Function.Embedding.refl I) r .Z =
      Matrix.diagonal (fun u : I → Bool => PhysicalCNOT.sign (∑ i, r i*bitOf (u i))) := by
  ext x y
  simp only [check,ModeTensor.tensor,z_factor]
  by_cases eq : x=y
  · subst y
    simp only [Matrix.diagonal_apply_eq]
    have prodSign (s : Finset I) :
        (∏ i ∈ s, PhysicalCNOT.sign (r i*bitOf (x i))) =
        PhysicalCNOT.sign (∑ i ∈ s, r i*bitOf (x i)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s fresh ih => rw [prod_insert fresh,ih,sum_insert fresh,PhysicalCNOT.sign_add]
    exact prodSign univ
  · obtain ⟨i,ne⟩ := Function.ne_iff.mp eq
    rw [Matrix.diagonal_apply_ne _ eq]
    exact prod_eq_zero (mem_univ i) (Matrix.diagonal_apply_ne _ ne)

private theorem had_check (r : Bits I) :
    ModeTensor.tensor (fun _ : I => had)*check (Function.Embedding.refl I) r .X =
      check (Function.Embedding.refl I) r .Z*ModeTensor.tensor (fun _ : I => had) := by
  simp only [check,ModeTensor.mul]
  apply congrArg ModeTensor.tensor
  funext i
  by_cases h : i ∈ patch (Function.Embedding.refl I) r
  · simpa only [factor,if_pos h] using had_move
  · simp [factor,h]

private theorem had_injective_vec (v : (I → Bool) → ℂ) (nz : v ≠ 0) :
    ModeTensor.tensor (fun _ : I => had) *ᵥ v ≠ 0 := by
  intro h
  let Q : Mat (I → Bool) := ModeTensor.tensor (fun _ : I => (1/2:ℂ) • had)
  have inv : Q*ModeTensor.tensor (fun _ : I => had)=1 := by
    simp only [Q,ModeTensor.mul,had_inverse,ModeTensor.one]
  apply nz
  rw [← Matrix.one_mulVec v,← inv,← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]

private theorem sign_match (a : ZMod 2) (b : Bool)
    (same : PhysicalCNOT.sign a=(sign b:ℂ)) : decide (a ≠ 0)=b := by
  by_cases z : a=0 <;> cases b <;> norm_num [PhysicalCNOT.sign,sign,z] at same ⊢

variable {D : Type*}

private theorem z_label (rows : D → Bits I) (b : D → Bool)
    (v : (I → Bool) → ℂ) (nz : v ≠ 0)
    (eigen : ∀ i, check (Function.Embedding.refl I) (rows i) .Z *ᵥ v=(sign (b i):ℂ) • v) :
    ∃ u : (rowMap rows).range, ∀ i, decide (u.val i ≠ 0)=b i := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  refine ⟨⟨rowMap rows (fun i => bitOf (x i)),⟨_,rfl⟩⟩,?_⟩
  intro i
  have eq := congrFun (eigen i) x
  rw [z_check_diagonal] at eq
  simp only [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at eq
  exact sign_match _ _ (mul_right_cancel₀ hx eq)

private theorem x_label (rows : D → Bits I) (b : D → Bool)
    (v : (I → Bool) → ℂ) (nz : v ≠ 0)
    (eigen : ∀ i, check (Function.Embedding.refl I) (rows i) .X *ᵥ v=(sign (b i):ℂ) • v) :
    ∃ u : (rowMap rows).range, ∀ i, decide (u.val i ≠ 0)=b i := by
  let A : Mat (I → Bool) := ModeTensor.tensor (fun _ : I => had)
  apply z_label rows b (A *ᵥ v) (had_injective_vec v nz)
  intro i
  rw [Matrix.mulVec_mulVec,← had_check (rows i),← Matrix.mulVec_mulVec,eigen,Matrix.mulVec_smul]

variable {X Z : Type*}
variable (rx : X → Bits I) (rz : Z → Bits I)

/-- A common eigenvector of the physical CSS checks has a realizable
pair of syndromes. Its computational and Hadamard coordinates witness
the two binary images independently. -/
theorem realizable_signs (b : X ⊕ Z → Bool) (v : (I → Bool) → ℂ) (nz : v ≠ 0)
    (eigen : ∀ c, chipCheck rx rz c *ᵥ v=(sign (b c):ℂ) • v) :
    ∃ a : syndromeType rx rz, ∀ c,
      CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) a c=b c := by
  obtain ⟨x,hx⟩ := x_label rx (fun i => b (.inl i)) v nz (fun i => eigen (.inl i))
  obtain ⟨z,hz⟩ := z_label rz (fun i => b (.inr i)) v nz (fun i => eigen (.inr i))
  refine ⟨(x,z),fun c => ?_⟩
  cases c with
  | inl i => exact hx i
  | inr i => exact hz i

section Complete
variable [Fintype X] [Fintype Z]

/-- A chip basis carrying every logical column, with its actual CSS
syndrome label and the sign action of each physical check. -/
structure LabeledBasis where
  U : Mat (I → Bool)
  label : (I → Bool) → syndromeType rx rz
  iso : Uᴴ*U=1
  onto : U*Uᴴ=1
  checkAction : ∀ c, chipCheck rx rz c*U=U*Diagonal.realDiag (fun j =>
    sign (CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (label j) c))

/-- Binary CSS orthogonality suffices for a full labeled check basis,
including redundant rows and all logical multiplicities. -/
theorem complete_basis (orth : ∀ x z, ∑ i, rx x i*rz z i=0) :
    Nonempty (LabeledBasis rx rz) := by
  obtain ⟨U,b,iso,onto,eig⟩ := CheckEigenbasis.joint_basis (chipCheck rx rz)
    (fun c => check_herm _ _ (axis c)) (checks_comm _ rx rz orth)
    (fun c => check_square _ _ (axis c))
  have col (j : I → Bool) : ∃ label : syndromeType rx rz, ∀ c,
      CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) label c=b j c := by
    let v : (I → Bool) → ℂ := fun i => U i j
    have nz : v ≠ 0 := by
      intro h
      have e := congrFun (congrFun iso j) j
      have zero (i : I → Bool) : U i j=0 := congrFun h i
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,zero,star_zero,
        zero_mul,sum_const_zero,Matrix.one_apply_eq] at e
      exact zero_ne_one e
    apply realizable_signs rx rz (b j) v nz
    intro c
    funext i
    have e := congrFun (congrFun (eig c) i) j
    rw [Diagonal.realDiag,Matrix.mul_diagonal] at e
    simpa only [v,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.diagonal_apply_eq,
      Pi.smul_apply,smul_eq_mul,mul_comm] using e
  choose label agrees using col
  refine ⟨⟨U,label,iso,onto,fun c => ?_⟩⟩
  simpa only [agrees] using eig c

def labeledBasis (orth : ∀ x z, ∑ i, rx x i*rz z i=0) : LabeledBasis rx rz :=
  Classical.choice (complete_basis rx rz orth)

end Complete

section Clock
open MemoryProofs.Gibbs MemoryProofs.ResonantPackets MemoryProofs.CSSJointBasis
open MemoryProofs.CSSPacketFrequencies MemoryProofs.CSSNativeLogicalClock MemoryProofs.PacketOperatorClock
open MemoryProofs.LogisticSemigroup (clock)
open MemoryProofs.PacketLogicalClock (readout)
open MemoryProofs.PrivatePacket (contact)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped Matrix.L2OpNorm

variable [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Syn" => syndromeType rx rz

/-- The clean physical collision and its full-operator comparison are
constructed from the binary rows, their orthogonality, and the uniform
check geometry. The diagonal basis and the packet register are built
inside the theorem. -/
theorem clock_from_rows
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    (f : Syn → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (seed : Finset (X ⊕ Z)) (fLocal : Supported (checkBit (rowMap rx) (rowMap rz)) seed f)
    (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀) :
    let basis := labeledBasis rx rz orth
    let U := basis.U
    let label := basis.label
    let ω := frequency rx rz
    let owner := CSSPacketFrequencies.owner rx rz
    let C := clockConstant w₀ d₀
    let d := 2*w₀
    let q := d₀
    let growth := ((1+d*q:ℕ):ℝ)
    let μ := Real.log (growth^4)+1
    let η := growth*Real.exp (-μ)
    let cap := (2*(seed.card*d:ℕ)*Real.exp ((q*d:ℕ)*t*Real.exp μ))/η
    let hNorm := (1+2*(cap*t))*‖f‖
    let b := ((w₀*max 1 seed.card:ℕ):ℝ)
    let V := ∑ j, contact (penaltyEnergy (rowMap rx) (rowMap rz) ∘ label) ω j (decoded U (owner j))
    let evolutionU := evolution (Diagonal.realDiag (bare (penaltyEnergy (rowMap rx) (rowMap rz) ∘ label) (MemoryProofs.PrivatePacket.energy ω))+(g:ℂ) • V) dt
    let dest (p : I × Axis) (x : Syn) := x+shift rx rz p
    evolution (nativeHamiltonian rx rz ω owner g) dt=joint U*evolutionU*(joint U)ᴴ ∧
    ‖(packetStep evolutionU (MemoryProofs.PrivatePacket.energy ω) β)^[⌈t/α^2⌉₊] (readout label f) -
      readout label (clock (penaltyEnergy (rowMap rx) (rowMap rz)) dest β t f)‖ ≤
      (2*(t+1)*(C*b^3*hNorm*(1-growth^3*η)⁻¹)+‖LogisticSemigroup.generator (penaltyEnergy (rowMap rx) (rowMap rz)) dest β f‖)*α := by
  let basis := labeledBasis rx rz orth
  exact canonical_native_clock rx rz basis.U basis.iso basis.onto basis.label basis.checkAction orth
    β g dt α angle ha ha1 f ht seed fLocal w₀ d₀ wpos width degree

end Clock

end
end MemoryProofs.CSSSyndromeBasis

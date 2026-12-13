import MemoryProofs.CSSHoldTransfer
import MemoryProofs.PacketFlatThermal
import MemoryProofs.PacketCleanCollar
import MemoryProofs.CSSReferenceMean

namespace MemoryProofs.CSSMeshEnergy
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.Gibbs
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSSyndromeBasis MemoryProofs.CSSPacketFrequencies
open MemoryProofs.CSSPacketSchedule MemoryProofs.CSSResonantCoordinates MemoryProofs.CSSHoldCones
open MemoryProofs.CSSHoldTransfer MemoryProofs.CSSMeshCharge
open MemoryProofs.CSSDecodedPauli (decoded)
open MemoryProofs.PacketQubitStream MemoryProofs.PacketStreamSchedule MemoryProofs.FreshPacketStream
open MemoryProofs.PacketProtocolSubdivision MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolPath
open MemoryProofs.PacketFlatThermal (sum_energy)
open MemoryProofs.ResonantPackets
open MemoryProofs.PacketOrbitReturn (upperBand born born_moment_trace)
open MemoryProofs.PacketHamiltonianVolterra (propagate)
open MemoryProofs.PacketContactConstruction (chipLift)
open MemoryProofs.PacketThermalReturn (thermal_state mixed_moment_transfer)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Chip" => (I → Bool)
local notation "Pair" => (Chip × (Freq → Bool))
local notation "Joint" n:arg => (Chip × Registers (Freq → Bool) n)
local notation "ω" => frequency rx rz
local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)
local notation "bEnergy" n:arg => streamEnergy (PrivatePacket.energy ω) n

private theorem term_shell (C : LabeledBasis rx rz) (g : ℝ) (j : Term rx rz)
    (x y : Pair) (different : bare (E ∘ C.label) (PrivatePacket.energy ω) x ≠
      bare (E ∘ C.label) (PrivatePacket.energy ω) y) :
    termInBasis rx rz C g j x y=0 := by
  have neq : x≠y := fun he => different (congrArg _ he)
  rcases j with c | m | m
  · exact Matrix.diagonal_apply_ne _ neq
  · exact Matrix.diagonal_apply_ne _ neq
  · simp only [termInBasis,PrivatePacket.contact,Matrix.smul_apply,smul_eq_mul]
    rw [exchange_shell _ _ _ _ _ x y different,mul_zero,mul_zero]

private theorem stream_shell (C : LabeledBasis rx rz) (g : ℝ) (n : ℕ)
    (j : Fin n × Term rx rz) (x y : Joint n)
    (different : bare (E ∘ C.label) (bEnergy n) x ≠ bare (E ∘ C.label) (bEnergy n) y) :
    terms (termInBasis rx rz C g) n j x y=0 := by
  simp only [terms,liftPhase_entry]
  split_ifs with equal
  · rw [mul_one]
    apply term_shell rx rz C g j.2
    intro same
    apply different
    simp only [bare,Function.comp_apply,PrivatePacket.energy] at same
    simp only [bare,Function.comp_apply,sum_energy]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.1),
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ j.1)]
    have rest : (∑ k ∈ (Finset.univ : Finset (Fin n)).erase j.1,
        ∑ a, PrivatePacket.spinEnergy (ω a) (registerChart _ n x.2 k a)) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j.1,
        ∑ a, PrivatePacket.spinEnergy (ω a) (registerChart _ n y.2 k a) :=
      Finset.sum_congr rfl (fun k hk => by rw [equal k (Finset.ne_of_mem_erase hk)])
    rw [rest,← add_assoc,← add_assoc,same]
  · rw [mul_zero]

private theorem basis_terms_hermitian (C : LabeledBasis rx rz) (g : ℝ) (n : ℕ)
    (j : Fin n × Term rx rz) :
    (terms (termInBasis rx rz C g) n j)ᴴ=terms (termInBasis rx rz C g) n j := by
  apply basisToNative_injective rx rz C n
  rw [← basisToNative_adjoint,native_basis_term,native_term_hermitian rx rz C g n]

/-- On the actual CSS schedule, every clean mesh prefix preserves the
whole-register product Gibbs state, including during partial layers. -/
theorem stationary_prefix (C : LabeledBasis rx rz) (g dt β : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ) (t : ℝ) :
    let H := terms (termInBasis rx rz C g) n
    let S := packetMesh r (packets blocks dt n)
    let G := jointGibbs (E ∘ C.label) (bEnergy n) β
    push (meshPath H S t) G=G := by
  intro H S G
  let f (x : ℝ) := Real.exp (-β*x) /
    ((∑ i, Real.exp (-β*(E ∘ C.label) i))*(∑ j, Real.exp (-β*(bEnergy n) j)))
  have gDiag : G=Diagonal.realDiag (fun i : Joint n => f (bare (E ∘ C.label) (bEnergy n) i)) := by
    apply congrArg Diagonal.realDiag
    funext i
    simp [G,jointGibbs,probability,f,bare,mul_add,Real.exp_add,div_mul_div_comm,mul_comm]
  have hco (j : Fin n × Term rx rz) : Commute G (H j) := by
    show G*H j=H j*G
    rw [gDiag]
    ext i k
    simp only [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases eq : bare (E ∘ C.label) (bEnergy n) i=bare (E ∘ C.label) (bEnergy n) k
    · rw [eq,mul_comm]
    · rw [show H j i k=0 from stream_shell rx rz C g n j i k eq,mul_zero,zero_mul]
  have stepComm (bs : List (Finset (Fin n × Term rx rz))) (u : ℝ) :
      Commute G (step H bs u) := by
    unfold step PacketDefect.layers
    apply Commute.list_prod_right
    intro A hA
    obtain ⟨M,hM,rfl⟩ := List.mem_map.mp hA
    obtain ⟨layer,_,rfl⟩ := List.mem_map.mp hM
    have hsum := Commute.sum_right layer H G (fun j _ => hco j)
    exact (hsum.smul_right _).exp_right ℂ
  have pathComm (P : Mesh (Fin n × Term rx rz)) (t : ℝ) :
      Commute G (meshPath H P t) := by
    induction P generalizing t with
    | nil => exact Commute.one_right G
    | cons l rest ih =>
      obtain ⟨u,bs⟩ := l
      by_cases h : u≤t
      · simpa only [meshPath,if_pos h] using (ih (t-u)).mul_right (stepComm bs u)
      · simpa only [meshPath,if_neg h] using stepComm bs t
  unfold push
  rw [(pathComm S t).symm.eq,Matrix.mul_assoc,meshPath_unitary H S (basis_terms_hermitian rx rz C g n) t,Matrix.mul_one]

/-- The actual Gibbs-loaded CSS comparison path obeys the clean
intermediate exponential-moment estimate at any time. -/
theorem prefix_energy_moment (C : LabeledBasis rx rz) (g dt β : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ) (t cut level θ : ℝ)
    (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (ρ : Mat Chip) (pos : ρ.PosSemidef)
    (norm : ρ.trace.re=1) (band : (1-upperBand (E ∘ C.label) cut)*ρ=ρ) :
    let H := terms (termInBasis rx rz C g) n
    let S := packetMesh r (packets blocks dt n)
    Thermal.expect (push (meshPath H S t) (withPacket ρ (bEnergy n) β))
        (Diagonal.realDiag fun i => Real.exp (θ*E (C.label i.1))) ≤
      Real.exp (θ*level)+Real.exp (θ*Fintype.card (X ⊕ Z))*(2:ℝ)^Fintype.card I*
        Real.exp (-β*(level-cut)) := by
  intro H S
  have out := PacketCleanCollar.prefix_moment (E ∘ C.label) (bEnergy n) β cut level
    (Fintype.card (X ⊕ Z)) θ hβ hθ (fun i => CSSReferenceMean.energy_le_checks rx rz (C.label i))
    ρ pos norm band (meshPath H S t)
    (mul_eq_one_comm.mp (meshPath_unitary H S (basis_terms_hermitian rx rz C g n) t))
    (stationary_prefix rx rz C g dt β blocks n r t)
  simpa only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using out

local instance termDecidableEq : DecidableEq (Term rx rz) := Classical.decEq _

/-- The clean Gibbs collar and the local transfer imply a physical
collar bound for coherent chip inputs at the same intermediate time. -/
theorem physical_prefix_collar (C : LabeledBasis rx rz) (g dt β : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ)
    (t cut level target θ loss : ℝ) (V ρ : Mat Chip)
    (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (pos : ρ.PosSemidef) (norm : ρ.trace.re=1)
    (band : (1-upperBand (E ∘ C.label) cut)*ρ=ρ) :
    let P := packets blocks dt n
    let H := terms (termInBasis rx rz C g) n
    let W := meshPath H (packetMesh r P) t
    let U := propagate (physicalSchedule (physicalPhase H (chipLift (C.Uᴴ*V*C.U))) P) t
    let Uphys := propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n)
        (qubitReindex I Freq n (chipLift V))) P) t
    let e := fun i : Joint n => E (C.label i.1)
    let F := basisToNative rx rz C n
    (∀ ψ : EuclideanSpace ℂ (Joint n), ‖ψ‖=1 →
      (∑ i, born U ψ i*Real.exp (θ*e i)) ≤ Real.exp (θ*loss)*(∑ i, born W ψ i*Real.exp (θ*e i))) →
    Thermal.expect (push Uphys (F (withPacket ρ (bEnergy n) β))) (F (upperBand e target)) ≤
      Real.exp (θ*(loss+level-target)) +
        (2:ℝ)^Fintype.card I*Real.exp (θ*(loss+Fintype.card (X ⊕ Z)-target)-β*(level-cut)) := by
  intro P H W U Uphys e F transfer
  have loaded := thermal_state (bEnergy n) β ρ pos norm
  let σ := withPacket ρ (bEnergy n) β
  let q := fun i => (push U σ i i).re
  let tilt := Diagonal.realDiag (fun i => Real.exp (θ*e i))
  have moment := mixed_moment_transfer U W σ tilt loaded.1 loaded.2 (Real.exp (θ*loss)) (fun ψ hn => by
    dsimp only [tilt]
    rw [← born_moment_trace,← born_moment_trace]
    exact transfer ψ hn)
  have hpos : (push U σ).PosSemidef := loaded.1.mul_mul_conjTranspose_same U
  have qpos (i : Joint n) : 0 ≤ q i := by
    simpa [q,Matrix.mulVec,dotProduct,Pi.single_apply] using
      hpos.re_dotProduct_nonneg (Pi.single i (1:ℂ))
  have trace (f : Joint n → ℝ) :
      Thermal.expect (push U σ) (Diagonal.realDiag f)=∑ i, q i*f i := by
    simp only [Thermal.expect,Diagonal.realDiag,Matrix.mul_diagonal,Matrix.trace,Matrix.diag,
      Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,q]
  rw [show Uphys=F U from native_disordered_in_basis rx rz C g dt blocks n V t,basisToNative_push,
    basisToNative_expect]
  change Thermal.expect (push U σ) (upperBand e target) ≤ _
  unfold upperBand
  rw [trace]
  simp only [mul_ite,mul_one,mul_zero]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (θ*target))
  have clean := prefix_energy_moment rx rz C g dt β blocks n r t cut level θ hβ hθ ρ pos norm band
  change Thermal.expect (push W σ) tilt ≤ _ at clean
  have hm := moment.trans (mul_le_mul_of_nonneg_left clean (Real.exp_pos _).le)
  change Thermal.expect (push U σ) (Diagonal.realDiag (fun i => Real.exp (θ*e i))) ≤ _ at hm
  rw [trace] at hm
  refine (spectral_tail q e qpos hθ target).trans (hm.trans_eq ?_)
  rw [mul_add,add_mul]
  congr 1
  · rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  · calc
      _ = (2:ℝ)^Fintype.card I *
          (Real.exp (θ*loss)*Real.exp (θ*Fintype.card (X ⊕ Z))*Real.exp (-β*(level-cut))) := by ring
      _ = (2:ℝ)^Fintype.card I *
          (Real.exp (θ*(loss+Fintype.card (X ⊕ Z)-target)-β*(level-cut))*Real.exp (θ*target)) := by
        congr 1
        rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
        congr 1
        ring
      _ = _ := by ring

end
end MemoryProofs.CSSMeshEnergy

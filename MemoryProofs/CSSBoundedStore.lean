import MemoryProofs.BoundedChannel

namespace MemoryProofs.CSSBoundedStore
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalCNOT MemoryProofs.PhysicalMoments MemoryProofs.NativeCNOTWork
open MemoryProofs.BoundedCarrier MemoryProofs.BoundedStore MemoryProofs.BoundedCNOTWork
open MemoryProofs.BoundedClean MemoryProofs.BoundedStrip MemoryProofs.CSSStaticStore
open MemoryProofs.SafeSwap MemoryProofs.GaussianEndpoint MemoryProofs.CarrierSwap
open MemoryProofs.OperationalLimit
open scoped Matrix.L2OpNorm ComplexConjugate ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1024

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y] {Λ m : ℝ}

section Estimates
variable {I A F C J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F]
  [Fintype C] [DecidableEq C] [Fintype J]
variable (D : Hardware I A F C J)

omit [Fintype F] in
theorem root_trace (b : Bath F Y Λ m) (u : Params) (R : Mat (Space I)) :
    (PurifiedCollar.density (root b u R)).trace = (R*Rᴴ).trace := by
  have z : (WorkNormalization.freeZ b.energy u.β:ℂ) ≠ 0 := by
    exact_mod_cast (WorkNormalization.free_pos b.energy u.β).ne'
  have tr : (BranchExpansion.heat (Diagonal.realDiag b.energy) (-(u.β:ℂ))).trace =
      (WorkNormalization.freeZ b.energy u.β:ℂ) := by
    rw [BoundedBathWork.heat_real]
    simp [SpinWords.heat,Diagonal.realDiag,WorkNormalization.freeZ,Matrix.trace_diagonal]
  rw [root_square,prepared,Matrix.trace_smul,smul_eq_mul,Matrix.trace_kronecker,tr]
  field_simp

def budget (u : Params) (t₁ t₂ Λ m : ℝ) :=
  (4*u.M*((u.ε+3*u.g*m)*(t₁+t₂+u.τ)+u.q*u.τ)+4)*decay D u Λ m

theorem extensive (u : Params) (h : Conditions D u) {t₁ t₂ : ℝ}
    (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (hτ : 0 ≤ u.τ) (mp : 0 ≤ m) (Λ : ℝ) :
    let pins : C ⊕ (A ⊕ F) → ℝ := Sum.elim (fun _ => 1) (amplitudes m)
    let rate := ∑ l, 2*‖Sum.elim D.ops D.site l‖*(pins l * decay D u Λ m)
    let waitRate := ∑ l : A ⊕ F, 2*‖D.site l‖*(amplitudes m l * decay D u Λ m)
    2*(waitRate*(t₁+t₂)+rate*u.τ)+4*decay D u Λ m ≤ budget D u t₁ t₂ Λ m := by
  let e := decay D u Λ m
  have ep : 0 ≤ e := (Real.exp_pos _).le
  have checks (c : C) : ‖D.ops c‖ ≤ 1 := by
    have nz : ‖NativeCNOTSupport.pullAlg D.V D.unit (D.ops c)‖ = ‖D.ops c‖ := by
      change ‖D.Vᴴ * D.ops c * D.V‖ = _
      have un := mul_eq_one_comm.mp D.unit
      rw [Sylvester.right_norm un,Sylvester.left_norm (by simpa using un)]
    rw [← nz,D.basis]
    exact (D.cleanModel h.single h.drift h.field).unit c
  have bound : (∑ c, 2*‖D.ops c‖*(1*e)) ≤ 2*u.M*u.q*e := by
    have card : (Fintype.card C:ℝ) ≤ u.M*u.q := by
      rw [h.size,h.degree]
      exact_mod_cast D.check_count
    calc
      _ ≤ ∑ _c : C, 2*1*(1*e) := sum_le_sum (fun c _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (checks c) (by norm_num)) (by positivity))
      _ = Fintype.card C*(2*e) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ 2*e)).trans_eq (by ring)
  have wait : (∑ l : A ⊕ F, 2*‖D.site l‖*(amplitudes m l * e)) ≤
      2*u.M*(u.ε+3*u.g*m)*e := by
    have sz (l : A ⊕ F) : ‖D.site l‖ ≤ caps u l := by
      cases l with
      | inl a => exact h.drift a
      | inr j => exact h.field j
    have ap (l : A ⊕ F) : 0 ≤ amplitudes m l := by
      cases l with
      | inl => exact zero_le_one
      | inr => exact mp
    calc
      _ ≤ ∑ l : A ⊕ F, 2*e*slot u 1 m l := by
        apply sum_le_sum
        intro l _
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sz l)
          (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg (ap l) ep)).trans_eq (by unfold slot; ring)
      _ = _ := by rw [← Finset.mul_sum,slot_sum D u h]; ring
  dsimp only
  rw [Fintype.sum_sum_type (f := fun l : C ⊕ (A ⊕ F) =>
    2*‖Sum.elim D.ops D.site l‖*(Sum.elim (fun _ : C => 1) (amplitudes m) l*decay D u Λ m))]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right wait (add_nonneg h₁ h₂))
      (mul_le_mul_of_nonneg_right (add_le_add bound wait) hτ)) (by norm_num : (0:ℝ) ≤ 2)) _)
  unfold budget
  dsimp only [e]
  exact le_of_eq (by ring)

end Estimates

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

/-- Finite class A Store–CNOT–Store from binary CSS rows. The construction
fixes one decoder and gate and works for every normalized clean root.
Neither the initial moment, the pulse moment nor a tail bound is an input. -/
theorem channel_from_rows [Fintype (rowMap R₁).range] [Fintype (rowMap R₂).range]
    {width q : ℕ} (geometry : Geometry rx rz width q)
    (A : Sites ⊕ Fields → Mat Bool) (herm : ∀ l, (A l)ᴴ=A l)
    (b : Bath Fields Y Λ m) (u : Params)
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
      let P := device D b u.τ
      let ψ := carrier (jointFrame (B := Y) (D.Vᴴ*U)) (root b u R₀)
      let V := bathFrame D b U left right (evolution P.H t₂*P.U u.τ*evolution P.H t₁)
      let out := ReducedChannel.reduced (DecodedProtocol.output V ψ)
      CP out ∧ TP out ∧ diamond (out-(fun i j a c => G a i*conj (G c j))) ≤ budget D u t₁ t₂ Λ m := by
  intro D U
  obtain ⟨a,ha⟩ := zero_column rx rz orth
  obtain ⟨root₀,ht,clean⟩ := clean_column D.e a ha
  obtain ⟨left,right,G,g,encoded⟩ := CSSIdealGateSector.encode_on_constructed_decoder
    R₁ R₂ (paired_orth rx rz orth) (seedRows rx rz) (seeds_orth rx rz orth) (paired_energy rx rz)
  have dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli)
      (rangeColumn (rowMap R₂)) (rangeColumn (rowMap R₁)) R := by
    rw [show CSSFrame.decoded U DecodedCNOT.pauli=CSSFrame.decoded Dec CSSDecodedPauli.raw
      from funext (decoded_pauli Dec)]
    exact minimum_decoder_corrects R₁ R₂ Cb d R margin
      (discrepancy R₁ R₂ d (paired_distance rz rx d dx) (paired_distance rx rz d dz))
  have hU : Uᴴ*energyMatrix (seedRows rx rz)*U =
      Diagonal.realDiag (fun l => penaltyEnergy (rowMap R₂) (rowMap R₁) l.2) := by
    rw [← paired_energy]
    unfold U
    rw [decoder_lift_coordinates,decoder_energy R₁ R₂ (paired_orth rx rz orth)
      (minimumWords R₁ R₂) (minimum_words_shift R₁ R₂)]
    apply congrArg Diagonal.realDiag
    funext i
    exact add_comm _ _
  have energy : ∀ i l, (D.Vᴴ*U) i l ≠ 0 → (∑ c, D.e c i)=penaltyEnergy (rowMap R₂) (rowMap R₁) l.2 := by
    intro i l nz
    rw [← Finset.sum_apply]
    exact match_energy _ D.V U _ _ D.unit right D.total hU i l nz
  have gi : gramUnit Gᴴ := by
    rw [gramUnit,Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp g
  obtain ⟨l,hl⟩ := CSSSyndromeCount.label_onto R₁ R₂ Cb 0
  have sc : Fintype.card Sites=u.M := by rw [size,Fintype.card_prod,Fintype.card_bool]
  have fc : Fintype.card Fields=3*u.M := by
    rw [Fintype.card_prod,sc,show Fintype.card Axis=3 by decide,mul_comm]
  rw [← energy_eq D] at clean
  have h : Conditions D u := ⟨size,sc,fc,degree,(fun _ => le_rfl),
    (fun i => (insertion_norm _ _).trans (disorder i)),
    (fun j => (insertion_norm _ _).trans (field j)),gamma,hT,hTβ,ep,gp,hz⟩
  refine ⟨left,right,G,g,encoded,⟨root₀,ht,clean⟩,?_⟩
  intro R₀ one start
  have ctrl : Controlled D b u (root b u R₀) := all_stages D b u h R₀ one start hτ
  have norm : (PurifiedCollar.density (root b u R₀)).trace.re=1 := by rw [root_trace,one]; rfl
  obtain ⟨cp,tp,err⟩ := store_channel D b u hτ _ ctrl norm (rowMap R₂) (rowMap R₁) κ₀
    (paired_sound rz κ κ₀ hx) (paired_sound rx κ κ₀ hzSound) speed endpoint
    U left right dec G g gi encoded energy t₁ t₂ h₁ h₂ ⟨l,hl⟩
  exact ⟨cp,tp,err.trans (extensive D u h h₁ h₂ hτ.le b.amplitude Λ)⟩

end
end MemoryProofs.CSSBoundedStore

import MemoryProofs.TensorDynamics
import MemoryProofs.DecodedProtocol

namespace MemoryProofs.ProtocolSwapBound
open Matrix MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.CarrierSwap MemoryProofs.SwapTransport
open MemoryProofs.TensorDynamics MemoryProofs.DrivenContour MemoryProofs.DecodedProtocol
open MemoryProofs.ReducedChannel MemoryProofs.OperationalLimit
open scoped BigOperators Matrix.L2OpNorm Kronecker ComplexConjugate
noncomputable section
variable {L B J C : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B] [Fintype J] [Fintype C]

def columnRate (P : Path (L×B)) (S : Mat (L×(L×B))) (χ : L×B → ℂ) (s : ℝ) :=
  ‖(S*lift L (P.gen s)-lift L (P.gen s)*S)*prep L (P.u s *ᵥ χ)‖

theorem segment (P : Path (L×B)) (S : Mat (L×(L×B))) (χ : L×B → ℂ)
    {t a : ℝ} (ht : 0≤t) (bound : ∀ s∈Set.Ico 0 t, columnRate P S χ s≤a) :
    ‖(lift L (P.u t)*S-S*lift L (P.u t))*prep L χ‖ ≤ a*t := by
  apply (spectator L P).move S _ ht
  intro s hs
  change ‖(S*lift L (P.gen s)-lift L (P.gen s)*S)*(lift L (P.u s)*prep L χ)‖≤a
  rw [lift_prep]; exact bound s hs

theorem endpoint (D Q : Mat (L×B)) (S T : Mat (L×(L×B))) (χ : L×B → ℂ)
    (d : gramUnit D) (s : ‖S‖≤1) (t : ‖T‖≤1)
    (safe : (lift L D*S-T*lift L D)*(1-lift L Q)=0) :
    ‖(lift L D*S-T*lift L D)*prep L χ‖≤2*Real.sqrt (mass (Q *ᵥ χ)) := by
  have h := safe_column (lift L D) S T (lift L Q) (prep L χ) s t safe
  rw [lift_prep] at h
  apply h.trans
  have unit : ‖lift L D‖≤1 := opnorm_of_gram _ (lift_unit (L := L) D d)
  have n := norm_prep (L := L) (Q *ᵥ χ)
  have step := mul_le_mul_of_nonneg_right unit (norm_nonneg (prep L (Q *ᵥ χ)))
  linarith [step]

/-- A finite-cutoff store--CNOT--store channel. All four estimates refer to
one carrier purification, including after the full moving and free pulse. -/
theorem protocol (P : Chip (L×B) J C) (h : P.Hᴴ=P.H) (hf : P.driveFreeᴴ=P.driveFree)
    (hh : (P.H+P.control)ᴴ=P.H+P.control) (G : Mat L) (g : gramUnit G) (gi : gramUnit Gᴴ)
    (Q : Mat (L×B)) (ψ : L×B → ℂ) (hn : mass ψ=1) {t₁ τ t₂ m e : ℝ}
    (h₁ : 0≤t₁) (ht : 0≤τ) (h₂ : 0≤t₂)
    (pre : ∀ s∈Set.Ico 0 t₁, columnRate (hold P.H h) swap ψ s≤m)
    (during : ∀ s∈Set.Ico 0 τ, columnRate (moving _ _ hh hf) swap (evolution P.H t₁ *ᵥ ψ) s≤m)
    (safe : (lift L (P.D τ)*swap-twist G*lift L (P.D τ))*(1-lift L Q)=0)
    (collar : Real.sqrt (mass (Q *ᵥ (P.R τ *ᵥ (evolution P.H t₁ *ᵥ ψ))))≤e)
    (post : ∀ s∈Set.Ico 0 t₂, columnRate (hold P.H h) (twist G) (P.U τ *ᵥ (evolution P.H t₁ *ᵥ ψ)) s≤m) :
    diamond (reduced (output (evolution P.H t₂*P.U τ*evolution P.H t₁) ψ)-
      (fun i j a b => G a i*conj (G b j)))≤2*m*(t₁+τ+t₂)+4*e := by
  let W := evolution P.H t₁
  let E := evolution P.H t₂
  let R := P.R τ
  let D := P.D τ
  let S := swap (L := L) (B := B)
  let T := twist (B := B) G
  let χ := W *ᵥ ψ
  let ξ := R *ᵥ χ
  have hw : gramUnit W := mul_eq_one_comm.mp (evolution_unitary _ h _)
  have he : gramUnit E := mul_eq_one_comm.mp (evolution_unitary _ h _)
  have hd : gramUnit D := mul_eq_one_comm.mp (evolution_unitary _ hf _)
  have hu : gramUnit (P.U τ) := mul_eq_one_comm.mp (evolution_unitary _ hh _)
  have hr : gramUnit R := by
    change gramUnit ((P.D τ)ᴴ*P.U τ)
    exact gram_mul (by simpa [gramUnit] using evolution_unitary _ hf τ) hu
  have H₁ := segment (hold P.H h) S ψ h₁ pre
  have Hτ := segment (moving _ _ hh hf) S χ ht during
  have He := (endpoint D Q S T ξ hd (opnorm_of_gram _ swap_self) (opnorm_of_gram _ (twist_unit G g gi)) safe).trans
    (mul_le_mul_of_nonneg_left collar (by norm_num : 0≤(2:ℝ)))
  have H₂ := segment (hold P.H h) T (P.U τ *ᵥ χ) h₂ post
  have p : D*R=P.U τ := P.physical_X hf τ
  have endState : D *ᵥ ξ=P.U τ *ᵥ χ := by change D *ᵥ R *ᵥ χ=_; rw [Matrix.mulVec_mulVec,p]
  have four := telescope (lift L E) (lift L D) (lift L R) (lift L W) S T (prep L ψ)
    (opnorm_of_gram _ (lift_unit (L := L) E he)) (opnorm_of_gram _ (lift_unit (L := L) D hd)) (opnorm_of_gram _ (lift_unit (L := L) R hr))
  simp only [lift_prep] at four
  change _≤‖(lift L W*S-S*lift L W)*prep L ψ‖+‖(lift L R*S-S*lift L R)*prep L χ‖+
    ‖(lift L D*S-T*lift L D)*prep L ξ‖+‖(lift L E*T-T*lift L E)*prep L (D *ᵥ ξ)‖ at four
  rw [endState] at four
  have moved := four.trans (add_le_add (add_le_add (add_le_add H₁ Hτ) He) H₂)
  have v := decoded (E*P.U τ*W) G ψ (gram_mul (gram_mul he hu) hw) g gi hn
  apply v.trans
  rw [← p,lift_product,lift_product,lift_product,← Matrix.mul_assoc (lift L E)]
  exact (mul_le_mul_of_nonneg_left moved (by norm_num : 0≤(2:ℝ))).trans_eq (by ring)

end
end MemoryProofs.ProtocolSwapBound

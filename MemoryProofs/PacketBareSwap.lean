import MemoryProofs.DecodedMovingPath
import MemoryProofs.DecodedCNOT
import MemoryProofs.PacketSwap

namespace MemoryProofs.PacketBareSwap
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.PhysicalCNOT
open MemoryProofs.SafeSwap MemoryProofs.CarrierSwap MemoryProofs.DecodedHold
open MemoryProofs.TensorDynamics MemoryProofs.SwapTransport MemoryProofs.DrivenContour
open MemoryProofs.NativeCNOTSupport (chart spread pulse_support)
open MemoryProofs.PacketSupport
open MemoryProofs.PacketHamiltonianVolterra (Flow)
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {I L S T B J : Type*} [Fintype I] [DecidableEq I]
  [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  [Fintype B] [DecidableEq B] [Fintype J] [AddCommGroup S] [AddCommGroup T]
local notation "Carrier" => (L × Gauge S T B)
local notation "ExtendedCarrier" => (L × Carrier)

omit [AddCommGroup S] [AddCommGroup T] in
/-- Transport the pulse through the spin decoder and leave the entire
packet and reference register idle. -/
def pulseFrame (U : Matrix (Space I) (SafeSwap.Chip L S T) ℂ)
    (unit : Uᴴ*U=1) (onto : U*Uᴴ=1) : Mat (Space I) →ₐ[ℂ] Mat Carrier :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc L (S × T) B)).toAlgHom.comp
    ((system B).comp {
      toFun O := Uᴴ*O*U
      map_one' := by rw [Matrix.mul_one,unit]
      map_zero' := by simp
      map_add' O Q := by rw [Matrix.mul_add,Matrix.add_mul]
      map_mul' O Q := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ,onto,Matrix.one_mul]
      commutes' z := by
        simp only [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,unit] })

omit [AddCommGroup S] [AddCommGroup T] in
theorem pulseFrame_apply (U : Matrix (Space I) (SafeSwap.Chip L S T) ℂ)
    (unit : Uᴴ*U=1) (onto : U*Uᴴ=1) (A : Mat (Space I)) :
    pulseFrame (B := B) U unit onto A=siteTensor (Uᴴ*A*U) 1 := rfl

omit [AddCommGroup S] [AddCommGroup T] in
private theorem frame_adjoint (U : Matrix (Space I) (SafeSwap.Chip L S T) ℂ)
    (unit : Uᴴ*U=1) (onto : U*Uᴴ=1) (A : Mat (Space I)) :
    (pulseFrame (B := B) U unit onto A)ᴴ=pulseFrame U unit onto Aᴴ := by
  ext ⟨i,s,b⟩ ⟨j,t,c⟩
  simp only [pulseFrame_apply,Matrix.conjTranspose_apply,siteTensor_apply,star_mul']
  rw [← Matrix.conjTranspose_apply (Uᴴ*A*U),Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  simp [Matrix.one_apply,eq_comm]

/-- The exact interaction-picture propagator has a scalar swap defect
controlled by the collar on the actual moving orbit. The patch margin
uses the support after rotation by the ideal simultaneous pair drive. -/
theorem moving_and_endpoint (U : Matrix (Space I) (SafeSwap.Chip L S T) ℂ)
    (unit : Uᴴ*U=1) (onto : U*Uᴴ=1)
    (hx : Bool × I → S) (hz : Bool × I → T) (r R : ℝ)
    (dec : Corrects (CSSFrame.decoded U DecodedCNOT.pauli) hx hz R)
    (base : L) (good : S × T → Prop) (band : ∀ s, good s → Safe hx hz r s)
    (G : Mat L) (g : gramUnit G)
    (encoded : DecodedCNOT.spinGate U * CSSFrame.selectCol 0=CSSFrame.selectCol 0*G)
    (A : J → Mat (Space I)) (patch : J → Finset (Bool × I))
    (herm : ∀ j, (A j)ᴴ=A j)
    (supp : ∀ j, chart I (A j) ∈ algebra CNOT.Bit (patch j))
    (small : ∀ j, r+((spread (patch j)).card:ℝ)<R) (endMargin : 2*r<R)
    (τ leak : ℝ) (ht : 0 < τ) (C : Matrix ExtendedCarrier L ℂ) :
    let drive := NativeDrive.control I τ
    let total := drive+∑ j, A j
    let frame := pulseFrame (B := B) U unit onto
    let W s := lift L (frame ((evolution drive s)ᴴ*evolution total s))
    let Q := 1-lift L ((1:Mat L) ⊗ₖ safeGauge (B := B) good)
    (∀ s ∈ Set.Icc 0 τ, ‖Q*(W s*C)‖≤leak) →
    ‖(lift L (frame (evolution total τ))*CarrierSwap.swap-
       twist G*lift L (frame (evolution total τ)))*C‖ ≤
      2*(∑ j, ‖A j‖)*leak*τ+2*leak := by
  intro drive total frame W Q amp
  let H (s : ℝ) (j : J) := (evolution drive s)ᴴ*A j*evolution drive s
  let f := (reservoir (B := Carrier) L).comp frame
  have fApply (D : Mat (Space I)) : f D=lift L (siteTensor (Uᴴ*D*U) 1) := rfl
  have adj (D : Mat (Space I)) : (f D)ᴴ=f Dᴴ := by
    change (lift L (frame D))ᴴ=lift L (frame Dᴴ)
    simp only [lift,adj_tensor,Matrix.conjTranspose_one]
    rw [frame_adjoint U unit onto]
  have hd : driveᴴ=drive := NativeDrive.control_herm τ
  have ha : totalᴴ=total := by simp only [total,Matrix.conjTranspose_add,Matrix.conjTranspose_sum,hd,herm]
  let P := moving total drive ha hd
  let mapped := DecodedMovingPath.mapPath f adj P
  let D (s : ℝ) := ∑ j, f (H s j)
  have gen (s : ℝ) : mapped.gen s=Chip.negI • D s := by
    change f ((evolution drive s)ᴴ*((Chip.negI • total)-(Chip.negI • drive))*evolution drive s)=_
    rw [← smul_sub,show total-drive=∑ j, A j by unfold total; abel,
      Matrix.mul_smul,Matrix.smul_mul,map_smul,Matrix.mul_sum,Matrix.sum_mul,map_sum]
  have cu : Continuous mapped.u :=
    continuous_iff_continuousAt.mpr (fun t => (mapped.forward t).continuousAt)
  have mu (t : ℝ) : mapped.u t*(mapped.u t)ᴴ=1 := by
    rw [← mapped.adjoint]
    exact mapped.inverse t
  have eqn (s : ℝ) : HasDerivWithinAt mapped.u ((Chip.negI • D s)*mapped.u s) (Set.Ici s) s := by
    rw [← gen]
    exact (mapped.forward s).hasDerivWithinAt
  let flow : Flow D := ⟨mapped.u,cu,mapped.start,mu,eqn⟩
  have hgen (s : ℝ) : (D s)ᴴ=D s := by
    simp only [D,Matrix.conjTranspose_sum,adj,H,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,herm,Matrix.mul_assoc]
  have one (s : ℝ) (j : J) : ‖f (H s j)‖≤‖A j‖ := by
    have w := evolution_unitary drive hd s
    have adjw : ((evolution drive s)ᴴ)ᴴ*(evolution drive s)ᴴ=1 := by
      rw [Matrix.conjTranspose_conjTranspose,w]
    rw [fApply]
    have rate := DecodedMovingPath.spinRateNorm_le U unit (H s j) B
    change ‖lift L (siteTensor (Uᴴ*H s j*U) (1:Mat B))‖≤‖H s j‖ at rate
    exact rate.trans_eq ((Sylvester.right_norm w _).trans (Sylvester.left_norm adjw _))
  have all (s : ℝ) : ‖D s‖≤∑ j, ‖A j‖ :=
    (norm_sum_le ..).trans (sum_le_sum (fun j _ => one s j))
  have local_term (s : ℝ) (j : J) :
      (f (H s j)*CarrierSwap.swap-CarrierSwap.swap*f (H s j))*
      lift L ((1:Mat L) ⊗ₖ safeGauge (B := B) good)=0 := by
    have localH : chart I (H s j) ∈ algebra CNOT.Bit (spread (patch j)) :=
      pulse_support _ _ τ s (supp j)
    obtain ⟨w,coeff,cost,eq⟩ := LocalPauliExpansion.native_short_expansion _ _ localH
    have x a : r+(wx (w a):ℝ)<R := (add_le_add_left (by exact_mod_cast (cost a).1) _).trans_lt (small j)
    have z a : r+(wz (w a):ℝ)<R := (add_le_add_left (by exact_mod_cast (cost a).2) _).trans_lt (small j)
    have lin : Uᴴ*H s j*U=∑ a, coeff a • wordMatrix (CSSFrame.decoded U DecodedCNOT.pauli) (w a) := by
      rw [eq]
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        CSSFrame.change_frame U DecodedCNOT.pauli unit onto]
    rw [fApply]
    simpa only [twist_identity] using
      (MemoryProofs.DecodedPulse.expanded_twist_safe _ hx hz dec base (1:Mat L) good band
        w coeff x z _ lin (1:Mat B))
  have safe (s : ℝ) : (D s*CarrierSwap.swap-CarrierSwap.swap*D s)*(1-Q)=0 := by
    rw [show 1-Q=lift L ((1:Mat L) ⊗ₖ safeGauge (B := B) good) by unfold Q; abel]
    unfold D
    rw [Matrix.sum_mul,Matrix.mul_sum,← sum_sub_distrib,Matrix.sum_mul]
    exact sum_eq_zero (fun j _ => local_term s j)
  have movingBound := PacketSwap.flow_collar D flow hgen CarrierSwap.swap Q C ht.le
    (sum_nonneg (fun j _ => norm_nonneg (A j))) (opnorm_of_gram _ swap_self)
    (fun s _ => safe s) (fun s hs => amp s ⟨hs.1,hs.2.le⟩) (fun s _ => all s)
  change ‖(W τ*CarrierSwap.swap-CarrierSwap.swap*W τ)*C‖≤_ at movingBound
  let K := f (evolution drive τ)
  have ku : Kᴴ*K=1 := by
    rw [show K=f (evolution drive τ) from rfl,adj,← map_mul,
      mul_eq_one_comm.mp (evolution_unitary drive hd τ),map_one]
  have ksafe : (K*CarrierSwap.swap-twist G*K)*(1-Q)=0 := by
    rw [show 1-Q=lift L ((1:Mat L) ⊗ₖ safeGauge (B := B) good) by unfold Q; abel]
    have eq := DecodedCNOT.native_endpoint_safe U unit onto hx hz endMargin dec G g encoded good band
      (0 : Mat B) τ ht
    dsimp only at eq
    rw [show evolution (0:Mat B) τ=1 by simp [evolution]] at eq
    have mask : 1-lift L (1-((1:Mat L) ⊗ₖ safeGauge (B := B) good)) =
        lift L ((1:Mat L) ⊗ₖ safeGauge (B := B) good) := by
      change 1-(reservoir L) (1-((1:Mat L) ⊗ₖ safeGauge (B := B) good))=_
      simp only [map_sub,map_one,sub_sub_cancel]
      rfl
    rwa [mask] at eq
  have gback : gramUnit Gᴴ := by
    change (Gᴴ)ᴴ*Gᴴ=1
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp g
  have endpoint :=  MemoryProofs.DecodedProtocol.safe_column K CarrierSwap.swap (twist G) Q (W τ*C)
    (opnorm_of_gram _ swap_self) (opnorm_of_gram _ (twist_unit G g gback)) ksafe
  have kEnd : ‖(K*CarrierSwap.swap-twist G*K)*(W τ*C)‖≤2*leak := by
    have l := amp τ ⟨ht.le,le_rfl⟩
    exact endpoint.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (opnorm_of_gram _ ku) (by norm_num))
      l (norm_nonneg _) (by norm_num : 0≤2*(1:ℝ))).trans_eq (by ring))
  have fact : lift L (frame (evolution total τ))=K*W τ := by
    change f (evolution total τ)=f (evolution drive τ)*f ((evolution drive τ)ᴴ*evolution total τ)
    rw [← map_mul,← Matrix.mul_assoc,evolution_unitary drive hd τ,Matrix.one_mul]
  rw [fact,show (K*W τ*CarrierSwap.swap-twist G*(K*W τ))*C =
    K*((W τ*CarrierSwap.swap-CarrierSwap.swap*W τ)*C)+
      (K*CarrierSwap.swap-twist G*K)*(W τ*C) by
        simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]; abel]
  exact (norm_add_le ..).trans (add_le_add
    ((MemoryProofs.DecodedProtocol.contract_left _ _ (opnorm_of_gram _ ku)).trans movingBound) kEnd)

end
end MemoryProofs.PacketBareSwap

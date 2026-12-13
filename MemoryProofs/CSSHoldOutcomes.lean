import MemoryProofs.CSSHoldCones
import MemoryProofs.CSSConePauli
import MemoryProofs.CSSHoldClock
import MemoryProofs.PacketFlatThermal
import MemoryProofs.PacketOutcomeRows

namespace MemoryProofs.CSSHoldOutcomes
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSSyndromeBasis MemoryProofs.CSSPacketFrequencies
open MemoryProofs.CSSResonantCoordinates MemoryProofs.CSSHoldCones MemoryProofs.CSSPacketSchedule
open MemoryProofs.CSSHoldClock (ChecksOf native_hold_from_clock pure_normalized)
open MemoryProofs.CSSClockMean (cleanCollision energyError)
open MemoryProofs.PacketOrbitReturn (born upperBand pureDensity)
open MemoryProofs.PacketProtocolPath (physicalPhase physicalSchedule)
open MemoryProofs.PacketHamiltonianVolterra (propagate)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open MemoryProofs.CSSConePauli
open MemoryProofs.SafeSwap (Word wx wz)
open MemoryProofs.CSSDecodedPauli (syndromeType chipCheck)
open MemoryProofs.CSSMeshCharge (syndromeProjector termInBasis stream_sector_charge)
open MemoryProofs.PacketProductCones MemoryProofs.PacketFlatThermal MemoryProofs.PacketOutcomeRows
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolSubdivision MemoryProofs.PacketSupport
open MemoryProofs.FreshPacketStream MemoryProofs.PacketStreamSchedule MemoryProofs.PacketQubitStream
open MemoryProofs.ResonantPackets (withPacket probability)
open MemoryProofs.PacketThermalReturn (thermal_trace thermalCompress)
open MemoryProofs.PacketContactConstruction (chipLift chipLift_apply)
open scoped BigOperators Kronecker Matrix.L2OpNorm ComplexConjugate ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Freq" => Labels rx rz
local notation "Chip" => (I → Bool)
local notation "Joint" n:arg => (Chip × Registers (Freq → Bool) n)
local notation "bEnergy" n:arg => streamEnergy (PrivatePacket.energy (frequency rx rz)) n

/-- The physical product-packet compression evaluates the same
expectations as the check-basis stream on its exact Gibbs input. -/
theorem native_loaded_expect (C : LabeledBasis rx rz) (n : ℕ) (β : ℝ) (ρ : Mat Chip)
    (O : Mat (Joint n)) :
    Thermal.expect (push C.U ρ) (compress (flatEnergy (frequency rx rz) n) β
      (basisToNative rx rz C n O)) = Thermal.expect (withPacket ρ (bEnergy n) β) O := by
  let L : Mat Chip →ₐ[ℂ] Mat (Joint n) := chipLift
  let B := L C.U
  let b := bEnergy n
  have adj : Bᴴ=L C.Uᴴ := by simp only [B,L,chipLift_apply,CarrierSwap.adj_tensor,Matrix.conjTranspose_one]
  have load : withPacket (push C.U ρ) b β = push B (withPacket ρ b β) := by
    have expand (Q : Mat Chip) : withPacket Q b β=Q ⊗ₖ Diagonal.realDiag (probability b β) := by
      ext ⟨x,i⟩ ⟨y,j⟩
      simp [withPacket,Matrix.kronecker_apply,Diagonal.realDiag,Matrix.diagonal_apply]
    rw [expand,expand]
    unfold push
    rw [adj]
    simp only [L,B,chipLift_apply,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  change Thermal.expect (push C.U ρ) (compress (flatEnergy (frequency rx rz) n) β
    (qubitReindex I Freq n (push B O)))=_
  rw [compressed_reindex,← thermal_trace,load]
  exact conjugate_expect B (by rw [adj,← map_mul,C.iso,map_one]) (withPacket ρ b β) O

theorem basisToNative_pull (C : LabeledBasis rx rz) (n : ℕ) (W O : Mat (Joint n)) :
    basisToNative rx rz C n (pull W O) =
      pull (basisToNative rx rz C n W) (basisToNative rx rz C n O) := by
  simp only [pull,map_mul,basisToNative_adjoint]

variable [DecidableEq X] [DecidableEq Z]
local instance termDecidableEq : DecidableEq (Term rx rz) := Classical.decEq _
variable {G : Type*} [DecidableEq G]

/-- The prepared packet state, output marginal and physical backward
effects on a CSS mesh use one shared choice of basis. The scalar
condition is tested on the physical sharp-syndrome subspace. -/
theorem within_color_of_physical_cones (C : LabeledBasis rx rz) (g dt β : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ)
    (color : X ⊕ Z → G) (patch : X ⊕ Z → Finset (Sites I Freq n))
    (ρ P : Mat Chip) (hρ : ρ.trace=1) (support : P*ρ=ρ)
    (dis : ∀ i j, i≠j → color i=color j → Disjoint (patch i) (patch j))
    (q : X ⊕ Z → Bool → ℝ) :
    let S := packetMesh r (packets blocks dt n)
    let W := meshProduct (terms (termInBasis rx rz C g) n) S
    let U := meshProduct (nativeTerms (term rx rz g) n) S
    let F := basisToNative rx rz C n
    let A := fun c b => pull U (F (readEffect rx rz C n c b))
    let hit := fun j (c : ChecksOf color j) (i : Joint n) =>
      CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label i.1) c.val
    Wᴴ*W=1 →
    (∀ c b, A c b ∈ algebra Bool (patch c)) →
    (∀ c b, compress (flatEnergy (frequency rx rz) n) β (A c b) * push C.U P =
      (q c b:ℂ) • push C.U P) →
    PacketConcentration.WithinColor (fun i => (push W (withPacket ρ (bEnergy n) β) i i).re) hit := by
  intro S W U F A hit unit localA scalar
  have mass : (push C.U ρ).trace=1 := by
    unfold push
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,C.iso,Matrix.one_mul,hρ]
  have sup : push C.U P * push C.U ρ=push C.U ρ := by
    change conjugate C.U C.iso P * conjugate C.U C.iso ρ=_
    rw [← map_mul,support]
    rfl
  have mapW : U=F W := native_mesh_in_basis rx rz C g dt blocks n r
  have h (j : G) (c : ChecksOf color j) (b : Bool) : F (pull W (effect (hit j) c b))=A c.val b := by
    rw [show F (pull W (effect (hit j) c b)) =
      pull (F W) (F (effect (hit j) c b)) from basisToNative_pull rx rz C n _ _,← mapW]
    rfl
  apply within_color_in_basis (flatEnergy (frequency rx rz) n) β
    (push C.U ρ) (push C.U P) mass sup F (withPacket ρ (bEnergy n) β)
    (native_loaded_expect rx rz C n β ρ) W unit hit (fun _ c => patch c.val)
    (fun j c b => (h j c b).symm ▸ localA c.val b) _ (fun _ c => q c.val)
    (fun j c b => by rw [h]; exact scalar c.val b)
  intro j c d neq i hi hj
  exact Finset.disjoint_left.mp (dis c.val d.val (fun he => neq (Subtype.ext he))
    (c.property.trans d.property.symm)) hi hj

omit [DecidableEq X] [DecidableEq Z] [DecidableEq G] in
/-- A single cone's physical Gibbs average acts as a scalar on the
sharp syndrome. The proof uses the size of the chip part of the cone
and the stabilizer-word form of the CSS distance hypothesis. -/
theorem actual_effect_scalar (C : LabeledBasis rx rz) (g dt β : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ)
    (a : syndromeType rx rz) (c : X ⊕ Z) (value : Bool)
    (patch : Finset (Sites I Freq n)) (R : ℕ) (small : patch.card<R)
    (distance : ∀ w : Word I, wx w<R → wz w<R → wordShift rx rz w=0 →
      ∃ (z : ℂ) (cs : List (X ⊕ Z)), nativeWord w=z • (cs.map (chipCheck rx rz)).prod) :
    let S := packetMesh r (packets blocks dt n)
    let U := meshProduct (nativeTerms (term rx rz g) n) S
    let O := readEffect rx rz C n c value
    let A := pull U (basisToNative rx rz C n O)
    let P := syndromeProjector rx rz C a
    A ∈ algebra Bool patch →
    ∃ q : ℝ, compress (flatEnergy (frequency rx rz) n) β A * push C.U P=(q:ℂ) • push C.U P := by
  intro S U O A P localA
  let F := basisToNative rx rz C n
  let W := meshProduct (terms (termInBasis rx rz C g) n) S
  let L : Mat Chip →ₐ[ℂ] Mat (Joint n) := chipLift
  let D := compress (flatEnergy (frequency rx rz) n) β A
  let T := thermalCompress (bEnergy n) β (pull W O)
  have pIdem : P*P=P := by
    unfold P syndromeProjector Diagonal.realDiag
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases h : C.label i=a <;> simp [h]
  have pHerm : Pᴴ=P := by simp [P,syndromeProjector,Diagonal.realDiag,Matrix.diagonal_conjTranspose]
  have tHerm : Tᴴ=T := by
    have oHerm : Oᴴ=O := by simp [O,readEffect,Diagonal.realDiag,Matrix.diagonal_conjTranspose]
    have pullHerm : (pull W O)ᴴ=pull W O := by
      simp [pull,Matrix.conjTranspose_mul,Matrix.mul_assoc,oHerm]
    ext i j
    have eq (k : Registers (Freq → Bool) n) :
        conj (pull W O (j,k) (i,k))=pull W O (i,k) (j,k) :=
      congrFun (congrFun pullHerm (i,k)) (j,k)
    simp only [T,thermalCompress,Matrix.conjTranspose_apply,Complex.star_def,map_sum,map_mul,
      Complex.conj_ofReal,eq]
  have transport : D=push C.U T := by
    change compress (flatEnergy (frequency rx rz) n) β (pull U (F O))=_
    rw [show U=F W from native_mesh_in_basis rx rz C g dt blocks n r,← basisToNative_pull]
    change compress (flatEnergy (frequency rx rz) n) β (qubitReindex I Freq n (push (L C.U) (pull W O)))=_
    rw [compressed_reindex,thermalCompress_chip_push]
  have frame : readFrame rx rz C D=T := by
    rw [transport]
    change C.Uᴴ*(C.U*T*C.Uᴴ)*(C.Uᴴ)ᴴ=T
    rw [Matrix.conjTranspose_conjTranspose]
    calc
      _ = (C.Uᴴ*C.U)*T*(C.Uᴴ*C.U) := by noncomm_ring
      _ = T := by rw [C.iso,Matrix.one_mul,Matrix.mul_one]
  letI siteEq : DecidableEq (Sites I Freq n) := inferInstance
  let s := univ.filter fun i : I => Sum.inl i ∈ patch
  have size : s.card≤patch.card := by
    have sub : s.map (Function.Embedding.inl : I ↪ I ⊕ (Fin n × Freq)) ⊆ patch := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp (show i ∈ univ.filter (fun j : I => Sum.inl j ∈ patch) from hi)).2
    exact (Finset.card_map _).symm.trans_le (card_le_card sub)
  obtain ⟨z,hz⟩ := compressed_patch_scalar rx rz C a R s (size.trans_lt small) distance D
    (compress_supported _ _ patch _ localA)
  rw [frame] at hz
  have com : Commute P T :=
    stream_sector_charge rx rz C g dt β blocks n r a
      (fun i => if CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label i.1) c=value then 1 else 0)
  have same : T*P=z • P := by
    rw [← hz,com.eq,Matrix.mul_assoc,pIdem]
  have starSame : T*P=conj z • P := by
    have h := congrArg Matrix.conjTranspose same
    simpa only [Matrix.conjTranspose_mul,pHerm,tHerm,com.eq,Matrix.conjTranspose_smul,Complex.star_def] using h
  have realSame : T*P=(z.re:ℂ) • P := by
    rw [Complex.re_eq_add_conj]
    calc
      _ = ((2:ℂ)⁻¹) • (T*P+T*P) := by
        rw [← two_smul ℂ,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]
      _ = ((2:ℂ)⁻¹) • (z • P+conj z • P) :=
        congrArg (fun M : Mat Chip => ((2:ℂ)⁻¹) • M) (congrArg₂ (·+·) same starSame)
      _ = _ := by rw [← add_smul,smul_smul,div_eq_mul_inv,mul_comm]
  refine ⟨z.re,?_⟩
  change D*push C.U P=_
  rw [transport]
  change conjugate C.U C.iso T * conjugate C.U C.iso P=(z.re:ℂ) • conjugate C.U C.iso P
  rw [← map_mul,realSame,map_smul]

omit [DecidableEq G] in
/-- Physical support, stabilizer distance and the actual fresh-packet
state certify same-color independence on every sharp syndrome. -/
theorem native_within_color (C : LabeledBasis rx rz) (g dt β : ℝ)
    (blocks : List (Finset (Term rx rz))) (n r : ℕ)
    (k : Fin n)
    (dis : ∀ b ∈ blocks, (↑b : Set (Term rx rz)).Pairwise
      (fun i j => Disjoint (termPatch rx rz i) (termPatch rx rz j)))
    (q d R : ℕ)
    (size : ∀ j : Fin n × Term rx rz, ((termPatch rx rz j.2).map (phaseSite j.1)).card ≤ q)
    (degree : ∀ x : Sites I Freq n,
      (@Finset.filter (Fin n × Term rx rz) (fun j =>
        x ∈ (termPatch rx rz j.2).map (phaseSite j.1)) (Classical.decPred _) univ).card ≤ d)
    (distance : ∀ w : Word I, wx w<R → wz w<R → wordShift rx rz w=0 →
      ∃ (z : ℂ) (cs : List (X ⊕ Z)), nativeWord w=z • (cs.map (chipCheck rx rz)).prod) :
    let S := packetMesh r (packets blocks dt n)
    let depth := (PacketMeshCones.layers S).length
    let W := meshProduct (terms (termInBasis rx rz C g) n) S
    let m := (1+d*q)^depth
    q*m<R → Wᴴ*W=1 →
    ∃ color : X ⊕ Z → Fin ((q*m)*(m*d)+1),
      ∀ (a : syndromeType rx rz) (ρ : Mat Chip), ρ.trace=1 → syndromeProjector rx rz C a*ρ=ρ →
      PacketConcentration.WithinColor (fun i => (push W (withPacket ρ (bEnergy n) β) i i).re)
        (fun j (c : ChecksOf color j) i => CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) (C.label i.1) c.val) := by
  intro S depth W m safe unit
  obtain ⟨color,separate,hsize,localA⟩ := native_colored_cones rx rz C g dt blocks n r k dis q d size degree
  let sitePatch := fun j : Fin n × Term rx rz => (termPatch rx rz j.2).map (phaseSite j.1)
  let cone (c : X ⊕ Z) := PacketContactGeometry.siteBall sitePatch (sitePatch (k,.inl c)) depth
  refine ⟨color,?_⟩
  intro a ρ hρ support
  have coeff (c : X ⊕ Z) (b : Bool) := actual_effect_scalar rx rz C g dt β blocks n r a c b
    (cone c) R ((hsize c).trans_lt safe) distance (localA c b)
  choose f hf using coeff
  exact within_color_of_physical_cones rx rz C g dt β blocks n r color cone
    ρ (syndromeProjector rx rz C a) hρ support separate f unit localA hf

local notation "Syn" => syndromeType rx rz
local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)

omit [DecidableEq G] in
/-- The same graph coloring supplies the sharp-syndrome moment for
every entrance state. The actual hold returns a coherent chip density
to the lower band under the reference and local-transfer budgets. -/
theorem native_hold_from_geometry
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (blocks : List (Finset (Term rx rz))) (r : ℕ)
    (dis : ∀ b ∈ blocks, (↑b : Set (Term rx rz)).Pairwise
      (fun i j => Disjoint (termPatch rx rz i) (termPatch rx rz j)))
    (q d R : ℕ)
    (distance : ∀ w : Word I, wx w<R → wz w<R → wordShift rx rz w=0 →
      ∃ (z : ℂ) (cs : List (X ⊕ Z)), nativeWord w=z • (cs.map (chipCheck rx rz)).prod)
    (V ρ : Mat Chip) (pos : ρ.PosSemidef) (norm : ρ.trace.re=1)
    (cutIn center meshCost θ loss cutOut : ℝ) (hθ : 0 < θ)
    (supported : (1-upperBand (E ∘ (labeledBasis rx rz orth).label) cutIn)*ρ=ρ)
    (ref : ∀ a : Syn, E a ≤ cutIn →
      LogisticSemigroup.clock E (CSSReferenceMean.sites rx rz) β t E a ≤ center) :
    let n := ⌈t/α^2⌉₊
    let C := labeledBasis rx rz orth
    let P := packets blocks dt n
    let S := packetMesh r P
    let H := terms (termInBasis rx rz C g) n
    let W := meshProduct H S
    let b := bEnergy n
    let e := fun i : Joint n => E (C.label i.1)
    let U₀ := stream (cleanCollision rx rz orth g dt) n
    let U := propagate (physicalSchedule (physicalPhase H (chipLift (C.Uᴴ*V*C.U))) P) (duration P)
    let Wphys := propagate (physicalSchedule (physicalPhase (nativeTerms (term rx rz g) n)
        (qubitReindex I Freq n (chipLift V))) P) (duration P)
    let F := basisToNative rx rz C n
    let μ := center+(Fintype.card (X ⊕ Z):ℝ)*energyError w₀ d₀ t*α+meshCost
    let m := (1+d*q)^(PacketMeshCones.layers S).length
    let spread := (((q*m)*(m*d)+1 : ℕ):ℝ)*(Fintype.card (X ⊕ Z):ℝ)/8
    0<n →
    (∀ j : Fin n × Term rx rz, ((termPatch rx rz j.2).map (phaseSite j.1)).card ≤ q) →
    (∀ x : Sites I Freq n,
      (@Finset.filter (Fin n × Term rx rz) (fun j =>
        x ∈ (termPatch rx rz j.2).map (phaseSite j.1)) (Classical.decPred _) univ).card ≤ d) →
    q*m<R → Wᴴ*W=1 →
    ‖pull W (Diagonal.realDiag e)-pull U₀ (Diagonal.realDiag e)‖ ≤ meshCost →
    (∀ ψ : EuclideanSpace ℂ (Joint n), ‖ψ‖=1 →
      (∑ i, born U ψ i*Real.exp (θ*e i)) ≤
        Real.exp (θ*loss)*(∑ i, born W ψ i*Real.exp (θ*e i))) →
    μ+loss+θ*spread < cutOut →
    0 < θ*(cutOut-μ-loss-θ*spread) ∧
      Thermal.expect (push Wphys (F (withPacket ρ b β))) (F (upperBand e cutOut)) ≤
        Real.exp (-(θ*(cutOut-μ-loss-θ*spread))) := by
  intro n C P S H W b e U₀ U Wphys F μ m spread hn size inc safe unit defect transfer margin
  obtain ⟨color,indep⟩ := native_within_color rx rz C g dt β blocks n r ⟨0,hn⟩ dis q d R
    size inc distance safe unit
  have h (a : {a : Syn // E a ≤ cutIn}) (ψ : EuclideanSpace ℂ Chip) (hψ : ‖ψ‖=1)
      (hs : syndromeProjector rx rz C a.val *ᵥ (fun i => ψ i)=(fun i => ψ i)) :
      syndromeProjector rx rz C a.val*pureDensity ψ=pureDensity ψ := by
    ext i j
    have entry := congrFun hs i
    simp only [syndromeProjector,Diagonal.realDiag,Matrix.mulVec_diagonal] at entry
    simp only [syndromeProjector,Diagonal.realDiag,Matrix.diagonal_mul,pureDensity,Matrix.vecMulVec_apply]
    rw [← mul_assoc,entry]
  have hstat := native_hold_from_clock rx rz orth β g dt α angle ha ha1 ht w₀ d₀ wpos width degree
    blocks r color V ρ pos norm cutIn center meshCost θ loss cutOut hθ supported ref unit defect
    (fun a ψ hψ hs => indep a.val (pureDensity ψ) (pure_normalized ψ hψ) (h a ψ hψ hs))
    transfer
  simpa only [spread,Fintype.card_fin] using hstat (by simpa only [spread,Fintype.card_fin] using margin)

end
end MemoryProofs.CSSHoldOutcomes

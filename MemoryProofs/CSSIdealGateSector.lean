import MemoryProofs.PacketPulseCertified
import MemoryProofs.OrderedVolume
import MemoryProofs.CSSPairedEnergy

namespace MemoryProofs.CSSIdealGateSector

open Matrix Finset MemoryProofs.Thermal MemoryProofs.PhysicalCNOT MemoryProofs.SafeSwap
open MemoryProofs.CSSFrame MemoryProofs.CarrierSwap MemoryProofs.PacketRectangularPulse
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A uniform tilted contraction at all positive tilts forces a pointwise
zero whenever a matrix element would violate the factor-two energy bound. -/
theorem scalar_support (A : Mat N) (e : N → ℝ)
    (tilt : ∀ θ≥0, ‖SpinWords.heat e (-(θ/2))*A*SpinWords.heat e θ‖≤1)
    (i j : N) (jump : 2*e j<e i) : A i j=0 := by
  by_contra ne
  have a : 0<‖A i j‖ := norm_pos_iff.mpr ne
  let gap := e i/2-e j
  have pg : 0<gap := by dsimp [gap]; linarith
  let θ := 1/(gap*‖A i j‖)
  have ht : 0≤θ := by dsimp [θ]; positivity
  let B := SpinWords.heat e (-(θ/2))*A*SpinWords.heat e θ
  have bound := (MemoryProofs.OrderedVolume.entry_le_norm B i j).trans (tilt θ ht)
  have formula : ‖B i j‖=Real.exp (θ*gap)*‖A i j‖ := by
    dsimp only [B]
    rw [SpinWords.heat,SpinWords.heat,Diagonal.realDiag,Diagonal.realDiag,
      Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,norm_mul]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ = (Real.exp (- -(θ/2)*e i)*Real.exp (-θ*e j))*‖A i j‖ := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; dsimp [gap]; ring
  rw [formula] at bound
  have lin := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (θ*gap)) a.le
  have scale : θ*gap*‖A i j‖=1 := by
    dsimp [θ]
    field_simp
  rw [add_mul,scale,one_mul] at lin
  linarith

variable {I L S T K : Type*}
  [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T] [Fintype K] [Zero S] [Zero T]

local notation "ChipType" => Chip L S T

omit [Zero S] [Zero T] in
private theorem select_left (s : S × T) :
    (selectCol (L := L) s)ᴴ*selectCol (L := L) s=1 := by
  ext i j
  by_cases eq : i=j
  · subst j
    simp [Matrix.mul_apply,selectCol,Matrix.one_apply]
  · have ne : (i,s)≠(j,s) := fun h => eq (congrArg Prod.fst h)
    simp [Matrix.mul_apply,selectCol,Matrix.one_apply,ne,eq,Ne.symm eq]

/-- Restrict the exact physical transversal gate to the zero-check columns
of any completed decoder. The restriction is unitary and gives the
encoded endpoint identity used by the rectangular pulse theorem. -/
theorem encoded_gate_from_energy (rows : K → Seed I)
    (css : ∀ i j, Orth (rows i) (rows j))
    (V : Matrix (Space I) ChipType ℂ) (left : Vᴴ*V=1) (right : V*Vᴴ=1)
    (E : S × T → ℝ) (basis : decode V (energyMatrix rows)=Diagonal.realDiag (fun i : ChipType => E i.2))
    (ground : E 0=0) (excited : ∀ s ≠ 0, 0<E s) :
    ∃ G₀ : Mat L, gramUnit G₀ ∧
      DecodedCNOT.spinGate V*selectCol 0=selectCol 0*G₀ := by
  let A := DecodedCNOT.spinGate V
  let Q : Matrix ChipType L ℂ := selectCol 0
  let G₀ := Qᴴ*A*Q
  have supported (i : ChipType) (j : L) (neq : i.2≠0) : A i (j,0)=0 := by
    apply scalar_support A (fun i => E i.2) (fun θ h => ideal_gate_tilt rows css V left right _ basis θ h)
    simpa only [ground,mul_zero] using excited i.2 neq
  have eq : A*Q=Q*G₀ := by
    ext ⟨i,s⟩ j
    have right : (Q*G₀) (i,s) j=(if s=0 then G₀ i j else 0) := by
      by_cases h : s=0 <;> simp [Q,selectCol,Matrix.mul_apply,ite_mul,Prod.mk.injEq,h]
    have val : G₀ i j=A (i,0) (j,0) := by
      simp [G₀,Q,selectCol,Matrix.mul_apply,ite_mul,mul_ite]
    have left : (A*Q) (i,s) j=A (i,s) (j,0) := by
      simp [Q,selectCol,Matrix.mul_apply,mul_ite]
    rw [right,left,val]
    by_cases h : s=0
    · simp [h]
    · simpa only [if_neg h] using supported (i,s) j h
  have uni : Aᴴ*A=1 := by
    change (Vᴴ*PhysicalCNOT.G*V)ᴴ*(Vᴴ*PhysicalCNOT.G*V)=1
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ,right,Matrix.one_mul,← Matrix.mul_assoc PhysicalCNOT.Gᴴ,
      PhysicalCNOT.gate_unit,Matrix.one_mul,left]
  have x := congrArg (fun P : Matrix ChipType L ℂ => Pᴴ*P) eq
  simp only at x
  have aa : (A*Q)ᴴ*(A*Q)=1 := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,uni,Matrix.one_mul]
    exact select_left 0
  have bb : (Q*G₀)ᴴ*(Q*G₀)=G₀ᴴ*G₀ := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Qᴴ Q,
      select_left 0,Matrix.one_mul]
  rw [aa,bb] at x
  exact ⟨G₀,x.symm,eq⟩

private theorem bit_weight_zero {Q : Type*} [Fintype Q]
    (v : CNOT.Bits Q) (v0 : Barrier.weight v=0) : v=0 := by
  funext q
  by_contra ne
  have m : q ∈ Finset.univ.filter (fun i => v i≠0) := mem_filter.mpr ⟨mem_univ _,ne⟩
  have p := Finset.card_pos.mpr ⟨q,m⟩
  exact (Nat.ne_of_gt p) v0

/-- A nonzero realized syndrome excites at least one actual row. -/
theorem occupied_energy_zero_iff {I X Z : Type*} [Fintype X] [Fintype Z]
    (hx : CNOT.Bits I →+ CNOT.Bits X) (hz : CNOT.Bits I →+ CNOT.Bits Z)
    (s : hx.range × hz.range) :
    SyndromeEnergy.penaltyEnergy hx hz s=0 ↔ s=0 := by
  rw [SyndromeEnergy.penaltyEnergy]
  constructor
  · intro h
    have a : Barrier.weight s.1.val=0 := by
      exact_mod_cast (show (Barrier.weight s.1.val:ℝ)=0 by
        linarith [Nat.cast_nonneg (α := ℝ) (Barrier.weight s.1.val),
          Nat.cast_nonneg (α := ℝ) (Barrier.weight s.2.val)])
    have b : Barrier.weight s.2.val=0 := by
      exact_mod_cast (show (Barrier.weight s.2.val:ℝ)=0 by
        linarith [Nat.cast_nonneg (α := ℝ) (Barrier.weight s.1.val),
          Nat.cast_nonneg (α := ℝ) (Barrier.weight s.2.val)])
    apply Prod.ext
    · apply Subtype.ext
      change s.1.val=0
      exact bit_weight_zero s.1.val a
    · apply Subtype.ext
      change s.2.val=0
      exact bit_weight_zero s.2.val b
  · rintro rfl
    simp [Barrier.weight]

/-- Assemble the completed minimum-word decoder, the native coordinate
change, and the encoded endpoint for the same physical occupied-check
Hamiltonian used during the packet hold. -/
theorem encode_on_constructed_decoder {Q X Z R : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype X] [Fintype Z] [Fintype R]
    (rx : X → CNOT.Bits (Bool × Q)) (rz : Z → CNOT.Bits (Bool × Q))
    [Fintype (CSSPauliChecks.rowMap rx).range] [Fintype (CSSPauliChecks.rowMap rz).range]
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (rows : R → Seed Q) (css : ∀ a b, Orth (rows a) (rows b))
    (sameEnergy : CSSPulseChart.pulseLift (CSSPacketSchedule.chipEnergy rx rz)=energyMatrix rows) :
    let C := CSSSyndromeBasis.labeledBasis rx rz orth
    letI : DecidableEq (CSSDecoderOrbit.Logical rx rz C) := Subtype.instDecidableEq
    let D := CSSDecoderOrbit.decoder rx rz C (CSSDecoderOrbit.minimumWords rx rz)
    let V := CSSPulseChart.decoderLift D
    Vᴴ*V=1 ∧ V*Vᴴ=1 ∧
      (∃ G₀, gramUnit G₀ ∧ DecodedCNOT.spinGate V*selectCol 0=selectCol 0*G₀) := by
  intro C D V
  let hx := CSSPauliChecks.rowMap rx
  let hz := CSSPauliChecks.rowMap rz
  let E := fun s : hz.range × hx.range => SyndromeEnergy.penaltyEnergy hx hz s.swap
  have shiftEq := CSSDecoderOrbit.minimum_words_shift rx rz
  have iso := CSSDecoderOrbit.decoder_unitary rx rz C (CSSDecoderOrbit.minimumWords rx rz) shiftEq
  have iz := CSSPulseChart.decoder_lift_unitary D iso.1 iso.2
  have basis : decode V (energyMatrix rows)=Diagonal.realDiag (fun i => E i.2) := by
    change Vᴴ*energyMatrix rows*V=_
    rw [← sameEnergy,CSSPulseChart.decoder_lift_coordinates D]
    exact CSSDecoderOrbit.decoder_energy rx rz orth (CSSDecoderOrbit.minimumWords rx rz) shiftEq
  have ground : E 0=0 := (occupied_energy_zero_iff hx hz _).2 rfl
  have excited (s : hz.range × hx.range) (ne : s≠0) : 0<E s := by
    apply lt_of_le_of_ne
    · change 0≤(Barrier.weight s.2.val:ℝ)+(Barrier.weight s.1.val:ℝ)
      positivity
    · intro h
      have eq := (occupied_energy_zero_iff hx hz _).mp h.symm
      exact ne (by simpa only [Prod.swap_swap] using congrArg Prod.swap eq)
  exact ⟨iz.1,iz.2,encoded_gate_from_energy rows css V iz.1 iz.2 E basis ground excited⟩

/-- For identical CSS banks, the encoding basis, operational decoder and
ideal endpoint all refer to the same explicitly paired rows. -/
theorem encode_on_paired_decoder {Q X Z : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (RX : X → CNOT.Bits Q) (RZ : Z → CNOT.Bits Q)
    [Fintype (CSSPauliChecks.rowMap (fun a : X × Bool => CSSPairedEnergy.bankRow a.2 (RX a.1))).range]
    [Fintype (CSSPauliChecks.rowMap (fun b : Z × Bool => CSSPairedEnergy.bankRow b.2 (RZ b.1))).range]
    (orth : ∀ x z, ∑ i, RX x i*RZ z i=0) :
    let rx := fun a : X × Bool => CSSPairedEnergy.bankRow a.2 (RX a.1)
    let rz := fun b : Z × Bool => CSSPairedEnergy.bankRow b.2 (RZ b.1)
    let C := CSSSyndromeBasis.labeledBasis rx rz (CSSPairedEnergy.paired_orth RX RZ orth)
    let D := CSSDecoderOrbit.decoder rx rz C (CSSDecoderOrbit.minimumWords rx rz)
    let V := CSSPulseChart.decoderLift D
    ∃ G₀, gramUnit G₀ ∧ DecodedCNOT.spinGate V*selectCol 0=selectCol 0*G₀ := by
  intro rx rz C D V
  exact (encode_on_constructed_decoder rx rz (CSSPairedEnergy.paired_orth RX RZ orth)
    (CSSPairedEnergy.seedRows RX RZ) (CSSPairedEnergy.seeds_orth RX RZ orth)
    (CSSPairedEnergy.paired_energy RX RZ)).2.2

end
end MemoryProofs.CSSIdealGateSector

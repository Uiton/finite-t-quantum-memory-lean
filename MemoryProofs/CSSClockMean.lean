import MemoryProofs.CSSSyndromeBasis
import MemoryProofs.FreshPacketStream

namespace MemoryProofs.CSSClockMean
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.Gibbs MemoryProofs.ResonantPackets MemoryProofs.LogisticLocal
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSDecodedPauli MemoryProofs.CSSSyndromeBasis
open MemoryProofs.CSSPacketFrequencies MemoryProofs.PacketOperatorClock
open MemoryProofs.LogisticSemigroup (clock generator)
open MemoryProofs.PacketLogicalClock (readout readout_apply)
open MemoryProofs.PrivatePacket (contact contact_hermitian)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open MemoryProofs.FreshPacketStream
open MemoryProofs.PacketOrbitReturn (upperBand)
open MemoryProofs.PacketContactConstruction (chipLift)
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

variable {I X Z : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
    [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Syn" => syndromeType rx rz
local notation "Chip" => (I → Bool)
local notation "Bath" => (Labels rx rz → Bool)
local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)
local notation "coord" => checkBit (rowMap rx) (rowMap rz)
local notation "dest" => (fun p (x : Syn) => x+shift rx rz p)

private def checkCost (c : X ⊕ Z) (x : Syn) : ℝ :=
  if coord x c ≠ 0 then 1 else 0

omit [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
private theorem checkCost_local (c : X ⊕ Z) : Supported coord {c} (checkCost rx rz c) := by
  intro x y h
  simp only [checkCost, h c (mem_singleton_self c)]

omit [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] in
private theorem checkCost_norm (c : X ⊕ Z) : ‖checkCost rx rz c‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro x
  by_cases h : coord x c ≠ 0 <;> simp [checkCost,h]

private theorem checkCost_generator (c : X ⊕ Z) (β : ℝ) (w₀ d₀ : ℕ)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀) :
    ‖generator E dest β (checkCost rx rz c)‖ ≤ 2*((2*w₀:ℕ):ℝ) := by
  let patch p := changedChecks (rowMap rx) (rowMap rz) (shift rx rz p)
  have near (x : X ⊕ Z) : (univ.filter fun p => x ∈ patch p).card ≤ 2*w₀ := by
    have eq := CSSPauliComparison.proposal_degree rx rz (Function.Embedding.refl I) x
    simp only [patch,changedChecks,mem_filter,mem_univ,true_and] at ⊢
    rw [eq,CSSPauliChecks.patch,card_map]
    exact Nat.mul_le_mul_left _ (width x)
  have size (p : I × Axis) : (patch p).card ≤ d₀ := by
    refine (CSSPauliComparison.changed_degree rx rz (Function.Embedding.refl I) p).trans ?_
    simpa only [chip_mem_patch] using degree p.1
  obtain ⟨_,_,_,h⟩ := generator_local coord E dest patch
    (css_local_moves (rowMap rx) (rowMap rz) (shift rx rz)) {c} _
    (checkCost_local rx rz c) β (2*w₀) d₀ near size
  simp only [card_singleton,Nat.cast_one,mul_one] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (checkCost_norm rx rz c))

/-- The one-check error coefficient. Only check width, site incidence and
the rescaled cooling time enter this coefficient. -/
def energyError (w₀ d₀ : ℕ) (t : ℝ) : ℝ :=
  let d := 2*w₀
  let growth := ((1+d*d₀:ℕ):ℝ)
  let μ := Real.log (growth^4)+1
  let η := growth*Real.exp (-μ)
  let cap := (2*(d:ℝ)*Real.exp ((d₀*d:ℕ)*t*Real.exp μ))/η
  2*(t+1)*(clockConstant w₀ d₀*(w₀:ℝ)^3*(1+2*(cap*t))*(1-growth^3*η)⁻¹)+2*(d:ℝ)

private theorem prefactor_nonneg (w₀ d₀ : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ energyError w₀ d₀ t-2*((2*w₀:ℕ):ℝ) := by
  dsimp only [energyError]
  rw [add_sub_cancel_right]
  let growth := ((1+2*w₀*d₀:ℕ):ℝ)
  let μ := Real.log (growth^4)+1
  let η := growth*Real.exp (-μ)
  have growPos : 0 < growth := by dsimp [growth]; positivity
  have ηpos : 0 < η := mul_pos growPos (Real.exp_pos _)
  have eq : growth^3*η=Real.exp (-1) := by
    rw [show growth^3*η=growth^4*Real.exp (-μ) by dsimp [η]; ring,
      show -μ= -1-Real.log (growth^4) by dsimp [μ]; ring,Real.exp_sub,
      Real.exp_log (pow_pos growPos _)]
    field_simp
  have tail : 0 ≤ 1-growth^3*η := by
    rw [eq,sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  have C : 0 ≤ clockConstant w₀ d₀ :=
    le_trans (by positivity) (le_max_left _ _)
  change 0 ≤ 2*(t+1)*(clockConstant w₀ d₀*(w₀:ℝ)^3*
    (1+2*((2*((2*w₀:ℕ):ℝ)*Real.exp ((d₀*(2*w₀):ℕ)*t*Real.exp μ)/η)*t))*(1-growth^3*η)⁻¹)
  positivity

theorem energyError_nonneg (w₀ d₀ : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ energyError w₀ d₀ t :=
  (show 0 ≤ 2*((2*w₀:ℕ):ℝ) by positivity).trans
    (sub_nonneg.mp (prefactor_nonneg w₀ d₀ t ht))

omit [DecidableEq I] [DecidableEq X] [DecidableEq Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
/-- For a check list with nonempty supports, site incidence bounds the
number of listed checks by a constant times the number of physical qubits. -/
theorem check_count_le (d₀ : ℕ)
    (nonempty : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).Nonempty)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀) :
    Fintype.card (X ⊕ Z) ≤ Fintype.card I*d₀ := by
  calc
    _ = ∑ _c : X ⊕ Z, (1:ℕ) := by simp
    _ ≤ ∑ c : X ⊕ Z, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card :=
      Finset.sum_le_sum fun c _ => Finset.Nonempty.card_pos (nonempty c)
    _ = ∑ i : I, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card := by
      have rows (c : X ⊕ Z) :
          (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card =
            ∑ i : I, if CSSPauliChecks.row rx rz c i ≠ 0 then (1:ℕ) else 0 :=
        (Finset.sum_boole (α := ℕ) _ _).symm
      have cols (i : I) :
          (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card =
            ∑ c : X ⊕ Z, if CSSPauliChecks.row rx rz c i ≠ 0 then (1:ℕ) else 0 :=
        (Finset.sum_boole (α := ℕ) _ _).symm
      simp only [rows,cols]
      exact Finset.sum_comm
    _ ≤ ∑ _i : I, d₀ := Finset.sum_le_sum fun i _ => degree i
    _ = _ := by simp

/-- The exact one-packet clean evolution in the complete CSS check basis,
using the private frequencies determined by the binary rows. -/
def cleanCollision (orth : ∀ x z, ∑ i, rx x i*rz z i=0) (g dt : ℝ) : Mat (Chip × Bath) :=
  let basis := labeledBasis rx rz orth
  let ω := frequency rx rz
  let e := E ∘ basis.label
  let V := ∑ j, contact e ω j (decoded basis.U (owner rx rz j))
  evolution (Diagonal.realDiag (bare e (PrivatePacket.energy ω))+(g:ℂ) • V) dt

omit [DecidableEq X] [DecidableEq Z] in
theorem cleanCollision_unitary (orth : ∀ x z, ∑ i, rx x i*rz z i=0) (g dt : ℝ) :
    (cleanCollision rx rz orth g dt)ᴴ*cleanCollision rx rz orth g dt=1 := by
  unfold cleanCollision
  apply mul_eq_one_comm.mp
  apply evolution_unitary
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,
    Complex.star_def,Complex.conj_ofReal,contact_hermitian]
  congr 1
  ext i j
  by_cases eq : i=j
  · subst j
    simp [Diagonal.realDiag,Matrix.conjTranspose_apply,Complex.star_def]
  · simp [Diagonal.realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply,
      Complex.star_def,eq,Ne.symm eq]

private theorem iterate_sum {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [Fintype F] (Q : A →L[ℂ] A) (a : F → A) (n : ℕ) :
    Q^[n] (∑ j, a j)=∑ j, Q^[n] (a j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sum]

/-- The actual joint fresh-packet circuit has an extensive bound on the
total chip energy observable relative to the logistic reference clock. -/
theorem stream_energy_comparison
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀) :
    let label := (labeledBasis rx rz orth).label
    let U := cleanCollision rx rz orth g dt
    let b := PrivatePacket.energy (frequency rx rz)
    let n := ⌈t/α^2⌉₊
    ‖packetStep (stream U n) (streamEnergy b n) β (readout label E) -
      readout label (clock E dest β t E)‖ ≤
      (Fintype.card (X ⊕ Z):ℝ)*energyError w₀ d₀ t*α := by
  dsimp only
  rw [stream_step]
  let label := (labeledBasis rx rz orth).label
  let n := ⌈t/α^2⌉₊
  let Q := packetStep (cleanCollision rx rz orth g dt) (PrivatePacket.energy (frequency rx rz)) β
  let R := clock E dest β t
  let f := checkCost rx rz
  have localBound (c : X ⊕ Z) :
      ‖Q^[n] (readout label (f c))-readout label (R (f c))‖ ≤ energyError w₀ d₀ t*α := by
    have hc := (clock_from_rows rx rz orth β g dt α angle ha ha1 (f c) ht {c}
      (checkCost_local rx rz c) w₀ d₀ wpos width degree).2
    simp only [card_singleton,max_self,Nat.mul_one,Nat.cast_one] at hc
    have hn := checkCost_norm rx rz c
    have hg := checkCost_generator rx rz c β w₀ d₀ width degree
    have pref := prefactor_nonneg w₀ d₀ t ht
    let K := generator E dest β
    let A := energyError w₀ d₀ t-2*((2*w₀:ℕ):ℝ)
    have hc' :
        ‖Q^[n] (readout label (f c))-readout label (R (f c))‖ ≤
          (A*‖f c‖+‖K (f c)‖)*α := by
      refine hc.trans_eq ?_
      dsimp only [A,energyError,K]
      rw [add_sub_cancel_right]
      ring_nf
    refine hc'.trans (mul_le_mul_of_nonneg_right ?_ ha.le)
    calc
      _ ≤ A*1+2*((2*w₀:ℕ):ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hn pref) hg
      _ = energyError w₀ d₀ t := by dsimp [A]; ring
  have eSum : E = ∑ c, f c := by
    funext x
    simpa only [Finset.sum_apply] using penalty_sum (rowMap rx) (rowMap rz) x
  change ‖Q^[n] (readout label E)-readout label (R E)‖ ≤ _
  conv_lhs => rw [eSum]
  simp only [map_sum,iterate_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc] using (sum_le_sum (fun c _ => localBound c))

/-- The extensive bound controls the physical mean after the actual
joint stream for every normalized, possibly coherent chip density. -/
theorem stream_energy_mean
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (ρ : Mat Chip) (positive : ρ.PosSemidef) (traceOne : ρ.trace=1) :
    let label := (labeledBasis rx rz orth).label
    let W := stream (cleanCollision rx rz orth g dt) ⌈t/α^2⌉₊
    let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) ⌈t/α^2⌉₊
    let e := fun i : Chip × Registers Bath ⌈t/α^2⌉₊ => E (label i.1)
    |expect (push W (withPacket ρ b β)) (Diagonal.realDiag e) -
      expect ρ (readout label (clock E dest β t E))| ≤
      (Fintype.card (X ⊕ Z):ℝ)*energyError w₀ d₀ t*α := by
  dsimp only
  change |expect (push _ (withPacket ρ _ β)) (Diagonal.realDiag (fun i =>
    (E ∘ (labeledBasis rx rz orth).label) i.1)) - _| ≤ _
  rw [← lift_realDiag (E ∘ (labeledBasis rx rz orth).label)]
  change |expect (push _ (withPacket ρ _ β)) (chipLift (readout (labeledBasis rx rz orth).label E)) - _| ≤ _
  rw [stream_expect]
  apply (expect_difference_le ρ _ _ positive traceOne).trans
  rw [← stream_step]
  exact stream_energy_comparison rx rz orth β g dt α angle ha ha1 ht w₀ d₀ wpos width degree

section Entrance
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- An entrance-band bound on a scalar reference observable controls
its mean for any positive density supported on that band. -/
theorem band_reference_mean (ρ : Mat N) (pos : ρ.PosSemidef) (normalized : ρ.trace=1)
    (e f : N → ℝ) (cut center : ℝ)
    (supported : (1-upperBand e cut)*ρ=ρ)
    (reference : ∀ i, e i ≤ cut → f i ≤ center) :
    expect ρ (Diagonal.realDiag f) ≤ center := by
  let weight := fun i => (ρ i i).re
  have nonneg (i : N) : 0 ≤ weight i := by
    simpa [weight, Matrix.mulVec, dotProduct, Pi.single_apply] using
      pos.re_dotProduct_nonneg (Pi.single i (1:ℂ))
  have off (i : N) (h : cut < e i) : weight i=0 := by
    have hi := congrFun (congrFun supported i) i
    simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,upperBand,Diagonal.realDiag,Matrix.diagonal_mul,
      if_pos h,Complex.ofReal_one,one_mul,sub_self] at hi
    exact (congrArg Complex.re hi.symm).trans Complex.zero_re
  have total : ∑ i, weight i=1 := by
    simpa only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re, weight] using
      congrArg Complex.re normalized
  have sum : expect ρ (Diagonal.realDiag f) = ∑ i, weight i*f i := by
    simp only [Thermal.expect,Diagonal.realDiag,Matrix.mul_diagonal,Matrix.trace,Matrix.diag,
      Complex.re_sum,weight]
    apply sum_congr rfl
    intro i _
    rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
  rw [sum, ← one_mul center, ← total, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : e i ≤ cut
  · exact mul_le_mul_of_nonneg_left (reference i h) (nonneg i)
  · simp only [off i (lt_of_not_ge h),zero_mul,le_refl]

end Entrance

/-- A uniform reference cooling bound on the entrance band gives a
bound on the mean of the clean, thermally loaded joint collision protocol. -/
theorem stream_energy_mean_from_band
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (ρ : Mat Chip) (positive : ρ.PosSemidef) (traceOne : ρ.trace=1)
    (cut center : ℝ)
    (supported : (1-upperBand (E ∘ (labeledBasis rx rz orth).label) cut)*ρ=ρ)
    (ref : ∀ a : Syn, E a ≤ cut → clock E dest β t E a ≤ center) :
    let label := (labeledBasis rx rz orth).label
    let W := stream (cleanCollision rx rz orth g dt) ⌈t/α^2⌉₊
    let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) ⌈t/α^2⌉₊
    let e := fun i : Chip × Registers Bath ⌈t/α^2⌉₊ => E (label i.1)
    expect (push W (withPacket ρ b β)) (Diagonal.realDiag e) ≤
      center+(Fintype.card (X ⊕ Z):ℝ)*energyError w₀ d₀ t*α := by
  let label := (labeledBasis rx rz orth).label
  have err := (abs_le.mp (stream_energy_mean rx rz orth β g dt α angle ha ha1
    ht w₀ d₀ wpos width degree ρ positive traceOne)).2
  have mean : expect ρ (readout label (clock E dest β t E)) ≤ center :=
    band_reference_mean ρ positive traceOne (E ∘ label) (clock E dest β t E ∘ label)
      cut center supported (fun i h => ref (label i) h)
  dsimp only
  linarith

section Mesh
open MemoryProofs.PacketConcentration (WithinColor avg bit colored_moment)
open MemoryProofs.PacketThermalReturn (thermal_state)
variable {N : Type*} [Fintype N] [DecidableEq N]
variable {G : Type*} [Fintype G] [Nonempty G] {J : G → Type*} [∀ g, Fintype (J g)]

/-- The colored moment consumes a mean bound on the same joint output
density whose check outcomes factorize within each color. -/
theorem colored_moment_of_mean (σ : Mat N) (pos : σ.PosSemidef) (normalized : σ.trace.re=1)
    (e : N → ℝ) (hit : (g : G) → J g → N → Bool) (a : (g : G) → J g → ℝ)
    (ha : ∀ g j, 0 ≤ a g j)
    (energy : ∀ i, e i=∑ g, ∑ j, a g j*bit (hit g j i))
    (indep : WithinColor (fun i => (σ i i).re) hit) (center spread θ : ℝ)
    (hθ : 0 ≤ θ) (mean : expect σ (Diagonal.realDiag e) ≤ center)
    (width : (Fintype.card G:ℝ)*(∑ g, ∑ j, (a g j)^2)/8 ≤ spread) :
    expect σ (Diagonal.realDiag fun i => Real.exp (θ*e i)) ≤
      Real.exp (θ*center+θ^2*spread) := by
  let p := fun i => (σ i i).re
  have nn (i : N) : 0 ≤ p i := by
    simpa [p, Matrix.mulVec, dotProduct, Pi.single_apply] using
      pos.re_dotProduct_nonneg (Pi.single i (1:ℂ))
  have total : (∑ i, p i)=1 := by
    simpa only [p, Matrix.trace, Matrix.diag, Complex.re_sum] using normalized
  have measure (f : N → ℝ) : expect σ (Diagonal.realDiag f)=avg p f := by
    simp only [Thermal.expect,Diagonal.realDiag,Matrix.mul_diagonal,Matrix.trace,Matrix.diag,
      Complex.re_sum,avg,p]
    apply sum_congr rfl
    intro i _
    rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
  have mean' : (∑ g, ∑ j, a g j * avg p (fun i => bit (hit g j i))) ≤ center := by
    rw [measure] at mean
    simpa only [avg,energy,mul_sum,sum_comm (s := (univ : Finset N)),← mul_assoc,
      mul_comm (a _ _),sum_mul] using mean
  rw [measure]
  simp_rw [energy]
  apply (colored_moment p nn total hit indep a ha hθ).trans
  apply Real.exp_le_exp.mpr
  have q := mul_le_mul_of_nonneg_left width (sq_nonneg θ)
  linarith [mul_le_mul_of_nonneg_left mean' hθ]

/-- Transfer the clean stream mean to the auxiliary circuit and use the
colored moment on that circuit's loaded check distribution. -/
theorem stream_mesh_moment_from_band
    (orth : ∀ x z, ∑ i, rx x i*rz z i=0)
    (β g dt α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (w₀ d₀ : ℕ) (wpos : 1 ≤ w₀)
    (width : ∀ c, (univ.filter fun i => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ w₀)
    (degree : ∀ i, (univ.filter fun c => CSSPauliChecks.row rx rz c i ≠ 0).card ≤ d₀)
    (ρ : Mat Chip) (positive : ρ.PosSemidef) (traceOne : ρ.trace=1)
    (cut center meshCost spread θ : ℝ) (hθ : 0 ≤ θ)
    (supported : (1-upperBand (E ∘ (labeledBasis rx rz orth).label) cut)*ρ=ρ)
    (ref : ∀ a : Syn, E a ≤ cut → clock E dest β t E a ≤ center)
    (W : Mat (Chip × Registers Bath ⌈t/α^2⌉₊)) (unit : Wᴴ*W=1)
    (defect : let U := stream (cleanCollision rx rz orth g dt) ⌈t/α^2⌉₊
      let O := Diagonal.realDiag fun i : Chip × Registers Bath ⌈t/α^2⌉₊ =>
        E ((labeledBasis rx rz orth).label i.1)
      ‖pull W O-pull U O‖ ≤ meshCost)
    (hit : (g : G) → J g → (Chip × Registers Bath ⌈t/α^2⌉₊) → Bool)
    (a : (g : G) → J g → ℝ) (ha' : ∀ g j, 0 ≤ a g j)
    (energy : ∀ i, E ((labeledBasis rx rz orth).label i.1)=∑ g, ∑ j, a g j*bit (hit g j i))
    (indep : let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) ⌈t/α^2⌉₊
      WithinColor (fun i => (push W (withPacket ρ b β) i i).re) hit)
    (variance : (Fintype.card G:ℝ)*(∑ g, ∑ j, (a g j)^2)/8 ≤ spread) :
    let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) ⌈t/α^2⌉₊
    let e := fun i : Chip × Registers Bath ⌈t/α^2⌉₊ => E ((labeledBasis rx rz orth).label i.1)
    expect (push W (withPacket ρ b β)) (Diagonal.realDiag fun i => Real.exp (θ*e i)) ≤
      Real.exp (θ*(center+(Fintype.card (X ⊕ Z):ℝ)*energyError w₀ d₀ t*α+meshCost)+θ^2*spread) := by
  let n := ⌈t/α^2⌉₊
  let b := streamEnergy (PrivatePacket.energy (frequency rx rz)) n
  let e := fun i : Chip × Registers Bath n => E ((labeledBasis rx rz orth).label i.1)
  let U := stream (cleanCollision rx rz orth g dt) n
  let σ := withPacket ρ b β
  let O := Diagonal.realDiag e
  have norm : ρ.trace.re=1 := by rw [traceOne,Complex.one_re]
  obtain ⟨pσ,nσ⟩ := thermal_state b β ρ positive norm
  have trσ : σ.trace=1 := by
    apply Complex.ext
    · exact nσ
    · have h := congrArg Complex.im (Matrix.trace_conjTranspose σ ▸
        congrArg Matrix.trace pσ.1.eq)
      change (star σ.trace).im = σ.trace.im at h
      simp only [Complex.star_def,Complex.conj_im] at h
      rw [Complex.one_im]
      linarith
  have normW : (push W σ).trace.re=1 := by
    rw [push,Matrix.trace_mul_comm,← Matrix.mul_assoc,unit,Matrix.one_mul]
    exact nσ
  have transfer : expect (push W σ) O-expect (push U σ) O ≤ meshCost := by
    rw [Thermal.transport,Thermal.transport]
    exact (abs_le.mp (expect_difference_le σ _ _ pσ trσ)).2.trans defect
  have clean := stream_energy_mean_from_band rx rz orth β g dt α angle ha ha1
    ht w₀ d₀ wpos width degree ρ positive traceOne cut center supported ref
  have mean : expect (push W σ) O ≤ center+(Fintype.card (X ⊕ Z):ℝ)*energyError w₀ d₀ t*α+meshCost := by
    change expect (push U σ) O ≤ _ at clean
    linarith
  exact colored_moment_of_mean (push W σ) (pσ.mul_mul_conjTranspose_same W) normW
    e hit a ha' energy indep _ spread θ hθ mean variance

end Mesh

end
end MemoryProofs.CSSClockMean

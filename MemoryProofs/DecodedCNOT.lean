import MemoryProofs.SyndromeEnergy
import MemoryProofs.NativeDrive

namespace MemoryProofs.DecodedCNOT
open Matrix Finset MemoryProofs.Thermal MemoryProofs.SafeSwap MemoryProofs.CarrierSwap
open MemoryProofs.PhysicalCNOT MemoryProofs.CSSFrame MemoryProofs.DecodedHold
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 3000000

variable {I : Type*} [Fintype I] [DecidableEq I]

def xSeed (i : I) : Seed I := .X (Pi.single i 1)
def zSeed (i : I) : Seed I := .Z (Pi.evalAddMonoidHom (fun _ : I => CNOT.Bit) i)

def pauli : (Bool × I) × Axis → Mat (Space I)
  | ((b,i),.X) => stabilizer b (xSeed i)
  | ((b,i),.Z) => stabilizer b (zSeed i)
  | ((b,i),.Y) => Complex.I • (stabilizer b (xSeed i)*stabilizer b (zSeed i))

def xImage (b : Bool) (i : I) : Word (Bool × I) :=
  if b then [((true,i),.X),((false,i),.X)] else [((false,i),.X)]

def zImage (b : Bool) (i : I) : Word (Bool × I) :=
  if b then [((true,i),.Z)] else [((false,i),.Z),((true,i),.Z)]

def image : (Bool × I) × Axis → Word (Bool × I)
  | ((b,i),.X) => xImage b i
  | ((b,i),.Z) => zImage b i
  | ((b,i),.Y) => xImage b i ++ zImage b i

def phase (a : (Bool × I) × Axis) : ℂ := if a.2=.Y then Complex.I else 1

omit [Fintype I] [DecidableEq I] in
theorem image_weight (w : Word (Bool × I)) :
    wx (w.flatMap image) ≤ 2*wx w ∧ wz (w.flatMap image) ≤ 2*wz w := by
  induction w with
  | nil => simp [wx,wz]
  | cons a w ih =>
    obtain ⟨⟨b,i⟩,axis⟩ := a
    simp only [List.flatMap_cons,DecodedSafety.wx_append,DecodedSafety.wz_append,wx,wz] at *
    cases b <;> cases axis <;>
      simp [image,xImage,zImage,wx,wz,xbit,zbit] <;> omega

private theorem word_append (w v : Word (Bool × I)) :
    physicalWord pauli (w++v)=physicalWord pauli w*physicalWord pauli v := by
  induction w with
  | nil => simp [physicalWord]
  | cons a w ih => simp only [List.cons_append,physicalWord,ih,Matrix.mul_assoc]

private theorem conjugate_mul (A B : Mat (Space I)) :
    G*(A*B)*G=(G*A*G)*(G*B*G) := by
  symm
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G G (B*G),gate_sq,Matrix.one_mul]

private theorem x_image (b : Bool) (i : I) :
    G*stabilizer b (xSeed i)*G=physicalWord pauli (xImage b i) := by
  cases b
  · simpa [CheckGate.pull,gate_herm,copied,xSeed,xImage,physicalWord,pauli] using
      (fixed_conjugation (xSeed i))
  · simpa [CheckGate.pull,gate_herm,copied,xSeed,xImage,physicalWord,pauli] using
      (copied_conjugation (xSeed i))

private theorem z_image (b : Bool) (i : I) :
    G*stabilizer b (zSeed i)*G=physicalWord pauli (zImage b i) := by
  cases b
  · simpa [CheckGate.pull,gate_herm,copied,zSeed,zImage,physicalWord,pauli] using
      (copied_conjugation (zSeed i))
  · simpa [CheckGate.pull,gate_herm,copied,zSeed,zImage,physicalWord,pauli] using
      (fixed_conjugation (zSeed i))

/-- Actual transversal CNOT conjugation, with the phase of a Y letter
and both CSS weights tracked independently. -/
theorem image_letter (a : (Bool × I) × Axis) :
    G*pauli a*G=phase a • physicalWord pauli (image a) := by
  obtain ⟨⟨b,i⟩,axis⟩ := a
  cases axis with
  | X => simpa [pauli,phase,image] using x_image b i
  | Z => simpa [pauli,phase,image] using z_image b i
  | Y =>
    simp only [pauli,phase,if_true,image,Matrix.mul_smul,Matrix.smul_mul]
    rw [conjugate_mul,x_image,z_image,word_append]

theorem image_word (w : Word (Bool × I)) :
    G*physicalWord pauli w*G=(w.map phase).prod • physicalWord pauli (w.flatMap image) := by
  induction w with
  | nil => simp [physicalWord,gate_sq]
  | cons a w ih =>
    rw [physicalWord,conjugate_mul,image_letter,ih,List.map_cons,List.prod_cons,
      List.flatMap_cons,word_append,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

variable {L S T B : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
  [AddCommGroup S] [AddCommGroup T]

def spinGate (U : Matrix (Space I) (Chip L S T) ℂ) : Mat (Chip L S T) := Uᴴ*G*U

omit [Fintype B] [DecidableEq B] [AddCommGroup S] [AddCommGroup T] [DecidableEq L] [DecidableEq S] [DecidableEq T] in
private theorem frame_product (U : Matrix (Space I) (Chip L S T) ℂ) (right : U*Uᴴ=1)
    (X Y : Mat (Space I)) :
    (Uᴴ*X*U)*(Uᴴ*Y*U)=Uᴴ*(X*Y)*U := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ (Y*U),right,Matrix.one_mul]

omit [Fintype B] [DecidableEq B] in
/-- Transport a short representative by the physical CNOT, apply the
decoder on the transformed word, and use the specified logical action
on the zero-syndrome column. This gives every safe input column. -/
theorem safe_gate_column (U : Matrix (Space I) (Chip L S T) ℂ)
    (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (hx : Bool × I → S) (hz : Bool × I → T) {r R : ℝ}
    (margin : 2*r<R)
    (dec : Corrects (decoded U pauli) hx hz R) (Glogic : Mat L)
    (encoded : spinGate U * selectCol 0=selectCol 0*Glogic)
    {s : S × T} (safe : Safe hx hz r s) :
    ∃ t : S × T, ∃ z : ℂ, spinGate U*selectCol s=z • (selectCol t*Glogic) := by
  obtain ⟨w,wSyn,wxw,wzw⟩ := safe
  let v := w.flatMap image
  let uPhase := (w.map phase).prod
  have r₀ : 0 ≤ r := (Nat.cast_nonneg _).trans wxw
  have xr : (wx w:ℝ) < R := by linarith
  have zr : (wz w:ℝ) < R := by linarith
  have xv : (wx v:ℝ) < R := by
    have h : (wx v:ℝ) ≤ 2*(wx w:ℝ) := by exact_mod_cast (image_weight w).1
    linarith
  have zv : (wz v:ℝ) < R := by
    have h : (wz v:ℝ) ≤ 2*(wz w:ℝ) := by exact_mod_cast (image_weight w).2
    linarith
  obtain ⟨a,an,wa⟩ := dec w xr zr
  obtain ⟨b,_,vb⟩ := dec v xv zv
  have column (p : Word (Bool × I)) (c : ℂ)
      (h : ∀ (l : L) (j : Chip L S T), wordMatrix (decoded U pauli) p j (l,0) =
        if j=(l,syndrome hx hz p) then c else 0) :
      wordMatrix (decoded U pauli) p*selectCol 0 = c • selectCol (syndrome hx hz p) := by
    ext j l
    simp [Matrix.mul_apply,selectCol,h,mul_ite,Matrix.smul_apply,smul_eq_mul]
  have move : spinGate U*wordMatrix (decoded U pauli) w =
      uPhase • (wordMatrix (decoded U pauli) v*spinGate U) := by
    have spin : G*physicalWord pauli w=uPhase • (physicalWord pauli v*G) := by
      have h := congrArg (fun M : Mat (Space I) => M*G) (image_word w)
      simpa only [Matrix.mul_assoc,gate_sq,Matrix.mul_one,Matrix.smul_mul] using h
    rw [spinGate,change_frame U pauli left right,change_frame U pauli left right,
      frame_product U right,frame_product U right,spin,Matrix.mul_smul,Matrix.smul_mul]
  have eq := congrArg (fun (D : Mat (Chip L S T)) => D*selectCol (L := L) (0:S×T)) move
  dsimp only at eq
  rw [Matrix.mul_assoc, column w a wa,wSyn,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,encoded,
    ← Matrix.mul_assoc (wordMatrix (decoded U pauli) v),column v b vb,Matrix.smul_mul,smul_smul] at eq
  refine ⟨syndrome hx hz v,a⁻¹*(uPhase*b),?_⟩
  have cancel := congrArg (fun (M : Matrix (Chip L S T) L ℂ) => a⁻¹ • M) eq
  simpa only [smul_smul,inv_mul_cancel₀ an,one_smul] using cancel

omit [AddCommGroup S] [AddCommGroup T] in
private theorem gate_column_factor (D : Mat (Chip L S T)) (V : Mat B)
    (Glogic : Mat L) (good : S × T → Prop)
    (columns : ∀ s, good s → ∃ t : S × T, ∃ z : ℂ, D*selectCol s=z • (selectCol t*Glogic)) :
    ∃ W : Mat (Gauge S T B), let F := (1:Mat L) ⊗ₖ safeGauge (B := B) good
      siteTensor D V * F = (Glogic ⊗ₖ W)*F := by
  classical
  have total (s : S × T) : ∃ t : S × T, ∃ z : ℂ,
      good s → D*selectCol s=z • (selectCol t*Glogic) := by
    by_cases h : good s
    · obtain ⟨t,z,hz⟩ := columns s h
      exact ⟨t,z,fun _ => hz⟩
    · exact ⟨s,0,fun hh => (h hh).elim⟩
  choose target amplitude cert using total
  let W : Mat (Gauge S T B) :=
    (fun i j => if i=target j then amplitude j else 0) ⊗ₖ V
  refine ⟨W,?_⟩
  dsimp only
  rw [safe_input_diagonal]
  ext ⟨i,s,b⟩ ⟨j,t,c⟩
  simp only [Matrix.mul_diagonal,siteTensor_apply,Matrix.kronecker_apply,W]
  by_cases h : good t
  · have entry := congrFun (congrFun (cert t h) (i,s)) j
    by_cases same : s=target t
    · simp [Matrix.mul_apply,selectCol,Prod.mk.injEq,ite_mul,mul_ite,ite_and,same] at entry
      simp [h,same,entry,mul_left_comm,mul_assoc,mul_comm]
    · simp [Matrix.mul_apply,selectCol,Prod.mk.injEq,ite_mul,mul_ite,ite_and,same] at entry
      simp [h,same,entry]
  · simp [h]

omit [AddCommGroup S] [AddCommGroup T] in
private theorem siteTensor_unit (D : Mat (Chip L S T)) (V : Mat B)
    (d : gramUnit D) (v : gramUnit V) : gramUnit (siteTensor D V) := by
  have adj : (siteTensor D V)ᴴ=siteTensor Dᴴ Vᴴ := by
    ext ⟨i,s,b⟩ ⟨j,t,c⟩
    simp only [Matrix.conjTranspose_apply,siteTensor_apply,Complex.star_def,map_mul]
  unfold gramUnit at *
  rw [adj,siteTensor,siteTensor,← map_mul,← Matrix.mul_kronecker_mul,d,v,
    Matrix.one_kronecker_one,map_one]

/-- At the actual drive duration the physical CNOT lands on the twisted
logical endpoint on the whole safe band. Its bath factor is the free
propagator of the same reservoir. -/
theorem native_endpoint_safe (U : Matrix (Space I) (Chip L S T) ℂ)
    (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (hx : Bool × I → S) (hz : Bool × I → T) {r R : ℝ} (margin : 2*r<R)
    (dec : Corrects (decoded U pauli) hx hz R) (Glogic : Mat L) (g : gramUnit Glogic)
    (encoded : spinGate U*selectCol 0=selectCol 0*Glogic)
    (good : S × T → Prop) (band : ∀ s, good s → Safe hx hz r s)
    (Hbath : Mat B) (τ : ℝ) (hτ : 0 < τ) :
    let D := siteTensor (Uᴴ*Gibbs.evolution (NativeDrive.control I τ) τ*U) (Gibbs.evolution Hbath τ)
    let Q := 1-((1:Mat L) ⊗ₖ safeGauge (B := B) good)
    (lift L D*CarrierSwap.swap-twist Glogic*lift L D)*(1-lift L Q)=0 := by
  dsimp only
  rw [NativeDrive.native_endpoint τ hτ]
  obtain ⟨W,columns⟩ := gate_column_factor (spinGate U) (Gibbs.evolution Hbath τ) Glogic good
    (fun s hs => safe_gate_column U left right hx hz margin dec Glogic encoded (band s hs))
  exact DecodedSafety.endpoint_safe (siteTensor (spinGate U) (Gibbs.evolution Hbath τ))
    Glogic W _ g columns

/-- The endpoint column lost at the physical gate is at most twice the
square root of the unsafe mass on its actual input carrier. -/
theorem native_endpoint_transport (U : Matrix (Space I) (Chip L S T) ℂ)
    (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (hx : Bool × I → S) (hz : Bool × I → T) {r R : ℝ} (margin : 2*r<R)
    (dec : Corrects (decoded U pauli) hx hz R) (Glogic : Mat L) (g : gramUnit Glogic)
    (encoded : spinGate U*selectCol 0=selectCol 0*Glogic)
    (good : S × T → Prop) (band : ∀ s, good s → Safe hx hz r s)
    (Hbath : Mat B) (bathHerm : Hbathᴴ=Hbath)
    (τ : ℝ) (hτ : 0 < τ) (χ : L × Gauge S T B → ℂ) :
    let D := siteTensor (Uᴴ*Gibbs.evolution (NativeDrive.control I τ) τ*U) (Gibbs.evolution Hbath τ)
    let Q := 1-((1:Mat L) ⊗ₖ safeGauge (B := B) good)
    ‖(lift L D*CarrierSwap.swap-twist Glogic*lift L D)*prep L χ‖ ≤
      2*Real.sqrt (mass (Q *ᵥ χ)) := by
  dsimp only
  have spinUnit : gramUnit (spinGate U) := by
    unfold spinGate gramUnit
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,gate_herm]
    rw [← Matrix.mul_assoc Uᴴ G U,frame_product U right,gate_sq,Matrix.mul_one,left]
  have bathUnit : gramUnit (Gibbs.evolution Hbath τ) :=
    mul_eq_one_comm.mp (Gibbs.evolution_unitary Hbath bathHerm τ)
  have logicalBack : gramUnit Glogicᴴ := by
    unfold gramUnit
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp g
  have unit : gramUnit
      (siteTensor (Uᴴ*Gibbs.evolution (NativeDrive.control I τ) τ*U) (Gibbs.evolution Hbath τ)) := by
    rw [NativeDrive.native_endpoint τ hτ]
    exact siteTensor_unit (spinGate U) _ spinUnit bathUnit
  exact ProtocolSwapBound.endpoint _ _ _ _ χ unit (opnorm_of_gram _ swap_self)
    (opnorm_of_gram _ (twist_unit Glogic g logicalBack))
    (native_endpoint_safe U left right hx hz margin dec Glogic g encoded good band Hbath τ hτ)

end

section Soundness
open MemoryProofs.Barrier MemoryProofs.SyndromeEnergy

variable {I J K L B : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
  [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

/-- The native endpoint displacement uses the same bare check-energy
collar whose mass is controlled on the moving-pulse carrier. -/
theorem sound_endpoint_transport
    (H : Bits (Bool × I) →+ Bits J) (Kz : Bits (Bool × I) →+ Bits K)
    [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
    {κ cut R : ℝ} (κ₀ : 0 < κ) (hx : Sound H κ) (hz : Sound Kz κ) (margin : 2*(cut/κ)<R)
    (U : Matrix (Space I) (Chip L H.range Kz.range) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (dec : Corrects (decoded U pauli) (rangeColumn H) (rangeColumn Kz) R)
    (Glogic : Mat L) (g : gramUnit Glogic) (encoded : spinGate U*selectCol 0=selectCol 0*Glogic)
    (Hbath : Mat B) (bathHerm : Hbathᴴ=Hbath)
    (τ : ℝ) (hτ : 0 < τ) (χ : L × Gauge H.range Kz.range B → ℂ) :
    let D := siteTensor (Uᴴ*Gibbs.evolution (NativeDrive.control I τ) τ*U) (Gibbs.evolution Hbath τ)
    let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag
      (fun i : Gauge H.range Kz.range B => if cut ≤ penaltyEnergy H Kz i.1 then 1 else 0)
    ‖(lift L D*CarrierSwap.swap-twist Glogic*lift L D)*prep L χ‖ ≤
      2*Real.sqrt (mass (Q *ᵥ χ)) := by
  classical
  let good := fun s => penaltyEnergy H Kz s < cut
  let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag
    (fun i : Gauge H.range Kz.range B => if cut ≤ penaltyEnergy H Kz i.1 then 1 else 0)
  have collar : 1-((1:Mat L) ⊗ₖ safeGauge (B := B) good)=Q := by
    rw [safe_input_diagonal]
    ext ⟨i,s,b⟩ ⟨j,t,c⟩
    by_cases same : i=j <;> by_cases gauge : (s,b)=(t,c) <;>
      by_cases en : cut≤penaltyEnergy H Kz t <;>
      simp [Q,good,Matrix.one_apply,Matrix.diagonal_apply,Diagonal.realDiag,
        Matrix.kronecker_apply,same,gauge,en,not_lt.mpr,lt_of_not_ge]
  have h := native_endpoint_transport U left right (rangeColumn H) (rangeColumn Kz) margin dec
    Glogic g encoded good (fun _ hs => low_energy_safe H Kz κ₀ hx hz hs) Hbath bathHerm τ hτ χ
  dsimp only at h ⊢
  rw [collar] at h
  exact h

end Soundness
end MemoryProofs.DecodedCNOT

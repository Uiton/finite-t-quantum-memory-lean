import MemoryProofs.NativeCNOTSupport
import MemoryProofs.PacketEnergyClosure
import MemoryProofs.PacketOrbitReturn
import MemoryProofs.CSSResonantCoordinates

namespace MemoryProofs.PacketRectangularPulse
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.PhysicalCNOT
open MemoryProofs.DrivenContour
open MemoryProofs.NativeCNOTSupport (chart spread spread_card pulse_support)
open MemoryProofs.NativeSpinRates (incidentChecks siteChecks incident_count)
open MemoryProofs.PacketSupport MemoryProofs.SwapTransport
open MemoryProofs.PacketOrbitReturn (born)
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {I C J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype C] [DecidableEq C]
local notation "PChip" => Space I
local notation "Patch" => Finset (Bool × I)

variable {N : Type*} [Fintype N] [DecidableEq N]

def decode (V : Matrix PChip N ℂ) (A : Mat PChip) : Mat N := Vᴴ*A*V

def encode (V : Matrix PChip N ℂ) (A : Mat N) : Mat PChip := V*A*Vᴴ

private def frame (V : Matrix PChip N ℂ) (left : Vᴴ*V=1) (right : V*Vᴴ=1) :
    Mat PChip →ₐ[ℂ] Mat N where
  toFun := decode V
  map_one' := by simp [decode,left]
  map_zero' := by simp [decode]
  map_add' A B := by simp [decode,Matrix.mul_add,Matrix.add_mul]
  map_mul' A B := by
    simp only [decode,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ,right,Matrix.one_mul]
  commutes' a := by
    simp only [decode,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,left]

private theorem decode_norm (V : Matrix PChip N ℂ) (left : Vᴴ*V=1) (right : V*Vᴴ=1)
    (A : Mat PChip) : ‖decode V A‖=‖A‖ := by
  have v : ‖V‖≤1 := CarrierSwap.opnorm_of_gram V left
  have u : ‖Vᴴ‖≤1 := CarrierSwap.opnorm_of_gram Vᴴ (by rwa [Matrix.conjTranspose_conjTranspose])
  apply le_antisymm
  · unfold decode
    calc
      _ ≤ ‖Vᴴ*A‖*‖V‖ := Matrix.l2_opNorm_mul (Vᴴ*A) V
      _ ≤ ‖Vᴴ*A‖ := mul_le_of_le_one_right (norm_nonneg _) v
      _ ≤ ‖Vᴴ‖*‖A‖ := Matrix.l2_opNorm_mul Vᴴ A
      _ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg _) u
  · have eq : (V*decode V A)*Vᴴ=A := by
      unfold decode
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ, right, Matrix.one_mul, Matrix.mul_one]
    calc
      ‖A‖ = ‖(V*decode V A)*Vᴴ‖ := congrArg (fun X : Mat PChip => ‖X‖) eq.symm
      _ ≤ ‖V*decode V A‖*‖Vᴴ‖ := Matrix.l2_opNorm_mul (V*decode V A) Vᴴ
      _ ≤ ‖V*decode V A‖ := mul_le_of_le_one_right (norm_nonneg _) u
      _ ≤ ‖V‖*‖decode V A‖ := Matrix.l2_opNorm_mul V (decode V A)
      _ ≤ ‖decode V A‖ := mul_le_of_le_one_left (norm_nonneg _) v

/-- The exact bare driven CNOT has a local exponential-moment estimate in
the interaction picture. The bound retains the physical check and field
terms while their supports spread through the pair drive. -/
theorem moving_energy_moment (V : Matrix PChip N ℂ) (unitV : Vᴴ*V=1) (ontoV : V*Vᴴ=1)
    (e : C → N → ℝ) (checkPatch : C → Patch)
    (checks : ∀ c, chart I (encode V (Diagonal.realDiag (e c))) ∈ algebra CNOT.Bit (checkPatch c))
    (low : ∀ c i, 0 ≤ e c i) (high : ∀ c i, e c i ≤ 1)
    (A : J → Mat PChip) (patch : J → Patch) (width : J → ℕ) (b₀ : ℕ)
    (inc : ∀ x, (siteChecks checkPatch x).card ≤ b₀)
    (support : ∀ j, chart I (A j) ∈ algebra CNOT.Bit (patch j))
    (size : ∀ j, (patch j).card ≤ width j) (herm : ∀ j, (A j)ᴴ=A j)
    (τ t θ μ : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (small : ∀ j, θ*(b₀*(2*width j):ℕ) ≤ 1)
    (budget : ∑ j, ((2*width j:ℕ):ℝ)*‖A j‖ ≤ μ)
    (ψ : EuclideanSpace ℂ N) :
    let G := NativeDrive.control I τ
    let U := evolution (G+∑ j, A j) t
    let R := decode V ((evolution G t)ᴴ*U)
    let E := ∑ c, e c
    (∑ i, born R ψ i*Real.exp (θ*E i)) ≤
      Real.exp (3*θ*b₀*μ*t)*(∑ i, ‖ψ i‖^2*Real.exp (θ*E i)) := by
  intro G U R E
  let hG : Gᴴ=G := NativeDrive.control_herm τ
  let H := G+∑ j, A j
  let hH : Hᴴ=H := by simp [H,Matrix.conjTranspose_add,Matrix.conjTranspose_sum,herm,hG]
  let path := moving H G hH hG
  let W s := decode V (path.u s)
  let rot s j := pull (evolution G s) (A j)
  let D s j := decode V (rot s j)
  let f := frame V unitV ontoV
  have vu : V*Vᴴ=1 := ontoV
  have step s : (W s)ᴴ*W s=1 := by
    have u : (path.u s)ᴴ*path.u s=1 := by rw [← path.adjoint,mul_eq_one_comm.mp (path.inverse s)]
    simp only [W,decode,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ,vu,Matrix.one_mul,← Matrix.mul_assoc (path.u s)ᴴ,u,Matrix.one_mul,unitV]
  have adj (s : ℝ) (j : J) : (D s j)ᴴ=D s j := by
    simp [D,rot,decode,pull,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,herm]
  have norm (s : ℝ) (j : J) : ‖D s j‖=‖A j‖ := by
    have w : evolution G s*(evolution G s)ᴴ=1 := evolution_unitary G hG s
    change ‖decode V (rot s j)‖=‖A j‖
    rw [decode_norm V unitV ontoV]
    have adju : ((evolution G s)ᴴ)ᴴ*(evolution G s)ᴴ=1 := by
      rw [Matrix.conjTranspose_conjTranspose,w]
    change ‖(evolution G s)ᴴ*A j*evolution G s‖=‖A j‖
    exact (Sylvester.right_norm w _).trans (Sylvester.left_norm adju _)
  have loc (s : ℝ) (j : J) : ContourSpinCost.Local E (b₀*((2*width j:ℕ):ℝ)) (D s j) := by
    let region := spread (patch j)
    have localD : chart I (rot s j) ∈ algebra CNOT.Bit region :=
      pulse_support (patch j) (A j) τ s (support j)
    apply ContourSpinCost.local_of_checks e (D s j) (incidentChecks checkPatch region) low high
    · intro c hc
      have dis : Disjoint (checkPatch c) region := by
        rw [Finset.disjoint_left]
        intro i hic hir
        exact hc (Finset.mem_biUnion.mpr ⟨i,hir,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hic⟩⟩)
      have hc' := disjoint_comm dis (checks c) localD
      have comm : Commute (encode V (Diagonal.realDiag (e c))) (rot s j) := by
        apply (chart I).injective
        simpa only [map_mul] using hc'.eq
      have eq : f (encode V (Diagonal.realDiag (e c)))=Diagonal.realDiag (e c) := by
        change decode V (encode V (Diagonal.realDiag (e c)))=Diagonal.realDiag (e c)
        unfold encode decode
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, unitV, Matrix.one_mul, Matrix.mul_one]
      change Commute (Diagonal.realDiag (e c)) (f (rot s j))
      rw [← eq]
      exact comm.map f
    · have h := incident_count checkPatch region b₀ inc
      have bound := h.trans (Nat.mul_le_mul_right _ ((spread_card (patch j)).trans (Nat.mul_le_mul_left 2 (size j))))
      rw [mul_comm]
      exact_mod_cast bound
  have gen (s : ℝ) : (PacketTilt.generator (D s))*W s=Vᴴ*(path.gen s*path.u s)*V := by
    have gg : path.gen s=(-Complex.I) • ∑ j, rot s j := by
      change (evolution G s)ᴴ*((Chip.negI • H)-(Chip.negI • G))*evolution G s=_
      rw [← smul_sub,show H-G=∑ j, A j by unfold H; abel,Matrix.mul_smul,Matrix.smul_mul]
      simp only [rot,pull,Matrix.mul_sum,Matrix.sum_mul,Chip.negI]
    rw [gg]
    unfold PacketTilt.generator D W decode
    rw [← Matrix.sum_mul,← Matrix.mul_sum]
    simp only [rot,pull,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,← Matrix.mul_assoc V Vᴴ,vu,Matrix.one_mul]
  let F := (f.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have equation (s : ℝ) : HasDerivWithinAt W (PacketTilt.generator (D s)*W s) (Set.Ici s) s := by
    rw [gen]
    exact (F.hasFDerivAt.comp_hasDerivAt s (path.forward s)).hasDerivWithinAt
  have cont : Continuous W :=
    F.continuous.comp (continuous_iff_continuousAt.mpr (fun t => (path.forward t).continuousAt))
  have zero : W 0=1 := by simp [W,decode,path.start,unitV]
  have out := PacketTilt.moment E D (fun j => ((2*width j:ℕ):ℝ)) W ψ
    (a := 0) (b := t) (b₀ := b₀) (m := μ) ht hθ (Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) (fun j => by
      simpa only [Nat.cast_mul] using small j) step cont.continuousOn (fun s _ => equation s)
    (fun s _ => adj s) (fun s _ => loc s) (fun s _ => by simpa only [norm s] using budget)
  rw [zero,sub_zero,Matrix.mul_one] at out
  rw [map_mul,ContinuousLinearMap.mul_apply,PacketTilt.spectral_moment,PacketTilt.spectral_moment] at out
  rw [show W t=R from rfl] at out
  simpa only [born,mul_comm] using out

/-- A pure input supported below the entrance energy has an exact
high-band probability bound throughout the interaction-picture pulse.
The input need only be subnormalized. -/
theorem moving_band_tail (V : Matrix PChip N ℂ) (unitV : Vᴴ*V=1) (ontoV : V*Vᴴ=1)
    (e : C → N → ℝ) (checkPatch : C → Patch)
    (checks : ∀ c, chart I (encode V (Diagonal.realDiag (e c))) ∈ algebra CNOT.Bit (checkPatch c))
    (low : ∀ c i, 0 ≤ e c i) (high : ∀ c i, e c i ≤ 1)
    (A : J → Mat PChip) (patch : J → Patch) (width : J → ℕ) (b₀ : ℕ)
    (inc : ∀ x, (siteChecks checkPatch x).card ≤ b₀)
    (support : ∀ j, chart I (A j) ∈ algebra CNOT.Bit (patch j))
    (size : ∀ j, (patch j).card ≤ width j) (herm : ∀ j, (A j)ᴴ=A j)
    (τ t θ μ entry cut : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (small : ∀ j, θ*(b₀*(2*width j):ℕ) ≤ 1)
    (budget : ∑ j, ((2*width j:ℕ):ℝ)*‖A j‖ ≤ μ)
    (ψ : EuclideanSpace ℂ N) (input : ∀ i, entry < (∑ c, e c i) → ψ i=0) :
    let G := NativeDrive.control I τ
    let R := decode V ((evolution G t)ᴴ*evolution (G+∑ j, A j) t)
    let E := ∑ c, e c
    Thermal.expect (push R (PacketOrbitReturn.pureDensity ψ)) (PacketOrbitReturn.upperBand E cut) ≤
      Real.exp (θ*(entry+3*b₀*μ*t-cut))*‖ψ‖^2 := by
  intro G R E
  have initial (i : N) : ‖ψ i‖^2*Real.exp (θ*E i)≤‖ψ i‖^2*Real.exp (θ*entry) := by
    by_cases h : E i≤entry
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ)) (sq_nonneg _)
    · have off : ψ i=0 := input i (by simpa only [Finset.sum_apply,E] using lt_of_not_ge h)
      simp [off]
  have sum := Finset.sum_le_sum (s := (univ : Finset N)) (fun i _ => initial i)
  rw [← Finset.sum_mul,← PiLp.norm_sq_eq_of_L2 (fun _ : N => ℂ) ψ] at sum
  have moving := moving_energy_moment V unitV ontoV e checkPatch checks low high A patch width b₀
    inc support size herm τ t θ μ ht hθ small budget ψ
  dsimp only at moving
  have moment := moving.trans (mul_le_mul_of_nonneg_left sum (Real.exp_pos _).le)
  rw [PacketOrbitReturn.born_upper_band]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (θ*cut))
  refine (MemoryProofs.ResonantPackets.spectral_tail (born R ψ) E
    (PacketOrbitReturn.born_nonneg R ψ) hθ cut).trans (moment.trans_eq ?_)
  have eq : 3*θ*b₀*μ*t+θ*entry=θ*(entry+3*b₀*μ*t-cut)+θ*cut := by ring
  calc
    _ = (Real.exp (3*θ*b₀*μ*t)*Real.exp (θ*entry))*‖ψ‖^2 := by ring
    _ = _ := by rw [← Real.exp_add,eq,Real.exp_add]; ring
/-- The factor-two imaginary-time CNOT bound in the same rectangular
decoder used for the exact rotating pulse. -/
theorem ideal_gate_tilt {K : Type*} [Fintype K] (rows : K → Seed I)
    (css : ∀ i j, Orth (rows i) (rows j))
    (V : Matrix PChip N ℂ) (left : Vᴴ*V=1) (right : V*Vᴴ=1)
    (e : N → ℝ) (basis : decode V (energyMatrix rows)=Diagonal.realDiag e)
    (θ : ℝ) (hθ : 0≤θ) :
    ‖SpinWords.heat e (-(θ/2))*decode V (G (I := I))*SpinWords.heat e θ‖≤1 := by
  let F := frame V left right
  let A := energyMatrix rows
  have eval (D : Mat PChip) : F D=decode V D := rfl
  have thermal (a : ℝ) : F (NormedSpace.exp ℂ ((a:ℂ) • A))=SpinWords.heat e (-a) := by
    rw [NormedSpace.map_exp ℂ F F.toLinearMap.continuous_of_finiteDimensional,map_smul,eval,basis]
    rw [Diagonal.exp_realDiag]
    simp only [SpinWords.heat,neg_neg]
  have h := native_imaginary_time rows css (β := θ/2) (by positivity)
  rw [show -2*(θ/2) = -θ by ring] at h
  have hh : ‖F (NormedSpace.exp ℂ (((θ/2:ℝ):ℂ) • A)*G*
      NormedSpace.exp ℂ (((-θ:ℝ):ℂ) • A))‖≤1 := by
    rw [eval,decode_norm V left right]
    exact h
  rw [map_mul,map_mul,thermal (θ/2),thermal (-θ),neg_neg,eval] at hh
  exact hh
end
end MemoryProofs.PacketRectangularPulse

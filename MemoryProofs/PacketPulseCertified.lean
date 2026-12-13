import MemoryProofs.PacketRectangularPulse
import MemoryProofs.PacketCarrierBand
import MemoryProofs.PacketBareSwap
import MemoryProofs.PacketGateEnergy

namespace MemoryProofs.PacketPulseCertified
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.PhysicalCNOT
open MemoryProofs.CarrierSwap MemoryProofs.DecodedHold MemoryProofs.SafeSwap
open MemoryProofs.PacketRectangularPulse MemoryProofs.PacketBareSwap MemoryProofs.PacketCarrierBand
open MemoryProofs.NativeCNOTSupport (chart spread)
open MemoryProofs.NativeSpinRates (siteChecks)
open MemoryProofs.PacketSupport
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {I L S T B C J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  [Fintype B] [DecidableEq B] [AddCommGroup S] [AddCommGroup T]
local notation "N" => Chip L S T
local notation "P" => (L × (L × Gauge S T B))
local notation "Patch" => Finset (Bool × I)

/-- The actual bare pulse intertwines the decoded swap with its intended
logical CNOT, using only the physical local tilted-energy bound on its
moving trajectory and the orientation of the ideal transversal gate. -/
theorem bare_swap_from_energy (V : Matrix (Space I) N ℂ)
    (unit : Vᴴ*V=1) (onto : V*Vᴴ=1)
    (hx : Bool × I → S) (hz : Bool × I → T) (r R : ℝ)
    (dec : Corrects (CSSFrame.decoded V DecodedCNOT.pauli) hx hz R)
    (base : L) (E : S × T → ℝ) (entry cut : ℝ)
    (safe : ∀ s, E s≤cut → Safe hx hz r s) (endMargin : 2*r<R)
    (G : Mat L) (g : gramUnit G)
    (encoded : DecodedCNOT.spinGate V * CSSFrame.selectCol 0=CSSFrame.selectCol 0*G)
    (e : C → N → ℝ) (checkPatch : C → Patch)
    (checks : ∀ c, chart I (encode V (Diagonal.realDiag (e c))) ∈ algebra CNOT.Bit (checkPatch c))
    (energies : (∑ c, e c) = fun i : N => E i.2)
    (low : ∀ c i, 0≤e c i) (high : ∀ c i, e c i≤1)
    (A : J → Mat (Space I)) (patch : J → Patch) (width : J → ℕ) (b₀ : ℕ)
    (inc : ∀ x, (siteChecks checkPatch x).card≤b₀)
    (supp : ∀ j, chart I (A j) ∈ algebra CNOT.Bit (patch j))
    (size : ∀ j, (patch j).card≤width j) (herm : ∀ j, (A j)ᴴ=A j)
    (small : ∀ j, r+((spread (patch j)).card:ℝ)<R)
    (τ θ μ : ℝ) (ht : 0<τ) (hθ : 0≤θ)
    (tilt : ∀ j, θ*(b₀*(2*width j):ℕ)≤1)
    (budget : ∑ j, ((2*width j:ℕ):ℝ)*‖A j‖≤μ)
    (X : Matrix P L ℂ) (normX : ‖X‖≤1)
    (bandX : ∀ i j, entry<E i.2.2.1 → X i j=0) :
    let D := pulseFrame (B := B) V unit onto (evolution (NativeDrive.control I τ+∑ j, A j) τ)
    let leak := Real.sqrt (Real.exp (θ*(entry+3*b₀*μ*τ-cut)))
    ‖(lift L D*CarrierSwap.swap-twist G*lift L D)*X‖ ≤
      2*(∑ j, ‖A j‖)*leak*τ+2*leak := by
  intro D leak
  refine moving_and_endpoint V unit onto hx hz r R dec base (fun s => E s≤cut) safe G g
    encoded A patch herm supp small endMargin τ leak ht X ?_
  intro s hs
  let K := NativeDrive.control I τ
  let Y := (evolution K s)ᴴ*evolution (K+∑ j, A j) s
  let W := lift L (siteTensor (decode V Y) (1:Mat B))
  have mask : (1:Mat P)-lift L ((1:Mat L) ⊗ₖ safeGauge (B := B) (fun s => E s≤cut)) =
      PacketOrbitReturn.upperBand (fun i : P => E i.2.2.1) cut := by
    classical
    rw [safe_input_diagonal]
    ext ⟨a,i,z,b⟩ ⟨a',j,t,c⟩
    by_cases ha : a=a' <;> by_cases hj : (i,z,b)=(j,t,c) <;> by_cases hc : E t≤cut <;>
      simp [lift,Matrix.one_apply,Matrix.kronecker_apply,Matrix.diagonal_apply,PacketOrbitReturn.upperBand,
        Diagonal.realDiag,ha,hj,hc,not_lt_of_ge,lt_of_not_ge]
  change ‖((1:Mat P)-lift L ((1:Mat L) ⊗ₖ safeGauge (B := B) (fun s => E s≤cut)))*(W*X)‖≤leak
  rw [mask]
  have hμ : 0≤μ := (sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg (A j)))).trans budget
  have push_time : Real.exp (θ*(entry+3*b₀*μ*s-cut))≤Real.exp (θ*(entry+3*b₀*μ*τ-cut)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hθ
    have h := mul_le_mul_of_nonneg_left hs.2 (by positivity : 0≤3*(b₀:ℝ)*μ)
    linarith
  apply (band_amplitude (decode V Y) X E entry cut _ (Real.exp_pos _).le normX bandX ?_).trans
    (Real.sqrt_le_sqrt push_time)
  intro ψ hψ
  have supportψ : ∀ i, entry < (∑ c, e c i) → ψ i=0 := by
    intro i hi
    apply hψ i
    have eq := congrFun energies i
    rw [Finset.sum_apply] at eq
    exact eq ▸ hi
  have bound := moving_band_tail V unit onto e checkPatch checks low high A patch width b₀
    inc supp size herm τ s θ μ entry cut hs.1 hθ tilt budget ψ supportψ
  dsimp only at bound
  rwa [energies] at bound

omit [AddCommGroup S] [AddCommGroup T] in
/-- The post-gate high-band population in the same decoder coordinates
as the logical displacement. A subnormalized spin slice is allowed. -/
theorem bare_endpoint_from_energy {K : Type*} [Fintype K] (rows : K → Seed I)
    (css : ∀ i j, Orth (rows i) (rows j))
    (V : Matrix (Space I) N ℂ) (unit : Vᴴ*V=1) (onto : V*Vᴴ=1)
    (E : S × T → ℝ) (entry cut : ℝ)
    (diag : decode V (energyMatrix rows)=Diagonal.realDiag (fun i : N => E i.2))
    (e : C → N → ℝ) (checkPatch : C → Patch)
    (checks : ∀ c, chart I (encode V (Diagonal.realDiag (e c))) ∈ algebra CNOT.Bit (checkPatch c))
    (energies : (∑ c, e c) = fun i : N => E i.2)
    (low : ∀ c i, 0≤e c i) (high : ∀ c i, e c i≤1)
    (A : J → Mat (Space I)) (patch : J → Patch) (width : J → ℕ) (b₀ : ℕ)
    (inc : ∀ x, (siteChecks checkPatch x).card≤b₀)
    (supp : ∀ j, chart I (A j) ∈ algebra CNOT.Bit (patch j))
    (size : ∀ j, (patch j).card≤width j) (herm : ∀ j, (A j)ᴴ=A j)
    (τ θ μ : ℝ) (ht : 0<τ) (hθ : 0≤θ)
    (tilt : ∀ j, (2*θ)*(b₀*(2*width j):ℕ)≤1)
    (budget : ∑ j, ((2*width j:ℕ):ℝ)*‖A j‖≤μ)
    (ψ : EuclideanSpace ℂ N) (input : ∀ i, entry<E i.2 → ψ i=0) :
    let W := decode V (evolution (NativeDrive.control I τ+∑ j, A j) τ)
    Thermal.expect (push W (PacketOrbitReturn.pureDensity ψ))
      (PacketOrbitReturn.upperBand (fun i : N => E i.2) cut) ≤
      Real.exp (θ*(2*entry+6*b₀*μ*τ-cut))*‖ψ‖^2 := by
  intro W
  let D := NativeDrive.control I τ
  let U := evolution (D+∑ j, A j) τ
  let R := decode V ((evolution D τ)ᴴ*U)
  let K := decode V (G (I := I))
  let η := fun i : N => E i.2
  have factor : K*R=W := by
    have idGate : evolution D τ=G (I := I) := NativeDrive.native_endpoint τ ht
    have u := evolution_unitary D (NativeDrive.control_herm τ) τ
    change (Vᴴ*PhysicalCNOT.G*V)*(Vᴴ*((evolution D τ)ᴴ*U)*V)=Vᴴ*U*V
    rw [← idGate]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ,onto,Matrix.one_mul,← Matrix.mul_assoc (evolution D τ),u,Matrix.one_mul]
  have hi := PacketRectangularPulse.ideal_gate_tilt rows css V unit onto η diag θ hθ
  have gate := PacketGateEnergy.moment_from_tilt K R η ψ θ hi
  rw [factor] at gate
  have moving := moving_energy_moment V unit onto e checkPatch checks low high A patch width b₀ inc
    supp size herm τ τ (2*θ) μ ht.le (by positivity) tilt budget ψ
  dsimp only at moving
  rw [energies] at moving
  have start (i : N) : ‖ψ i‖^2*Real.exp ((2*θ)*η i) ≤ ‖ψ i‖^2*Real.exp ((2*θ)*entry) := by
    by_cases h : η i≤entry
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity)))
        (sq_nonneg _)
    · simp [input i (lt_of_not_ge h)]
  have hs := sum_le_sum (s := (univ : Finset N)) (fun i _ => start i)
  rw [← sum_mul,← PiLp.norm_sq_eq_of_L2 (fun _ : N => ℂ) ψ] at hs
  have moment := gate.trans (moving.trans (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le))
  rw [PacketOrbitReturn.born_upper_band]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (θ*cut))
  refine (MemoryProofs.ResonantPackets.spectral_tail (PacketOrbitReturn.born W ψ) η
    (PacketOrbitReturn.born_nonneg W ψ) hθ cut).trans (moment.trans_eq ?_)
  have eq : 3*(2*θ)*b₀*μ*τ+(2*θ)*entry=θ*(2*entry+6*b₀*μ*τ-cut)+θ*cut := by ring
  calc
    _ = (Real.exp (3*(2*θ)*b₀*μ*τ)*Real.exp ((2*θ)*entry))*‖ψ‖^2 := by ring
    _ = _ := by rw [← Real.exp_add,eq,Real.exp_add]; ring
end
end MemoryProofs.PacketPulseCertified

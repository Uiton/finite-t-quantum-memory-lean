import MemoryProofs.PacketProtocolSubdivision
import MemoryProofs.ConeMeasurements

namespace MemoryProofs.PacketOrbitReturn
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketSupport
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolPath MemoryProofs.PacketHamiltonianVolterra
open MemoryProofs.PacketProtocolSubdivision
open scoped Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 3800000

variable {I : Type*} [Fintype I] [DecidableEq I]

def born (W : Mat I) (ψ : EuclideanSpace ℂ I) (i : I) : ℝ :=
  ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) W ψ) i‖^2

theorem born_nonneg (W : Mat I) (ψ : EuclideanSpace ℂ I) (i : I) : 0 ≤ born W ψ i :=
  sq_nonneg _

theorem born_mass (W : Mat I) (ψ : EuclideanSpace ℂ I) (unit : Wᴴ*W=1) (normψ : ‖ψ‖=1) :
    ∑ i, born W ψ i=1 := by
  have e := PiLp.norm_sq_eq_of_L2 (fun _ : I => ℂ) ψ
  rw [normψ,one_pow] at e
  exact (CarrierSwap.mass_unit W unit (fun i => ψ i)).trans e.symm

def pureDensity (ψ : EuclideanSpace ℂ I) : Mat I := vecMulVec (fun i => ψ i) (fun i => conj (ψ i))

def upperBand (e : I → ℝ) (cut : ℝ) : Mat I := Diagonal.realDiag fun i => if cut < e i then 1 else 0

theorem push_pureDensity (W : Mat I) (ψ : EuclideanSpace ℂ I) : push W (pureDensity ψ) = pureDensity (Matrix.toEuclideanCLM (𝕜 := ℂ) W ψ) := by
  unfold push pureDensity
  have left (x y : I → ℂ) : W*vecMulVec x y=vecMulVec (W *ᵥ x) y := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.mulVec,Matrix.vecMulVec_apply,dotProduct,
      Finset.sum_mul,mul_assoc]
  have right (x y : I → ℂ) : vecMulVec x y*Wᴴ=vecMulVec x (y ᵥ* Wᴴ) := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.vecMul,Matrix.vecMulVec_apply,dotProduct,
      Finset.mul_sum,mul_assoc]
  rw [left,right]
  have hc : (fun i => conj (ψ i)) ᵥ* Wᴴ = fun i => conj ((W *ᵥ fun i => ψ i) i) := by
    funext i
    simp [Matrix.vecMul,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Complex.star_def,mul_comm]
  exact congrArg (vecMulVec (W *ᵥ fun i => ψ i)) hc

/-- The spectral probability furnished by the moment argument is the trace
of the actual evolved pure joint state against the high-energy projector. -/
theorem born_upper_band (W : Mat I) (ψ : EuclideanSpace ℂ I) (e : I → ℝ) (cut : ℝ) :
    Thermal.expect (push W (pureDensity ψ)) (upperBand e cut) =
      ∑ i, if cut < e i then born W ψ i else 0 := by
  rw [push_pureDensity]
  simp only [Thermal.expect,upperBand,Diagonal.realDiag,Matrix.mul_diagonal,Matrix.trace,
    Matrix.diag,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : cut < e i
  · simp [h,pureDensity,Matrix.vecMulVec,born,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow]
  · simp [h]

variable {J X R Y C G : Type*} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R] [Fintype Y] [Fintype C] [DecidableEq C]
  [Fintype G] [Nonempty G] {K : G → Type*} [∀ g, Fintype (K g)]

/-- Evaluate the colored concentration estimate on the actual mesh output
and the spectral Markov bound on the actual original packet output. -/
theorem packet_return (H : J → Op X R) (packets : Mesh J) (n : ℕ)
    (onsite : X → Op X R) (extra : Y → Op X R)
    (patch : J → Finset X) (extraPatch : Y → Finset X) (checkPatch : C → Finset X)
    (e : C → (X → R) → ℝ) (V : Op X R) (ψ : EuclideanSpace ℂ (X → R)) (normψ : ‖ψ‖=1)
    (p q d N seedCap b₀ : ℕ) {θ T h μ m δ ε κ : ℝ}
    (times : ∀ l ∈ packets, 0 ≤ l.1) (meshWidth : ∀ l ∈ packets, l.1/(n+1:ℝ) ≤ δ)
    (blockCap : ∀ l ∈ packets, l.2.length ≤ p)
    (partition : ∀ l ∈ packets, distinctBlocks l.2)
    (dis : ∀ l ∈ packets, ∀ b ∈ l.2, (↑b : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (suffixTime : 2*(p:ℝ)*duration packets ≤ T) (suffixSize : p*(packets.length*(n+1)+1) ≤ N)
    (hθ : 0 < θ) (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
    (unitV : Vᴴ*V=1) (herm : ∀ j, (H j)ᴴ=H j) (support : ∀ j, H j ∈ algebra R (patch j))
    (hx : ∀ x, (onsite x)ᴴ=onsite x) (hy : ∀ y, (extra y)ᴴ=extra y)
    (size : ∀ j, (patch j).card ≤ q)
    (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d)
    (nonempty : ∀ j, (patch j).Nonempty) (strength : ∀ j, ‖H j‖ ≤ h)
    (localX : ∀ x, onsite x ∈ algebra R {x})
    (localY : ∀ y, extra y ∈ algebra R (extraPatch y))
    (seedSize : ∀ z, (rawSeed patch p extraPatch z).card ≤ seedCap)
    (physSize : (Fintype.card X:ℝ) ≤ m) (he : 0 ≤ ε)
    (disorder : ∀ x, ‖onsite x‖ ≤ ε) (rest : ∑ y, ‖extra y‖ ≤ m*κ)
    (decay : ((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ) < 1)
    (checks : ∀ c, V*Diagonal.realDiag (e c)*Vᴴ ∈ algebra R (checkPatch c))
    (low : ∀ c i, 0 ≤ e c i) (high : ∀ c i, e c i ≤ 1)
    (checkInc : ∀ x, (NativeSpinRates.siteChecks checkPatch x).card ≤ b₀)
    (small : θ*(b₀*(seedCap*(1+(2*d)*q)^N : ℕ)) ≤ 1)
    (hit : (c : G) → K c → (X → R) → Bool) (a : (c : G) → K c → ℝ)
    (apos : ∀ c j, 0 ≤ a c j)
    (energy : ∀ i, (∑ c, e c i)=∑ g, ∑ j, a g j*PacketConcentration.bit (hit g j i))
    (indep : PacketConcentration.WithinColor (born (Vᴴ*meshProduct H (packetMesh n packets)*V) ψ) hit)
    (M : ℕ) (center loss spread cut : ℝ)
    (mean : (∑ g, ∑ j, a g j * PacketConcentration.avg
      (born (Vᴴ*meshProduct H (packetMesh n packets)*V) ψ)
      (fun i => PacketConcentration.bit (hit g j i))) ≤ center*M)
    (width : (Fintype.card G:ℝ)*(∑ g, ∑ j, (a g j)^2)/8 ≤ spread*M)
    (cost : let c := T*(seedCap*(2*d) : ℕ)*(2*h)*Real.exp ((2*h)*(q*(2*d) : ℕ)*T*Real.exp μ)*Real.exp μ
            let raw := m*((2*p*(q*d*h)*(d*h))*δ+ε+κ)
            let budget := seedCap*(1+2*c)*(1-((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ))⁻¹*raw
            3*b₀*budget*duration packets ≤ loss*M)
    (margin : center+loss+θ*spread < cut) :
    let U := propagate (physicalSchedule (physicalPhase H ((∑ x, onsite x)+(∑ y, extra y))) packets)
    let T₀ := duration packets
    let Wreal := Vᴴ*U T₀*V
    let E := ∑ c, e c
    let rate := θ*(cut-center-loss-θ*spread)
    0 < rate ∧
      Thermal.expect (push Wreal (pureDensity ψ)) (upperBand E (cut*M)) ≤ Real.exp (-rate*M) := by
  dsimp only
  let S := packetMesh n packets
  let Z := meshProduct H S
  let Wmesh := Vᴴ*Z*V
  let U := propagate (physicalSchedule (physicalPhase H ((∑ x, onsite x)+(∑ y, extra y))) packets)
  let Wreal := Vᴴ*U (duration packets)*V
  let E := ∑ c, e c
  have tm : ∀ l ∈ S, 0 ≤ l.1 := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := packet_mesh_steps n packets l hl
    exact div_nonneg (times k hk) (by positivity)
  have zUnit : Z*Zᴴ=1 := by
    have h := meshPath_unitary H S herm (duration S)
    rwa [meshPath_terminal H S tm] at h
  have unit : Wmeshᴴ*Wmesh=1 := by
    unfold Wmesh
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ,mul_eq_one_comm.mp unitV,Matrix.one_mul,
      ← Matrix.mul_assoc Zᴴ Z,mul_eq_one_comm.mp zUnit,Matrix.one_mul,unitV]
  have x := (packet_energy_transfer H packets n onsite extra patch extraPatch checkPatch e V ψ
    p q d N seedCap b₀ times meshWidth blockCap partition dis suffixTime suffixSize hθ.le hT hh hμ
    unitV herm support hx hy size inc nonempty strength localX localY seedSize physSize he disorder rest decay
    checks low high checkInc small).2
  have mmesh : (∑ i, Real.exp (θ*E i)*born Wmesh ψ i)=
      PacketConcentration.avg (born Wmesh ψ) (fun i => Real.exp (θ*∑ g, ∑ j, a g j*PacketConcentration.bit (hit g j i))) := by
    unfold PacketConcentration.avg
    apply sum_congr rfl
    intro i _
    have en : E i=∑ g, ∑ j, a g j*PacketConcentration.bit (hit g j i) := by
      simpa only [E,Finset.sum_apply] using energy i
    rw [en,mul_comm]
  have convertExp :
      (∑ i, born Wreal ψ i*Real.exp (θ*E i)) ≤ Real.exp (θ*loss*M) *
        PacketConcentration.avg (born Wmesh ψ) (fun i => Real.exp (θ*∑ g, ∑ j, a g j*PacketConcentration.bit (hit g j i))) := by
    dsimp only at x
    change (∑ i, Real.exp (θ*E i)*born Wreal ψ i) ≤ _ *
      (∑ i, Real.exp (θ*E i)*born Wmesh ψ i) at x
    rw [mmesh] at x
    refine (le_of_eq (sum_congr rfl (fun i _ => mul_comm _ _))).trans (x.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ => mul_nonneg (born_nonneg _ _ _) (Real.exp_pos _).le)
    apply Real.exp_le_exp.mpr
    let c := T*(seedCap*(2*d) : ℕ)*(2*h)*Real.exp ((2*h)*(q*(2*d) : ℕ)*T*Real.exp μ)*Real.exp μ
    let raw := m*((2*p*(q*d*h)*(d*h))*δ+ε+κ)
    let budget := seedCap*(1+2*c)*(1-((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ))⁻¹*raw
    change 3*θ*b₀*budget*duration packets ≤ θ*loss*M
    calc
      _ = θ*(3*b₀*budget*duration packets) := by ring
      _ ≤ θ*(loss*M) := mul_le_mul_of_nonneg_left cost hθ.le
      _ = _ := by ring
  obtain ⟨pos,tail⟩ := PacketConcentration.physical_return (born Wmesh ψ) (born_nonneg _ _)
    (born_mass Wmesh ψ unit normψ) hit indep a apos (born Wreal ψ) E (born_nonneg _ _) M θ center loss spread cut
    hθ margin mean width convertExp
  exact ⟨pos,(born_upper_band Wreal ψ E (cut*M)).trans_le tail⟩


section Mixed
open MemoryProofs.Diagonal

/-- A uniform pure-state return estimate on a band extends to any positive
mixed input supported in it. The input can include reservoir and reference
coordinates, with the band acting as the identity on those coordinates. -/
theorem mixed_band_return (W P Q ρ : Mat I) (pos : ρ.PosSemidef)
    (normalized : ρ.trace.re=1) (support : P*ρ=ρ) (B : ℝ)
    (pure : ∀ ψ : EuclideanSpace ℂ I, ‖ψ‖=1 → P *ᵥ (fun i => ψ i)=(fun i => ψ i) →
      Thermal.expect (push W (pureDensity ψ)) Q ≤ B) :
    Thermal.expect (push W ρ) Q ≤ B := by
  let h := pos.isHermitian
  let V : Mat I := h.eigenvectorUnitary
  let D := realDiag h.eigenvalues
  let v := h.eigenvectorBasis
  have spec : ρ=V*D*Vᴴ := h.spectral_theorem
  have parts : ρ=∑ j, (h.eigenvalues j:ℂ) • pureDensity (v j) := by
    calc
      _ = V*D*Vᴴ := spec
      _ = _ := by
        ext i k
        rw [Matrix.mul_apply]
        simp only [D,realDiag,Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.sum_apply,
          Matrix.smul_apply,smul_eq_mul,pureDensity,Matrix.vecMulVec_apply]
        refine sum_congr rfl (fun j _ => ?_)
        change V i j * (h.eigenvalues j:ℂ)*star (V k j) =
          (h.eigenvalues j:ℂ)*(v j i*conj (v j k))
        rw [show V i j=v j i from rfl,show V k j=v j k from rfl,Complex.star_def]
        ring
  have col (j : I) (nz : h.eigenvalues j ≠ 0) :
      P *ᵥ (fun i => v j i) = (fun i => v j i) := by
    have ev : ρ *ᵥ (fun i => v j i)=(h.eigenvalues j:ℂ) • (fun i => v j i) := h.mulVec_eigenvectorBasis j
    have eq := congrArg (fun A : Mat I => A *ᵥ (fun i => v j i)) support
    change (P*ρ) *ᵥ (fun i => v j i) = ρ *ᵥ (fun i => v j i) at eq
    rw [← Matrix.mulVec_mulVec,ev,Matrix.mulVec_smul] at eq
    have nz' : (h.eigenvalues j:ℂ)≠0 := by exact_mod_cast nz
    funext i
    exact (mul_right_inj' nz').mp (congrFun eq i)
  have mass : (∑ j, h.eigenvalues j)=1 := (CodeWeights.spectrum_sum ρ h).symm.trans normalized
  have eq : Thermal.expect (push W ρ) Q =
      ∑ j, h.eigenvalues j * Thermal.expect (push W (pureDensity (v j))) Q := by
    calc
      _ = Thermal.expect (push W (∑ j, (h.eigenvalues j:ℂ) • pureDensity (v j))) Q :=
        congrArg (fun A => Thermal.expect (push W A) Q) parts
      _ = _ := by
        simp only [Thermal.expect,push,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
          Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum,smul_eq_mul,Complex.re_ofReal_mul]
  rw [eq,← one_mul B,← mass,Finset.sum_mul]
  apply sum_le_sum
  intro j _
  by_cases nz : h.eigenvalues j=0
  · simp [nz]
  · exact mul_le_mul_of_nonneg_left
      (pure (v j) (v.orthonormal.1 j) (col j nz)) (pos.eigenvalues_nonneg j)


/-- A sector-wise estimate extends to coherences across the entrance band
when the pulled-back return projector commutes with the syndrome sectors.
The row factorization can then be checked only for sharp-sector inputs. -/
theorem sharp_sectors_to_band {S : Type*} [Fintype S]
    (W Q P ρ : Mat I) (sectors : S → Mat I)
    (herm : ∀ s, (sectors s)ᴴ=sectors s) (idemp : ∀ s, sectors s*sectors s=sectors s)
    (partition : (∑ s, sectors s)=P) (comm : ∀ s, Commute (sectors s) (pull W Q))
    (pos : ρ.PosSemidef) (normalized : ρ.trace.re=1) (supported : P*ρ=ρ) (B : ℝ)
    (sharp : ∀ s (ψ : EuclideanSpace ℂ I), ‖ψ‖=1 →
      sectors s *ᵥ (fun i => ψ i)=(fun i => ψ i) →
        Thermal.expect (push W (pureDensity ψ)) Q ≤ B) :
    Thermal.expect (push W ρ) Q ≤ B := by
  let A := pull W Q
  let σ (s : S) := sectors s * ρ * sectors s
  let w (s : S) := (σ s).trace.re
  have ps (s : S) : (σ s).PosSemidef := by
    simpa only [σ,herm] using pos.mul_mul_conjTranspose_same (sectors s)
  have w₀ (s : S) : 0 ≤ w s := by
    rw [show w s=(σ s).trace.re from rfl,CodeWeights.spectrum_sum _ (ps s).isHermitian]
    exact sum_nonneg (fun i _ => (ps s).eigenvalues_nonneg i)
  have weighted (s : S) : Thermal.expect (σ s) A ≤ w s*B := by
    rcases (w₀ s).eq_or_lt with z|zp
    · have h := CodeWeights.weighted_trace (σ s) A (ps s)
      change ‖(σ s*A).trace‖≤w s*‖A‖ at h
      rw [← z,zero_mul] at h ⊢
      exact (Complex.re_le_norm _).trans h
    · let η := (((w s)⁻¹:ℝ):ℂ) • σ s
      have etaPos : η.PosSemidef := by
        constructor
        · change ηᴴ=η
          simp [η,Matrix.conjTranspose_smul,Complex.star_def,(ps s).isHermitian.eq]
        · intro v
          unfold η
          rw [Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
          exact mul_nonneg (by exact_mod_cast (inv_nonneg.mpr (w₀ s))) ((ps s).2 v)
      have etaOne : η.trace.re=1 := by
        simp only [η,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
        change (w s)⁻¹*w s=1
        exact inv_mul_cancel₀ zp.ne'
      have etaSupport : sectors s*η=η := by
        unfold η σ
        rw [Matrix.mul_smul,← Matrix.mul_assoc (sectors s),← Matrix.mul_assoc (sectors s),idemp]
      have h := mixed_band_return W (sectors s) Q η etaPos etaOne etaSupport B (sharp s)
      rw [Thermal.transport] at h
      simp only [Thermal.expect,η,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at h
      unfold Thermal.expect
      exact (inv_mul_le_iff₀ zp).mp h
  have cycle (s : S) : Thermal.expect (σ s) A=Thermal.expect (sectors s*ρ) A := by
    unfold Thermal.expect σ
    apply congrArg Complex.re
    rw [Matrix.mul_assoc (sectors s*ρ), (comm s).eq]
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ (sectors s),← Matrix.mul_assoc (sectors s),
      ← Matrix.mul_assoc (sectors s),idemp]
  have normSplit (s : S) : w s=((sectors s)*ρ).trace.re := by
    unfold w σ
    rw [Matrix.trace_mul_comm _ (sectors s),← Matrix.mul_assoc,idemp]
  have weights : ∑ s, w s=1 := by
    simp only [normSplit,← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,partition,supported,normalized]
  have split : Thermal.expect ρ A=∑ s, Thermal.expect (σ s) A := by
    simp_rw [cycle]
    simp only [Thermal.expect,← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,partition,supported]
  rw [Thermal.transport,split]
  exact (sum_le_sum (fun s _ => weighted s)).trans_eq (by rw [← sum_mul,weights,one_mul])


omit [DecidableEq I] in
private theorem pureDensity_psd (ψ : EuclideanSpace ℂ I) : (pureDensity ψ).PosSemidef := by
  let U : Matrix I Unit ℂ := fun i _ => ψ i
  have eq : U*Uᴴ=pureDensity ψ := by
    ext i j
    simp [U,pureDensity,Matrix.vecMulVec_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
  exact eq ▸ Matrix.posSemidef_self_mul_conjTranspose U

omit [DecidableEq I] in
private theorem pureDensity_trace (ψ : EuclideanSpace ℂ I) (normψ : ‖ψ‖=1) :
    (pureDensity ψ).trace.re=1 := by
  have normal := PiLp.norm_sq_eq_of_L2 (fun _ : I => ℂ) ψ
  rw [normψ,one_pow] at normal
  calc
    _ = ∑ i, ‖ψ i‖^2 := by simp [pureDensity,Matrix.vecMulVec_apply,Matrix.trace,Matrix.diag,Complex.re_sum,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,← Complex.ofReal_pow]
    _ = 1 := normal.symm

theorem born_moment_trace (W : Mat I) (ψ : EuclideanSpace ℂ I) (e : I → ℝ) (θ : ℝ) :
    (∑ i, born W ψ i * Real.exp (θ*e i)) =
      Thermal.expect (push W (pureDensity ψ)) (realDiag (fun i => Real.exp (θ*e i))) := by
  rw [push_pureDensity]
  simp only [Thermal.expect,realDiag,Matrix.mul_diagonal,Matrix.trace,Matrix.diag,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp [pureDensity,born,Matrix.vecMulVec_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_exp]

/-- Only the clean mesh exponential observable uses syndrome symmetry.
After extending its moment bound to coherent band states, the transfer
estimate applies to the exact physical evolution, including disorder. -/
theorem sharp_mesh_to_mixed_return {S : Type*} [Fintype S]
    (Wreal Wmesh P ρ : Mat I) (e : I → ℝ) (sectors : S → Mat I)
    (herm : ∀ s, (sectors s)ᴴ=sectors s) (idemp : ∀ s, sectors s*sectors s=sectors s)
    (partition : (∑ s, sectors s)=P)
    (pos : ρ.PosSemidef) (normalized : ρ.trace.re=1) (supported : P*ρ=ρ)
    (M : ℕ) (θ center loss spread cut : ℝ)
    (hθ : 0 < θ) (margin : center+loss+θ*spread < cut)
    (comm : ∀ s, Commute (sectors s) (pull Wmesh (realDiag (fun i => Real.exp (θ*e i)))))
    (sharp : ∀ s (ψ : EuclideanSpace ℂ I), ‖ψ‖=1 →
      sectors s *ᵥ (fun i => ψ i)=(fun i => ψ i) →
      (∑ i, born Wmesh ψ i*Real.exp (θ*e i)) ≤ Real.exp ((θ*center+θ^2*spread)*M))
    (transfer : ∀ ψ : EuclideanSpace ℂ I, ‖ψ‖=1 →
      P *ᵥ (fun i => ψ i)=(fun i => ψ i) →
      (∑ i, born Wreal ψ i*Real.exp (θ*e i)) ≤
        Real.exp (θ*loss*M)*(∑ i, born Wmesh ψ i*Real.exp (θ*e i))) :
    0 < θ*(cut-center-loss-θ*spread) ∧
      Thermal.expect (push Wreal ρ) (upperBand e (cut*M)) ≤ Real.exp (-(θ*(cut-center-loss-θ*spread))*M) := by
  refine ⟨mul_pos hθ (by linarith),mixed_band_return Wreal P _ ρ pos normalized supported _ ?_⟩
  intro ψ hn hp
  have supportPure : P*pureDensity ψ=pureDensity ψ := by
    ext i j
    have eq := congrFun hp i
    unfold pureDensity
    simp only [Matrix.mul_apply,Matrix.vecMulVec_apply,← mul_assoc,← Finset.sum_mul]
    exact congrArg (fun z : ℂ => z*conj (ψ j)) eq
  have mesh := sharp_sectors_to_band Wmesh (realDiag (fun i => Real.exp (θ*e i))) P (pureDensity ψ)
    sectors herm idemp partition comm (pureDensity_psd ψ) (pureDensity_trace ψ hn) supportPure
    (Real.exp ((θ*center+θ^2*spread)*M)) (fun s z hn hs =>
      (born_moment_trace Wmesh z e θ) ▸ sharp s z hn hs)
  rw [← born_moment_trace] at mesh
  have tail := (ResonantPackets.return_tail (born Wreal ψ) e (born_nonneg _ _)
    M θ center loss spread cut _ hθ margin mesh (transfer ψ hn hp)).2
  exact (born_upper_band Wreal ψ e (cut*M)).trans_le tail


variable {S : Type*} [Fintype S]

/-- Whole-packet return for a mixed band-supported input, using sharp
syndrome concentration on the mesh and the verified physical transfer. -/
theorem packet_band_return (H : J → Op X R) (packets : Mesh J) (n : ℕ)
    (onsite : X → Op X R) (extra : Y → Op X R)
    (patch : J → Finset X) (extraPatch : Y → Finset X) (checkPatch : C → Finset X)
    (e : C → (X → R) → ℝ) (V : Op X R) 
    (p q d N seedCap b₀ : ℕ) {θ T h μ m δ ε κ : ℝ}
    (times : ∀ l ∈ packets, 0 ≤ l.1) (meshWidth : ∀ l ∈ packets, l.1/(n+1:ℝ) ≤ δ)
    (blockCap : ∀ l ∈ packets, l.2.length ≤ p)
    (partition : ∀ l ∈ packets, distinctBlocks l.2)
    (dis : ∀ l ∈ packets, ∀ b ∈ l.2, (↑b : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (suffixTime : 2*(p:ℝ)*duration packets ≤ T) (suffixSize : p*(packets.length*(n+1)+1) ≤ N)
    (hθ : 0 < θ) (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
    (unitV : Vᴴ*V=1) (herm : ∀ j, (H j)ᴴ=H j) (support : ∀ j, H j ∈ algebra R (patch j))
    (hx : ∀ x, (onsite x)ᴴ=onsite x) (hy : ∀ y, (extra y)ᴴ=extra y)
    (size : ∀ j, (patch j).card ≤ q)
    (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d)
    (nonempty : ∀ j, (patch j).Nonempty) (strength : ∀ j, ‖H j‖ ≤ h)
    (localX : ∀ x, onsite x ∈ algebra R {x})
    (localY : ∀ y, extra y ∈ algebra R (extraPatch y))
    (seedSize : ∀ z, (rawSeed patch p extraPatch z).card ≤ seedCap)
    (physSize : (Fintype.card X:ℝ) ≤ m) (he : 0 ≤ ε)
    (disorder : ∀ x, ‖onsite x‖ ≤ ε) (rest : ∑ y, ‖extra y‖ ≤ m*κ)
    (decay : ((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ) < 1)
    (checks : ∀ c, V*Diagonal.realDiag (e c)*Vᴴ ∈ algebra R (checkPatch c))
    (low : ∀ c i, 0 ≤ e c i) (high : ∀ c i, e c i ≤ 1)
    (checkInc : ∀ x, (NativeSpinRates.siteChecks checkPatch x).card ≤ b₀)
    (small : θ*(b₀*(seedCap*(1+(2*d)*q)^N : ℕ)) ≤ 1)
    (P ρ : Op X R) (sectors : S → Op X R)
    (sectorHerm : ∀ s, (sectors s)ᴴ=sectors s) (sectorIdemp : ∀ s, sectors s*sectors s=sectors s)
    (sectorSum : (∑ s, sectors s)=P) (posρ : ρ.PosSemidef) (normρ : ρ.trace.re=1)
    (supported : P*ρ=ρ) (M : ℕ) (center loss spread cut : ℝ)
    (comm : let W := Vᴴ*meshProduct H (packetMesh n packets)*V
            let E := ∑ c, e c
            ∀ s, Commute (sectors s) (pull W (realDiag (fun i => Real.exp (θ*E i)))))
    (sharp : let W := Vᴴ*meshProduct H (packetMesh n packets)*V
             let E := ∑ c, e c
             ∀ s (ψ : EuclideanSpace ℂ (X → R)), ‖ψ‖=1 →
                sectors s *ᵥ (fun i => ψ i)=(fun i => ψ i) →
                (∑ i, born W ψ i*Real.exp (θ*E i)) ≤ Real.exp ((θ*center+θ^2*spread)*M))
    (cost : let c := T*(seedCap*(2*d) : ℕ)*(2*h)*Real.exp ((2*h)*(q*(2*d) : ℕ)*T*Real.exp μ)*Real.exp μ
            let raw := m*((2*p*(q*d*h)*(d*h))*δ+ε+κ)
            let budget := seedCap*(1+2*c)*(1-((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ))⁻¹*raw
            3*b₀*budget*duration packets ≤ loss*M)
    (margin : center+loss+θ*spread < cut) :
    let U := propagate (physicalSchedule (physicalPhase H ((∑ x, onsite x)+(∑ y, extra y))) packets)
    let Wreal := Vᴴ*U (duration packets)*V
    let E := ∑ c, e c
    let rate := θ*(cut-center-loss-θ*spread)
    0 < rate ∧ Thermal.expect (push Wreal ρ) (upperBand E (cut*M)) ≤ Real.exp (-rate*M) := by
  dsimp only
  let U := propagate (physicalSchedule (physicalPhase H ((∑ x, onsite x)+(∑ y, extra y))) packets)
  let Wreal := Vᴴ*U (duration packets)*V
  let Wmesh := Vᴴ*meshProduct H (packetMesh n packets)*V
  let E := ∑ c, e c
  refine sharp_mesh_to_mixed_return Wreal Wmesh P ρ E sectors sectorHerm sectorIdemp sectorSum
    posρ normρ supported M θ center loss spread cut hθ margin comm sharp ?_
  intro ψ _ _
  have moment := (packet_energy_transfer H packets n onsite extra patch extraPatch checkPatch e V ψ
    p q d N seedCap b₀ times meshWidth blockCap partition dis suffixTime suffixSize hθ.le hT hh hμ
    unitV herm support hx hy size inc nonempty strength localX localY seedSize physSize he disorder rest decay
    checks low high checkInc small).2
  let c := T*(seedCap*(2*d) : ℕ)*(2*h)*Real.exp ((2*h)*(q*(2*d) : ℕ)*T*Real.exp μ)*Real.exp μ
  let raw := m*((2*p*(q*d*h)*(d*h))*δ+ε+κ)
  let budget := seedCap*(1+2*c)*(1-((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ))⁻¹*raw
  have cap : 3*θ*b₀*budget*duration packets ≤ θ*loss*M := by
    calc
      _ = θ*(3*b₀*budget*duration packets) := by ring
      _ ≤ θ*(loss*M) := mul_le_mul_of_nonneg_left cost hθ.le
      _ = _ := by ring
  have mpos : (0:ℝ) ≤ ∑ i, born Wmesh ψ i*Real.exp (θ*E i) :=
    sum_nonneg (fun i _ => mul_nonneg (born_nonneg _ _ _) (Real.exp_pos _).le)
  dsimp only at moment
  change (∑ i, Real.exp (θ*E i)*born Wreal ψ i) ≤
    Real.exp (3*θ*b₀*budget*duration packets)*(∑ i, Real.exp (θ*E i)*born Wmesh ψ i) at moment
  simpa only [mul_comm (Real.exp (θ*E _))] using
    moment.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr cap) (by
      simpa only [mul_comm (Real.exp (θ*E _))] using mpos))

end Mixed

section Marginals
variable {G : Type*} [Fintype G] {K : G → Type*} [∀ g, Fintype (K g)] [∀ g, DecidableEq (K g)]

omit [Fintype G] in
/-- A row certificate for the computed Born weights supplies exactly the
within-color premise used by packet_return. -/
theorem born_within_of_rows (W : Mat I) (ψ : EuclideanSpace ℂ I)
    (hit : (g : G) → K g → I → Bool) (q : (g : G) → K g → Bool → ℝ)
    (total : ∀ g j, ∑ b, q g j b=1)
    (rows : ∀ g (y : K g → Bool),
      (∑ i, if (fun j => hit g j i)=y then born W ψ i else 0)=∏ j, q g j (y j)) :
    PacketConcentration.WithinColor (born W ψ) hit :=
  ConeMeasurements.within_of_rows (born W ψ) hit q total rows


end Marginals

/-- Once the un-tilted density margin is fixed, choose a positive tilt
satisfying both the spatial width condition and the desired return slack. -/
theorem choose_return_tilt {center loss spread cut width : ℝ}
    (v₀ : 0 ≤ spread) (w₀ : 0 ≤ width) (margin : center+loss < cut) :
    ∃ θ : ℝ, 0 < θ ∧ θ*width ≤ 1 ∧ center+loss+θ*spread < cut := by
  let gap := cut-center-loss
  have gap₀ : 0 < gap := by dsimp [gap]; linarith
  have s₀ : 0 < 2*(1+spread) := by positivity
  have a₀ : 0 < 1+width := by positivity
  let θ := min (gap/(2*(1+spread))) (1/(1+width))
  have ht : 0 < θ := lt_min (div_pos gap₀ s₀) (div_pos one_pos a₀)
  have aw := mul_le_mul_of_nonneg_right (min_le_right (gap/(2*(1+spread))) (1/(1+width))) w₀
  have vb := mul_le_mul_of_nonneg_right (min_le_left (gap/(2*(1+spread))) (1/(1+width))) v₀
  have aw' : (1/(1+width))*width ≤ 1 := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_one a₀).mpr (by linarith)
  have vb' : (gap/(2*(1+spread)))*spread ≤ gap/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ s₀]
    nlinarith
  exact ⟨θ,ht,aw.trans aw',by
    have h := vb.trans vb'
    change θ*spread ≤ gap/2 at h
    dsimp [gap] at gap₀ h
    linarith⟩

end
end MemoryProofs.PacketOrbitReturn

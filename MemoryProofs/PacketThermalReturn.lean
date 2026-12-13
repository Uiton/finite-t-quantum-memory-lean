import MemoryProofs.PacketOrbitReturn

namespace MemoryProofs.PacketThermalReturn
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketOrbitReturn
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolPath MemoryProofs.PacketProtocolSubdivision
open MemoryProofs.PacketHamiltonianVolterra
open scoped BigOperators Matrix.L2OpNorm ComplexOrder Kronecker
noncomputable section
set_option maxHeartbeats 3600000

variable {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

/-- Compress a joint observable against the fresh Gibbs packet. The
off-diagonal packet blocks do not contribute to the chip observable. -/
def thermalCompress (b : B → ℝ) (β : ℝ) (Z : Mat (S × B)) : Mat S :=
  fun i j => ∑ k, (ResonantPackets.probability b β k : ℂ)*Z (i,k) (j,k)

omit [DecidableEq S] in
theorem thermal_trace (b : B → ℝ) (β : ℝ) (ρ : Mat S) (Z : Mat (S × B)) :
    Thermal.expect (ResonantPackets.withPacket ρ b β) Z =
      Thermal.expect ρ (thermalCompress b β Z) := by
  unfold Thermal.expect
  apply congrArg Complex.re
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    ResonantPackets.withPacket, thermalCompress]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]

/-- A multiplicative charge may include a packet factor. On the diagonal
thermal blocks its nonzero packet eigenvalue cancels exactly. -/
theorem compress_charge (b : B → ℝ) (β : ℝ) (Z : Mat (S × B))
    (chip : S → ℝ) (packet : B → ℝ) (nonzero : ∀ k, packet k ≠ 0)
    (charge : Commute (Diagonal.realDiag fun i => chip i.1*packet i.2) Z) :
    Commute (Diagonal.realDiag chip) (thermalCompress b β Z) := by
  show Diagonal.realDiag chip * thermalCompress b β Z =
    thermalCompress b β Z * Diagonal.realDiag chip
  ext i j
  simp only [Diagonal.realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, thermalCompress,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have h := congrFun (congrFun charge.eq (i,k)) (j,k)
  simp only [Diagonal.realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_mul] at h
  have cancel : (chip i:ℂ)*Z (i,k) (j,k) = Z (i,k) (j,k)*(chip j:ℂ) := by
    apply mul_right_cancel₀ (show (packet k:ℂ) ≠ 0 by exact_mod_cast nonzero k)
    calc
      _ = ((chip i:ℂ)*(packet k:ℂ))*Z (i,k) (j,k) := by ring
      _ = _ := by simpa only [mul_assoc] using h
  rw [← mul_left_comm, cancel, mul_assoc]

variable {J : Type*}

/-- The chronological clean mesh preserves a charge conserved by each
contact Hamiltonian, including the block sums and repeated mesh steps. -/
theorem mesh_charge (H : J → Mat (S × B)) (mesh : Mesh J)
    (D : Mat (S × B)) (contact : ∀ j, Commute D (H j)) :
    Commute D (meshProduct H mesh) := by
  unfold meshProduct
  apply Commute.list_prod_right
  intro U member
  rw [List.mem_reverse] at member
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp member
  unfold step PacketDefect.layers
  apply Commute.list_prod_right
  intro U member
  obtain ⟨M,hm,rfl⟩ := List.mem_map.mp member
  obtain ⟨block,_,rfl⟩ := List.mem_map.mp hm
  have h : Commute D (∑ j ∈ block, H j) :=
    Commute.sum_right block H D (fun j _ => contact j)
  exact (h.smul_right _).exp_right ℂ

theorem mesh_loaded_charge (H : J → Mat (S × B)) (mesh : Mesh J)
    (b : B → ℝ) (β : ℝ) (f : S × B → ℝ) (chip : S → ℝ) (packet : B → ℝ)
    (nonzero : ∀ k, packet k ≠ 0)
    (contact : ∀ j, Commute (Diagonal.realDiag fun i => chip i.1*packet i.2) (H j)) :
    Commute (Diagonal.realDiag chip)
      (thermalCompress b β (pull (meshProduct H mesh) (Diagonal.realDiag f))) := by
  let D := Diagonal.realDiag (fun i : S × B => chip i.1*packet i.2)
  let W := meshProduct H mesh
  have h : Commute D W := mesh_charge H mesh D contact
  have adj : Dᴴ=D := by simp [D, Diagonal.realDiag, Matrix.diagonal_conjTranspose]
  have hAdj : Commute D Wᴴ := by
    show D*Wᴴ=Wᴴ*D
    simpa only [Matrix.conjTranspose_mul, adj] using (congrArg Matrix.conjTranspose h.eq).symm
  have diag : Commute D (Diagonal.realDiag f) := by
    show D*Diagonal.realDiag f=Diagonal.realDiag f*D
    simp only [D, Diagonal.realDiag, Matrix.diagonal_mul_diagonal, mul_comm]
  exact compress_charge b β _ chip packet nonzero ((hAdj.mul_right diag).mul_right h)

variable {Q G : Type*} [Fintype Q]

/-- The sharp-sector mesh certificate extends to the coherent mixed chip
band after actual Gibbs loading. Conservation is checked on individual
joint contacts in the same spin and packet energy coordinates. -/
theorem loaded_mesh_moment (H : J → Mat (S × B)) (packets : Mesh J) (n : ℕ)
    (b : B → ℝ) (β : ℝ) (f : S × B → ℝ)
    (sectors : Q → S → ℝ) (spinSign : G → S → ℝ) (packet : G → B → ℝ)
    (factors : Q → List (G × ℝ))
    (factorization : ∀ q, Diagonal.realDiag (sectors q) =
      ((factors q).map fun g => (1/2:ℂ) • (1+(g.2:ℂ) • Diagonal.realDiag (spinSign g.1))).prod)
    (nonzero : ∀ g k, packet g k ≠ 0)
    (contact : ∀ g j, Commute (Diagonal.realDiag fun i => spinSign g i.1*packet g i.2) (H j))
    (idemp : ∀ q i, sectors q i*sectors q i=sectors q i)
    (ρ : Mat S) (pos : ρ.PosSemidef) (normalized : ρ.trace.re=1)
    (supported : (∑ q, Diagonal.realDiag (sectors q))*ρ=ρ)
    (bound : ℝ)
    (sharp : ∀ q (ψ : EuclideanSpace ℂ S), ‖ψ‖=1 →
      Diagonal.realDiag (sectors q) *ᵥ (fun i => ψ i)=(fun i => ψ i) →
      Thermal.expect
        (push (meshProduct H (packetMesh n packets))
          (ResonantPackets.withPacket (pureDensity ψ) b β)) (Diagonal.realDiag f) ≤ bound) :
    Thermal.expect (push (meshProduct H (packetMesh n packets))
      (ResonantPackets.withPacket ρ b β)) (Diagonal.realDiag f) ≤ bound := by
  let W := meshProduct H (packetMesh n packets)
  let Z := thermalCompress b β (pull W (Diagonal.realDiag f))
  let P (q : Q) := Diagonal.realDiag (sectors q)
  have extract (σ : Mat S) :
      Thermal.expect (push W (ResonantPackets.withPacket σ b β)) (Diagonal.realDiag f) =
        Thermal.expect σ Z := by
    rw [Thermal.transport, thermal_trace]
  have herm (q : Q) : (P q)ᴴ=P q := by
    simp [P, Diagonal.realDiag, Matrix.diagonal_conjTranspose]
  have idem (q : Q) : P q*P q=P q := by
    simp only [P, Diagonal.realDiag, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, idemp]
  rw [extract]
  have h := sharp_sectors_to_band (1 : Mat S) Z (∑ q, P q) ρ P herm idem rfl
    (fun q => by
      simp only [pull, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, P, factorization]
      apply (Commute.list_prod_right _ Z ?_).symm
      intro E mem
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp mem
      have comm := mesh_loaded_charge H (packetMesh n packets) b β f
        (spinSign g.1) (packet g.1) (nonzero g.1) (contact g.1)
      exact (((Commute.one_left Z).add_left (comm.smul_left (g.2:ℂ))).smul_left (1/2:ℂ)).symm)
    pos normalized supported bound (fun q ψ hn hs => by
      simpa only [push, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, ← extract] using
        sharp q ψ hn hs)
  simpa [push] using h

omit [DecidableEq S] in
/-- Gibbs loading preserves positivity and trace normalization of the chip. -/
theorem thermal_state [Nonempty B] (b : B → ℝ) (β : ℝ) (ρ : Mat S)
    (pos : ρ.PosSemidef) (norm : ρ.trace.re=1) :
    (ResonantPackets.withPacket ρ b β).PosSemidef ∧
      (ResonantPackets.withPacket ρ b β).trace.re=1 := by
  let d := ResonantPackets.probability b β
  have eq : ResonantPackets.withPacket ρ b β = ρ ⊗ₖ Diagonal.realDiag d := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp [ResonantPackets.withPacket, Matrix.kronecker_apply, Diagonal.realDiag, Matrix.diagonal_apply, d]
  have dp : (Diagonal.realDiag d).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro k
    change (0:ℂ) ≤ (d k:ℂ)
    exact_mod_cast (show 0 ≤ d k from div_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
  refine ⟨?_, ?_⟩
  · obtain ⟨U,hU⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp pos
    obtain ⟨V,hV⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp dp
    rw [eq,hU,hV,Matrix.mul_kronecker_mul,← CarrierSwap.adj_tensor]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · have tr : (Diagonal.realDiag d).trace = 1 := by
      rw [Diagonal.realDiag,Matrix.trace_diagonal,← Complex.ofReal_sum,
        show (∑ k, d k)=1 from ResonantPackets.probabilities_sum b β,Complex.ofReal_one]
    rw [eq,Matrix.trace_kronecker,tr,mul_one,norm]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A pure-column transfer estimate for the physical schedule is a
linear inequality in the input density. It applies to all mixed inputs. -/
theorem mixed_moment_transfer (U W ρ Z : Mat I) (pos : ρ.PosSemidef)
    (norm : ρ.trace.re=1) (a : ℝ)
    (pure : ∀ ψ : EuclideanSpace ℂ I, ‖ψ‖=1 →
      Thermal.expect (push U (pureDensity ψ)) Z ≤ a*Thermal.expect (push W (pureDensity ψ)) Z) :
    Thermal.expect (push U ρ) Z ≤ a*Thermal.expect (push W ρ) Z := by
  let D := pull U Z-(a:ℂ) • pull W Z
  have eq (σ : Mat I) :
      Thermal.expect σ D = Thermal.expect (push U σ) Z-a*Thermal.expect (push W σ) Z := by
    rw [Thermal.transport,Thermal.transport]
    simp only [D,Thermal.expect,Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
      smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul]
  have h := mixed_band_return 1 1 D ρ pos norm (Matrix.one_mul _) 0 (fun ψ hp _ => by
    rw [show push (1:Mat I) (pureDensity ψ)=pureDensity ψ by simp [push],eq]
    exact sub_nonpos.mpr (pure ψ hp))
  rw [show push (1:Mat I) ρ=ρ by simp [push],eq] at h
  exact sub_nonpos.mp h

/-- End of a loaded collision protocol. The clean comparison may use
syndrome symmetry, while the exact schedule enters through its
independent pure-column transfer bound. -/
theorem loaded_return_tail [Nonempty B] (U W : Mat (S × B)) (ρ : Mat S)
    (b : B → ℝ) (β : ℝ) (pos : ρ.PosSemidef) (norm : ρ.trace.re=1)
    (e : S × B → ℝ) (M : ℕ) (θ center loss spread cut : ℝ)
    (hθ : 0 < θ) (margin : center+loss+θ*spread < cut)
    (mesh : Thermal.expect (push W (ResonantPackets.withPacket ρ b β))
      (Diagonal.realDiag fun i => Real.exp (θ*e i)) ≤ Real.exp ((θ*center+θ^2*spread)*M))
    (transfer : ∀ ψ : EuclideanSpace ℂ (S × B), ‖ψ‖=1 →
      (∑ i, born U ψ i*Real.exp (θ*e i)) ≤
        Real.exp (θ*loss*M)*(∑ i, born W ψ i*Real.exp (θ*e i))) :
    0 < θ*(cut-center-loss-θ*spread) ∧
      Thermal.expect (push U (ResonantPackets.withPacket ρ b β)) (upperBand e (cut*M)) ≤
        Real.exp (-(θ*(cut-center-loss-θ*spread))*M) := by
  let σ := ResonantPackets.withPacket ρ b β
  let Z := Diagonal.realDiag (fun i => Real.exp (θ*e i))
  obtain ⟨hs,ns⟩ := thermal_state b β ρ pos norm
  have exactMoment := mixed_moment_transfer U W σ Z hs ns (Real.exp (θ*loss*M)) (fun ψ hn => by
    rw [← born_moment_trace,← born_moment_trace]
    exact transfer ψ hn)
  let law := fun i => (push U σ i i).re
  have sout : (push U σ).PosSemidef := hs.mul_mul_conjTranspose_same U
  have nonneg (i : S × B) : 0 ≤ law i := by
    classical
    simpa [law,Matrix.mulVec,dotProduct,Pi.single_apply] using
      sout.re_dotProduct_nonneg (Pi.single i (1:ℂ))
  have moments (f : S × B → ℝ) :
      Thermal.expect (push U σ) (Diagonal.realDiag f) = ∑ i, law i*f i := by
    simp only [Thermal.expect,Diagonal.realDiag,Matrix.mul_diagonal,Matrix.trace,Matrix.diag,
      Complex.re_sum,← Complex.re_ofReal_mul,law]
    apply sum_congr rfl
    intro i _
    rw [mul_comm,Complex.re_ofReal_mul,mul_comm]
  rw [show Z=Diagonal.realDiag (fun i => Real.exp (θ*e i)) from rfl,moments] at exactMoment
  have h := ResonantPackets.return_tail law e nonneg M θ center loss spread cut
    (Thermal.expect (push W σ) Z) hθ margin mesh exactMoment
  refine ⟨h.1,?_⟩
  unfold upperBand
  rw [moments]
  simpa only [mul_ite,mul_one,mul_zero] using h.2

/-- Assemble sharp-sector mesh concentration and physical moment transfer
on the same loaded chip density and the full chronological schedule. -/
theorem loaded_protocol_return [Fintype J] [DecidableEq J] [Nonempty B] (H : J → Mat (S × B))
    (packets : Mesh J) (n : ℕ) (V : Mat (S × B))
    (b : B → ℝ) (β : ℝ) (e : S × B → ℝ)
    (sectors : Q → S → ℝ) (spinSign : G → S → ℝ) (packet : G → B → ℝ)
    (factors : Q → List (G × ℝ))
    (factorization : ∀ q, Diagonal.realDiag (sectors q) =
      ((factors q).map fun g => (1/2:ℂ) • (1+(g.2:ℂ) • Diagonal.realDiag (spinSign g.1))).prod)
    (nonzero : ∀ g k, packet g k ≠ 0)
    (contact : ∀ g j, Commute (Diagonal.realDiag fun i => spinSign g i.1*packet g i.2) (H j))
    (idemp : ∀ q i, sectors q i*sectors q i=sectors q i)
    (ρ : Mat S) (pos : ρ.PosSemidef) (normalized : ρ.trace.re=1)
    (supported : (∑ q, Diagonal.realDiag (sectors q))*ρ=ρ)
    (M : ℕ) (θ center loss spread cut : ℝ)
    (hθ : 0 < θ) (margin : center+loss+θ*spread < cut)
    (sharp : ∀ q (ψ : EuclideanSpace ℂ S), ‖ψ‖=1 →
      Diagonal.realDiag (sectors q) *ᵥ (fun i => ψ i)=(fun i => ψ i) →
      Thermal.expect (push (meshProduct H (packetMesh n packets))
        (ResonantPackets.withPacket (pureDensity ψ) b β))
        (Diagonal.realDiag fun i => Real.exp (θ*e i)) ≤ Real.exp ((θ*center+θ^2*spread)*M))
    (transfer : let U := propagate (physicalSchedule (physicalPhase H V) packets) (duration packets)
                let W := meshProduct H (packetMesh n packets)
                ∀ ψ : EuclideanSpace ℂ (S × B), ‖ψ‖=1 →
                  (∑ i, born U ψ i*Real.exp (θ*e i)) ≤
                    Real.exp (θ*loss*M)*(∑ i, born W ψ i*Real.exp (θ*e i))) :
    let U := propagate (physicalSchedule (physicalPhase H V) packets) (duration packets)
    0 < θ*(cut-center-loss-θ*spread) ∧
      Thermal.expect (push U (ResonantPackets.withPacket ρ b β)) (upperBand e (cut*M)) ≤
        Real.exp (-(θ*(cut-center-loss-θ*spread))*M) :=
  loaded_return_tail _ _ ρ b β pos normalized e M θ center loss spread cut hθ margin
    (loaded_mesh_moment H packets n b β _ sectors spinSign packet factors factorization
      nonzero contact idemp ρ pos normalized supported _ sharp) transfer

end
end MemoryProofs.PacketThermalReturn

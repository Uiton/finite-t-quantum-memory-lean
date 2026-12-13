import MemoryProofs.PacketProtocolSubdivision
import MemoryProofs.PacketMeshPrefix

namespace MemoryProofs.PacketHoldPrefix
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketSupport
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolPath MemoryProofs.PacketHamiltonianVolterra
open MemoryProofs.PacketProtocolSubdivision
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
set_option autoImplicit false

variable {J X R Y C : Type*} [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
  [Fintype Y] [Fintype C] [DecidableEq C]

/-- Energy transfer for an arbitrary time of the actual collision schedule. -/
theorem packet_energy_at_time (H : J → Op X R) (packets : Mesh J) (n : ℕ)
    (onsite : X → Op X R) (extra : Y → Op X R)
    (patch : J → Finset X) (extraPatch : Y → Finset X) (checkPatch : C → Finset X)
    (e : C → (X → R) → ℝ) (V : Op X R) (ψ : EuclideanSpace ℂ (X → R))
    (p q d N seedCap b₀ : ℕ) {θ T h μ m δ ε κ τ : ℝ}
    (hτ : 0 ≤ τ) (endτ : τ ≤ duration packets)
    (times : ∀ l ∈ packets, 0 ≤ l.1) (meshWidth : ∀ l ∈ packets, l.1/(n+1:ℝ) ≤ δ)
    (blockCap : ∀ l ∈ packets, l.2.length ≤ p)
    (partition : ∀ l ∈ packets, distinctBlocks l.2)
    (dis : ∀ l ∈ packets, ∀ b ∈ l.2, (↑b : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (suffixTime : 2*(p:ℝ)*duration packets ≤ T) (suffixSize : p*(packets.length*(n+1)+1) ≤ N)
    (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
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
    (small : θ*(b₀*(seedCap*(1+(2*d)*q)^N : ℕ)) ≤ 1) :
    let U := propagate (physicalSchedule (physicalPhase H ((∑ x, onsite x)+(∑ y, extra y))) packets)
    let C₀ := meshPath H (packetMesh n packets) τ
    let Wreal := Vᴴ*U τ*V
    let Wmesh := Vᴴ*C₀*V
    let E := ∑ c, e c
    let c := T*(seedCap*(2*d) : ℕ)*(2*h)*Real.exp ((2*h)*(q*(2*d) : ℕ)*T*Real.exp μ)*Real.exp μ
    let raw := m*((2*p*(q*d*h)*(d*h))*δ+ε+κ)
    let budget := seedCap*(1+2*c)*(1-((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ))⁻¹*raw
    ‖Wrealᴴ*Diagonal.realDiag E*Wreal-Wmeshᴴ*Diagonal.realDiag E*Wmesh‖ ≤ 2*b₀*budget*τ ∧
      (∑ i, Real.exp (θ*E i)*‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Wreal ψ) i‖^2) ≤
        Real.exp (3*θ*b₀*budget*τ)*
          ∑ i, Real.exp (θ*E i)*‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Wmesh ψ) i‖^2 := by
  dsimp only
  let S := packetMesh n packets
  have timeS (l : ℝ × List (Finset J)) (hl : l ∈ S) : 0 ≤ l.1 := by
    obtain ⟨k,hk,rfl⟩ := packet_mesh_steps n packets l hl
    exact div_nonneg (times k hk) (by positivity)
  have meshS (l : ℝ × List (Finset J)) (hl : l ∈ S) : l.1 ≤ δ := by
    obtain ⟨k,hk,rfl⟩ := packet_mesh_steps n packets l hl
    exact meshWidth k hk
  have capS (l : ℝ × List (Finset J)) (hl : l ∈ S) : l.2.length ≤ p := by
    obtain ⟨k,hk,rfl⟩ := packet_mesh_steps n packets l hl
    exact blockCap k hk
  have partS (l : ℝ × List (Finset J)) (hl : l ∈ S) : distinctBlocks l.2 := by
    obtain ⟨k,hk,rfl⟩ := packet_mesh_steps n packets l hl
    exact partition k hk
  have disS (l : ℝ × List (Finset J)) (hl : l ∈ S) (b : Finset J) (hb : b ∈ l.2) :
      (↑b : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)) := by
    obtain ⟨k,hk,rfl⟩ := packet_mesh_steps n packets l hl
    exact dis k hk b hb
  have T₀ : 2*(p:ℝ)*duration S ≤ T := by simpa only [S,packet_mesh_duration] using suffixTime
  have N₀ : p*(S.length+1) ≤ N := by simpa only [S,packet_mesh_length] using suffixSize
  have endS : τ ≤ duration S := by simpa only [S,packet_mesh_duration] using endτ
  have h := PacketMeshPrefix.energy_at_time H S onsite extra patch extraPatch checkPatch e V ψ
    p q d N seedCap b₀ hτ endS timeS meshS capS partS disS T₀ N₀ hθ hT hh hμ unitV herm support hx hy
    size inc nonempty strength localX localY seedSize physSize he disorder rest decay checks low high checkInc small
  dsimp only at h
  simpa only [S,packet_physical_path H ((∑ x, onsite x)+(∑ y, extra y)) n packets times] using h


end
end MemoryProofs.PacketHoldPrefix

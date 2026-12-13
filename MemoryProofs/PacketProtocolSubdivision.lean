import MemoryProofs.PacketProtocolPath

namespace MemoryProofs.PacketProtocolSubdivision
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PacketMeshClosure MemoryProofs.PacketProtocolPath MemoryProofs.PacketHamiltonianVolterra
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {J : Type*}

private theorem evolution_add (H : Mat I) (s t : ℝ) :
    evolution H s*evolution H t=evolution H (s+t) := by
  unfold evolution
  rw [← Matrix.exp_add_of_commute ℂ _ _ (((Commute.refl H).smul_left _).smul_right _),← add_smul]
  congr 2
  push_cast
  ring

private theorem propagate_merge (H : Mat I) (rest : List (ℝ × Mat I)) {a b t : ℝ} (hb : 0 ≤ b) :
    propagate ((a,H)::(b,H)::rest) t=propagate ((a+b,H)::rest) t := by
  by_cases e : a≤t
  · by_cases f : a+b≤t
    · have g : b≤t-a := by linarith
      simp only [propagate,if_pos e,if_pos f,if_pos g]
      rw [Matrix.mul_assoc,evolution_add,add_comm b a,show t-a-b=t-(a+b) by ring]
    · have g : ¬b≤t-a := fun g => f (by linarith)
      simp only [propagate,if_pos e,if_neg f,if_neg g]
      rw [evolution_add,sub_add_cancel]
  · have f : ¬a+b≤t := fun f => e (by linarith)
    simp [propagate,e,f]

/-- Refining a single collision at a fixed generator preserves the exact
physical propagator at all intermediate and boundary times. -/
theorem propagate_repeated (H : Mat I) (rest : List (ℝ × Mat I)) (n : ℕ) {dt t : ℝ}
    (hdt : 0 ≤ dt) :
    propagate (List.replicate (n+1) (dt,H)++rest) t =
      propagate ((((n+1:ℕ):ℝ)*dt,H)::rest) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    change propagate ((dt,H)::(List.replicate (n+1) (dt,H)++rest)) t = _
    have eq :
        propagate ((dt,H)::(List.replicate (n+1) (dt,H)++rest)) t =
        propagate ((dt,H)::((((n+1:ℕ):ℝ)*dt,H)::rest)) t := by
      change propagate ((dt,H)::(List.replicate (n+1) (dt,H)++rest)) t = _
      by_cases atStep : dt ≤ t
      · simp only [propagate,if_pos atStep,ih]
      · simp only [propagate,if_neg atStep]
    rw [eq,propagate_merge H rest (by positivity)]
    rw [show dt+(((n+1:ℕ):ℝ)*dt)=(((n+1+1:ℕ):ℝ)*dt) by push_cast; ring]

/-- The paper's synchronized product formula takes n+1 steps of equal
duration inside each physical packet contact. Each packet supplies its
own disjoint-support coloring on the full enlarged space. -/
def packetMesh (n : ℕ) (packets : Mesh J) : Mesh J :=
  packets.flatMap fun l => List.replicate (n+1) (l.1/(n+1:ℝ),l.2)

theorem packet_mesh_duration (n : ℕ) (packets : Mesh J) :
    duration (packetMesh n packets)=duration packets := by
  induction packets with
  | nil => rfl
  | cons l tail ih =>
    simp only [packetMesh,List.flatMap_cons,duration,List.map_cons,List.map_append,List.sum_append,
      List.map_replicate,List.sum_replicate,nsmul_eq_mul] at *
    rw [ih]
    push_cast
    have nz : (n:ℝ)+1 ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ nz]
    rfl

theorem packet_mesh_steps (n : ℕ) (packets : Mesh J) (l : ℝ × List (Finset J))
    (hl : l ∈ packetMesh n packets) :
    ∃ k ∈ packets, l=(k.1/(n+1:ℝ),k.2) := by
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hl
  exact ⟨k,hk,List.eq_of_mem_replicate hm⟩

theorem packet_mesh_length (n : ℕ) (packets : Mesh J) :
    (packetMesh n packets).length=packets.length*(n+1) := by
  induction packets with
  | nil => simp [packetMesh]
  | cons l tail ih =>
    simp only [packetMesh,List.flatMap_cons,List.length_cons,List.length_append,List.length_replicate] at *
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

variable [Fintype J] [DecidableEq J]

/-- The refined input of collision_energy_transfer is exactly the original
joint physical path for the unrefined packets. Only the auxiliary circuit
uses the fine mesh. -/
theorem packet_physical_path (H : J → Mat I) (V : Mat I) (n : ℕ) (packets : Mesh J)
    (times : ∀ l ∈ packets, 0 ≤ l.1) (t : ℝ) :
    propagate (physicalSchedule (physicalPhase H V) (packetMesh n packets)) t =
      propagate (physicalSchedule (physicalPhase H V) packets) t := by
  induction packets generalizing t with
  | nil => rfl
  | cons l tail ih =>
    let d := l.1/(n+1:ℝ)
    let G := physicalPhase H V
    have time := times l List.mem_cons_self
    have d₀ : 0 ≤ d := div_nonneg time (by positivity)
    have exp : (((n+1:ℕ):ℝ)*d)=l.1 := by
      dsimp [d]
      push_cast
      exact mul_div_cancel₀ _ (by positivity)
    have g : G (d,l.2)=G l := rfl
    have eq : physicalSchedule G (packetMesh n (l::tail)) =
        List.replicate (n+1) (d,G l)++physicalSchedule G (packetMesh n tail) := by
      simp only [physicalSchedule,packetMesh,List.flatMap_cons,List.map_append,List.map_replicate]
      rw [← g]
    rw [eq,propagate_repeated _ _ _ d₀,exp]
    change propagate ((l.1,G l)::physicalSchedule G (packetMesh n tail)) t =
      propagate ((l.1,G l)::physicalSchedule G tail) t
    obtain ⟨dt,blocks⟩ := l
    by_cases atStep : dt ≤ t
    · simp only [propagate,if_pos atStep]
      have eq := ih (fun l hl => times l (List.mem_cons_of_mem _ hl)) (t-dt)
      exact congrArg (fun A => A*evolution (G (dt,blocks)) dt) eq
    · simp only [propagate,if_neg atStep]


open MemoryProofs.PacketSupport
variable {X R Y C : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
  [Fintype Y] [Fintype C] [DecidableEq C]

/-- Whole-hold energy transfer for the actual packets and the paper's
uniform subdivision of each contact in the comparison circuit. -/
theorem packet_energy_transfer (H : J → Op X R) (packets : Mesh J) (n : ℕ)
    (onsite : X → Op X R) (extra : Y → Op X R)
    (patch : J → Finset X) (extraPatch : Y → Finset X) (checkPatch : C → Finset X)
    (e : C → (X → R) → ℝ) (V : Op X R) (ψ : EuclideanSpace ℂ (X → R))
    (p q d N seedCap b₀ : ℕ) {θ T h μ m δ ε κ : ℝ}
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
    let T₀ := duration packets
    let C₀ := meshProduct H (packetMesh n packets)
    let Wreal := Vᴴ*U T₀*V
    let Wmesh := Vᴴ*C₀*V
    let E := ∑ c, e c
    let c := T*(seedCap*(2*d) : ℕ)*(2*h)*Real.exp ((2*h)*(q*(2*d) : ℕ)*T*Real.exp μ)*Real.exp μ
    let raw := m*((2*p*(q*d*h)*(d*h))*δ+ε+κ)
    let budget := seedCap*(1+2*c)*(1-((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ))⁻¹*raw
    ‖Wrealᴴ*Diagonal.realDiag E*Wreal-Wmeshᴴ*Diagonal.realDiag E*Wmesh‖ ≤ 2*b₀*budget*T₀ ∧
      (∑ i, Real.exp (θ*E i)*‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Wreal ψ) i‖^2) ≤
        Real.exp (3*θ*b₀*budget*T₀)*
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
  have h := collision_energy_transfer H S onsite extra patch extraPatch checkPatch e V ψ
    p q d N seedCap b₀ timeS meshS capS partS disS T₀ N₀ hθ hT hh hμ unitV herm support hx hy
    size inc nonempty strength localX localY seedSize physSize he disorder rest decay checks low high checkInc small
  dsimp only at h
  simpa only [S,packet_mesh_duration,packet_physical_path H ((∑ x, onsite x)+(∑ y, extra y)) n packets times] using h

end
end MemoryProofs.PacketProtocolSubdivision

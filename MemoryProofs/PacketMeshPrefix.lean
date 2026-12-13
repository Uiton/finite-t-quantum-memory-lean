import MemoryProofs.PacketProtocolPath

namespace MemoryProofs.PacketMeshPrefix
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketMeshClosure
open MemoryProofs.PacketSupport
open scoped Matrix.L2OpNorm BigOperators
open MemoryProofs.PacketProtocolPath MemoryProofs.PacketHamiltonianVolterra
noncomputable section
set_option autoImplicit false

variable {J : Type*}

/-- Keep every completed step and shorten the active step to the
elapsed duration. At an exact switch, the next step has duration zero. -/
def cut : Mesh J → ℝ → Mesh J
  | [],_ => []
  | (d,b)::rest,t => if d≤t then (d,b)::cut rest (t-d) else [(t,b)]

theorem cut_length (S : Mesh J) (t : ℝ) : (cut S t).length ≤ S.length := by
  induction S generalizing t with
  | nil => simp [cut]
  | cons l rest ih =>
    obtain ⟨d,b⟩ := l
    by_cases h : d≤t
    · simpa only [cut,if_pos h,List.length_cons,Nat.succ_le_succ_iff] using ih (t-d)
    · simp [cut,h]

theorem cut_steps (S : Mesh J) (t : ℝ) (time : ∀ l ∈ S, 0 ≤ l.1) (ht : 0 ≤ t)
    (l : ℝ × List (Finset J)) (hl : l ∈ cut S t) :
    ∃ k ∈ S, l.2=k.2 ∧ 0 ≤ l.1 ∧ l.1≤k.1 := by
  induction S generalizing t with
  | nil => simp [cut] at hl
  | cons k rest ih =>
    obtain ⟨d,b⟩ := k
    have hd := time (d,b) List.mem_cons_self
    by_cases h : d≤t
    · simp only [cut,if_pos h,List.mem_cons] at hl
      rcases hl with rfl|hl
      · exact ⟨(d,b),List.mem_cons_self,rfl,hd,le_rfl⟩
      · obtain ⟨k,hk,hs⟩ := ih (t-d) (fun l hl => time l (List.mem_cons_of_mem _ hl))
          (sub_nonneg.mpr h) hl
        exact ⟨k,List.mem_cons_of_mem _ hk,hs⟩
    · have eq : l=(t,b) := by simpa [cut,h] using hl
      subst l
      exact ⟨(d,b),List.mem_cons_self,rfl,ht,le_of_lt (lt_of_not_ge h)⟩

theorem cut_duration (S : Mesh J) (t : ℝ) (ht : 0 ≤ t) (upper : t ≤ duration S) :
    duration (cut S t)=t := by
  induction S generalizing t with
  | nil =>
    have zero : t=0 := le_antisymm (by simpa [duration] using upper) ht
    simp [cut,duration,zero]
  | cons l rest ih =>
    obtain ⟨d,b⟩ := l
    by_cases h : d≤t
    · have restTime : t-d ≤ duration rest := by
        change t ≤ d+duration rest at upper
        linarith
      rw [cut,if_pos h]
      change d+duration (cut rest (t-d))=t
      rw [ih _ (sub_nonneg.mpr h) restTime]
      ring
    · simp [cut,h,duration]

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem mesh_cons (H : J → Mat I) (d : ℝ) (b : List (Finset J)) (S : Mesh J) :
    meshProduct H ((d,b)::S)=meshProduct H S*step H b d := by simp [meshProduct]

theorem mesh_cut (H : J → Mat I) (S : Mesh J) (t : ℝ) :
    meshProduct H (cut S t)=meshPath H S t := by
  induction S generalizing t with
  | nil => simp [cut,meshProduct,meshPath]
  | cons l rest ih =>
    obtain ⟨d,b⟩ := l
    by_cases h : d≤t
    · simp only [cut,if_pos h,mesh_cons,meshPath,ih]
    · simp [cut,h,mesh_cons,meshPath,meshProduct]

variable [Fintype J] [DecidableEq J]

theorem physical_cut (H : J → Mat I) (V : Mat I) (S : Mesh J) (t : ℝ) :
    propagate (physicalSchedule (physicalPhase H V) (cut S t)) t =
      propagate (physicalSchedule (physicalPhase H V) S) t := by
  induction S generalizing t with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨d,b⟩ := l
    by_cases h : d≤t
    · simp only [physicalSchedule] at ih
      simp only [cut,if_pos h,physicalSchedule,List.map_cons,propagate,ih]
    · simp only [cut,if_neg h,physicalSchedule,List.map_cons,List.map_nil,propagate,if_pos le_rfl,
        Matrix.one_mul]
      rfl

variable {X R Y C : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
  [Fintype Y] [Fintype C] [DecidableEq C]

/-- Local transfer at an arbitrary time of the synchronized comparison
and simultaneous physical schedule, with the same full-hold constants. -/
theorem energy_at_time (H : J → Op X R) (S : Mesh J)
    (onsite : X → Op X R) (extra : Y → Op X R)
    (patch : J → Finset X) (extraPatch : Y → Finset X) (checkPatch : C → Finset X)
    (e : C → (X → R) → ℝ) (V : Op X R) (ψ : EuclideanSpace ℂ (X → R))
    (p q d N seedCap b₀ : ℕ) {θ T h μ m δ ε κ τ : ℝ}
    (hτ : 0 ≤ τ) (endτ : τ ≤ duration S)
    (times : ∀ l ∈ S, 0 ≤ l.1) (meshWidth : ∀ l ∈ S, l.1 ≤ δ)
    (blockCap : ∀ l ∈ S, l.2.length ≤ p)
    (partition : ∀ l ∈ S, distinctBlocks l.2)
    (dis : ∀ l ∈ S, ∀ b ∈ l.2, (↑b : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (suffixTime : 2*(p:ℝ)*duration S ≤ T) (suffixSize : p*(S.length+1) ≤ N)
    (hθ : 0 ≤ θ) (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
    (unitV : Vᴴ*V=1) (herm : ∀ j, (H j)ᴴ=H j) (support : ∀ j, H j ∈ algebra R (patch j))
    (hx : ∀ x, (onsite x)ᴴ=onsite x) (hy : ∀ y, (extra y)ᴴ=extra y)
    (size : ∀ j, (patch j).card ≤ q)
    (inc : ∀ x, (NativeSpinRates.siteChecks patch x).card ≤ d)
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
    let U := propagate (physicalSchedule (physicalPhase H ((∑ x, onsite x)+(∑ y, extra y))) S)
    let Wreal := Vᴴ*U τ*V
    let Wmesh := Vᴴ*meshPath H S τ*V
    let E := ∑ c, e c
    let c := T*(seedCap*(2*d) : ℕ)*(2*h)*Real.exp ((2*h)*(q*(2*d) : ℕ)*T*Real.exp μ)*Real.exp μ
    let raw := m*((2*p*(q*d*h)*(d*h))*δ+ε+κ)
    let budget := seedCap*(1+2*c)*(1-((1+(2*d)*q : ℕ):ℝ)*Real.exp (-μ))⁻¹*raw
    ‖Wrealᴴ*Diagonal.realDiag E*Wreal-Wmeshᴴ*Diagonal.realDiag E*Wmesh‖ ≤ 2*b₀*budget*τ ∧
      (∑ i, Real.exp (θ*E i)*‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Wreal ψ) i‖^2) ≤
        Real.exp (3*θ*b₀*budget*τ)*
          ∑ i, Real.exp (θ*E i)*‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Wmesh ψ) i‖^2 := by
  let Q := cut S τ
  have dT : duration Q=τ := cut_duration S τ hτ endτ
  have tm (l : ℝ × List (Finset J)) (hl : l ∈ Q) : 0 ≤ l.1 :=
    let ⟨_,_,_,h,_⟩ := cut_steps S τ times hτ l hl
    h
  have mw (l : ℝ × List (Finset J)) (hl : l ∈ Q) : l.1≤δ :=
    let ⟨j,hj,_,_,le⟩ := cut_steps S τ times hτ l hl
    le.trans (meshWidth j hj)
  have bc (l : ℝ × List (Finset J)) (hl : l ∈ Q) : l.2.length≤p := by
    obtain ⟨j,hj,eq,_,_⟩ := cut_steps S τ times hτ l hl
    rw [eq]
    exact blockCap j hj
  have pt (l : ℝ × List (Finset J)) (hl : l ∈ Q) : distinctBlocks l.2 := by
    obtain ⟨j,hj,eq,_,_⟩ := cut_steps S τ times hτ l hl
    rw [eq]
    exact partition j hj
  have pair (l : ℝ × List (Finset J)) (hl : l ∈ Q) (b : Finset J) (hb : b ∈ l.2) :
      (↑b : Set J).Pairwise (fun i j => Disjoint (patch i) (patch j)) := by
    obtain ⟨j,hj,eq,_,_⟩ := cut_steps S τ times hτ l hl
    exact dis j hj b (eq ▸ hb)
  have tBound : 2*(p:ℝ)*duration Q ≤ T := by
    rw [dT]
    exact (mul_le_mul_of_nonneg_left endτ (by positivity)).trans suffixTime
  have nBound : p*(Q.length+1) ≤ N :=
    (Nat.mul_le_mul_left p (Nat.add_le_add_right (cut_length S τ) 1)).trans suffixSize
  have out := collision_energy_transfer H Q onsite extra patch extraPatch checkPatch e V ψ
    p q d N seedCap b₀ tm mw bc pt pair tBound nBound hθ hT hh hμ unitV herm support hx hy size
    inc nonempty strength localX localY seedSize physSize he disorder rest decay checks low high checkInc small
  dsimp only at out
  rw [dT,show Q=cut S τ by rfl,physical_cut,mesh_cut] at out
  exact out

end
end MemoryProofs.PacketMeshPrefix

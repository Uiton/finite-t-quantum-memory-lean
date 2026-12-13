import MemoryProofs.PacketTiltExposure

namespace MemoryProofs.PacketExactExposure
open Matrix Set Thermal PacketHamiltonianVolterra PacketTiltExposure SpinWords
open scoped Classical Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {J R : Type*} [Fintype J] [Fintype R]

omit [Fintype J] in
/-- At a switch the active generator is the right-hand piece. At or
past the last switch the closed schedule has zero generator. -/
theorem active_layer (S : List (ℝ × Mat J)) (t : ℝ) :
    layerGenerator S t=0 ∨ ∃ l ∈ S,layerGenerator S t=l.2 := by
  induction S generalizing t with
  | nil => exact Or.inl rfl
  | cons l tail ih =>
    rcases l with ⟨d,A⟩
    by_cases hit : d≤t
    · rw [layerGenerator,if_pos hit]
      rcases ih (t-d) with zero | ⟨H,hH,eq⟩
      · exact Or.inl zero
      · exact Or.inr ⟨H,List.mem_cons_of_mem _ hH,eq⟩
    · exact Or.inr ⟨(d,A),by simp,by simp [layerGenerator,hit]⟩

/-- The actual joint stage product. One entrance is used for every
prefix, with the given physical durations and no generator
continuity condition across switches. -/
theorem exact_schedule_window (S : List (ℝ × Mat J)) (P : Mat J)
    (q : J → Prop) (e : J → ℝ) (θ E d c T : ℝ) (Y₀ : Matrix J R ℂ)
    (hθ : 0≤θ) (hd : 0≤d) (hc : 0≤c) (hP : Pᴴ=P) (pp : P*P=P)
    (shell : ∀ i,q i → E≤e i)
    (times : ∀ l∈S,0≤l.1) (herm : ∀ l∈S,l.2ᴴ=l.2)
    (factor : ∀ l∈S,P*l.2*(1-P)=P*l.2*CSSComponentCompression.selector q)
    (defect : ∀ l∈S,‖rotate e θ l.2-l.2‖≤d)
    (coupling : ∀ l∈S,‖P*l.2*CSSComponentCompression.selector q‖≤c) :
    let Y t := propagate S t*Y₀
    let k := c*Real.exp (d*T-θ*E)*‖EnergyExposure.tilt e θ*Y₀‖
    ∀ t∈Icc 0 T, ‖P*Y t‖≤‖P*Y₀‖+t*k ∧ (P*Y₀=0 → ‖P*Y t‖^2≤(t*k)^2) := by
  have f (t : ℝ) : (layerGenerator S t)ᴴ=layerGenerator S t ∧
      P*layerGenerator S t*(1-P)=P*layerGenerator S t*CSSComponentCompression.selector q ∧
      ‖rotate e θ (layerGenerator S t)-layerGenerator S t‖≤d ∧
      ‖P*layerGenerator S t*CSSComponentCompression.selector q‖≤c := by
    rcases active_layer S t with zero | ⟨l,hl,hl'⟩
    · rw [zero]
      simp [rotate,hd,hc]
    · rw [hl']
      exact ⟨herm l hl,factor l hl,defect l hl,coupling l hl⟩
  let F := scheduleFlow S times herm
  have out := defect_window (a:=0) (b:=T) (layerGenerator S) F P q e θ E d c Y₀
    hθ hd hc hP pp shell (fun t _ => (f t).1) (fun t _ => (f t).2.1)
    (fun t _ => (f t).2.2.1) (fun t _ => (f t).2.2.2)
  dsimp only at out ⊢
  change (∀ t∈Icc (0:ℝ) T, _) at out
  have init : propagate S 0*Y₀=Y₀ := by rw [propagate_start S times,Matrix.one_mul]
  simpa only [init,sub_zero,F,scheduleFlow] using out

end
end MemoryProofs.PacketExactExposure

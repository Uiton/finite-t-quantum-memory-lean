import MemoryProofs.PacketSpatialClosure
import MemoryProofs.PacketTilt
import MemoryProofs.NativeSpinRates

namespace MemoryProofs.PacketEnergyClosure
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketSupport
open MemoryProofs.PacketHamiltonianVolterra MemoryProofs.PacketContactGeometry
open MemoryProofs.PacketSpatialClosure
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 2000000

variable {J X K C Y : Type*} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
  [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C] [Fintype Y]

/-- The common check eigenbasis does not alter the norm or the incidence
bound of a letter supported on the physical region R. -/
theorem basis_local (V : Op X K) (unit : Vᴴ*V=1) (e : C → (X → K) → ℝ)
    (checkPatch : C → Finset X) (b₀ : ℕ)
    (checks : ∀ c, V*Diagonal.realDiag (e c)*Vᴴ ∈ algebra K (checkPatch c))
    (low : ∀ c i, 0 ≤ e c i) (high : ∀ c i, e c i ≤ 1)
    (inc : ∀ x, (NativeSpinRates.siteChecks checkPatch x).card ≤ b₀)
    (R : Finset X) (A : Op X K) (loc : A ∈ algebra K R) :
    ContourSpinCost.Local (∑ c, e c) (b₀*(R.card:ℝ)) (Vᴴ*A*V) := by
  have vu := mul_eq_one_comm.mp unit
  have eq : V*(Vᴴ*A*V)*Vᴴ = A := by
    calc _ = (V*Vᴴ)*A*(V*Vᴴ) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [vu,Matrix.one_mul,Matrix.mul_one]
  refine ContourSpinCost.local_of_checks e _ (NativeSpinRates.incidentChecks checkPatch R) low high ?_ ?_
  · exact NativeSpinRates.remote_from_support V unit e checkPatch R _ checks (eq.symm ▸ loc)
  · have h := NativeSpinRates.incident_count checkPatch R b₀ inc
    rw [mul_comm]
    exact_mod_cast h

omit [Fintype J] [DecidableEq J] in
private theorem observable_adj (H : J → Op X K) (S : List (ℝ × Finset J))
    (B : Op X K) (hB : Bᴴ=B) (T : ℝ) :
    (forwardObservable H S B T)ᴴ=forwardObservable H S B T := by
  simp only [forwardObservable,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    hB,Matrix.mul_assoc]

private theorem shell_adj (P : ℕ → Op X K) (h : ∀ k, (P k)ᴴ=P k) (k : ℕ) :
    (PacketDefect.shell P k)ᴴ=PacketDefect.shell P k := by
  cases k with
  | zero => exact h 0
  | succ k => simp only [PacketDefect.shell,Matrix.conjTranspose_sub,h]

omit [Fintype J] [DecidableEq J] in
/-- The right generator of the physical relative path, in the common check
basis, is the sum of the raw defects dressed by the actual suffix. -/
theorem relative_right_derivative (H : J → Op X K) (S : List (ℝ × Finset J))
    (C U : ℝ → Op X K) (F V G K₀ : Op X K) (B : Y → Op X K) (t T : ℝ)
    (unitF : Fᴴ*F=1) (unitC : (C t)ᴴ*C t=1) (unitV : Vᴴ*V=1)
    (herm : K₀ᴴ=K₀) (gap : G-K₀=∑ y, B y)
    (suffix : F*(C t)ᴴ=propagate (matrixSchedule H S id) T)
    (phys : HasDerivWithinAt U (((-Complex.I) • G)*U t) (Set.Ici t) t)
    (mesh : HasDerivWithinAt C (((-Complex.I) • K₀)*C t) (Set.Ici t) t) :
    let W r := Vᴴ*(F*(C r)ᴴ*U r)*V
    HasDerivWithinAt W ((Vᴴ*((-Complex.I) • ∑ y, forwardObservable H S (B y) T)*V)*W t)
      (Set.Ici t) t := by
  dsimp only
  have h := PacketDefect.relative_generator C U F G K₀ t unitF unitC herm phys mesh
  dsimp only at h
  have dressed : (F*(C t)ᴴ)*(G-K₀)*(F*(C t)ᴴ)ᴴ=∑ y, forwardObservable H S (B y) T := by
    rw [suffix,gap,Matrix.mul_sum,Matrix.sum_mul]
    rfl
  rw [dressed] at h
  have v := ((h.const_mul Vᴴ).mul_const V)
  have rel : (Vᴴ*((-Complex.I) • ∑ y, forwardObservable H S (B y) T)*V)*
      (Vᴴ*(F*(C t)ᴴ*U t)*V) =
      Vᴴ*(((-Complex.I) • ∑ y, forwardObservable H S (B y) T)*(F*(C t)ᴴ*U t))*V := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc V Vᴴ,mul_eq_one_comm.mp unitV,Matrix.one_mul]
  rw [rel]
  exact v

/-- Assemble both energy-transfer bounds from the spatial cut of each
dressed raw defect. Fixed shell indices are shared across the path even
when the active sets change with time. -/
theorem dressed_flow_energy_transfer (H : J → Op X K)
    (N : ℕ) (S : ℝ → {L : List (ℝ × Finset J) // L.length=N})
    (B : ℝ → Y → Op X K) (patch : J → Finset X) (seed : Y → Finset X)
    (s d seedCap b₀ : ℕ) (e : C → (X → K) → ℝ) (checkPatch : C → Finset X)
    (V : Op X K) (W : ℝ → Op X K) (ψ : EuclideanSpace ℂ (X → K))
    {a b θ T h μ m : ℝ} (hab : a ≤ b) (hθ : 0 ≤ θ)
    (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
    (unitV : Vᴴ*V=1) (unitW : ∀ t, (W t)ᴴ*W t=1)
    (cont : ContinuousOn W (Set.Icc a b))
    (herm : ∀ j, (H j)ᴴ=H j) (supported : ∀ j, H j ∈ algebra K (patch j))
    (size : ∀ j, (patch j).card ≤ s) (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d)
    (seedSize : ∀ y, (seed y).card ≤ seedCap) (nh : ∀ j, ‖H j‖ ≤ h)
    (decay : ((1+d*s : ℕ):ℝ)*Real.exp (-μ) < 1)
    (time : ∀ t ∈ Set.Ico a b, ∀ l ∈ (S t).val, 0 ≤ l.1)
    (dis : ∀ t ∈ Set.Ico a b, ∀ l ∈ (S t).val,
      (↑l.2 : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (localB : ∀ t ∈ Set.Ico a b, ∀ y, B t y ∈ algebra K (seed y))
    (hermB : ∀ t ∈ Set.Ico a b, ∀ y, (B t y)ᴴ=B t y)
    (raw : ∀ t ∈ Set.Ico a b, ∑ y, ‖B t y‖ ≤ m)
    (checks : ∀ c, V*Diagonal.realDiag (e c)*Vᴴ ∈ algebra K (checkPatch c))
    (low : ∀ c i, 0 ≤ e c i) (high : ∀ c i, e c i ≤ 1)
    (checkInc : ∀ x, (NativeSpinRates.siteChecks checkPatch x).card ≤ b₀)
    (small : θ*(b₀*(seedCap*(1+d*s)^N : ℕ)) ≤ 1)
    (flow : ∀ t ∈ Set.Ico a b, HasDerivWithinAt W
      ((Vᴴ*((-Complex.I) • ∑ y, forwardObservable H (S t).val (B t y) T)*V)*W t)
      (Set.Ici t) t) :
    let E := ∑ c, e c
    let c := T*(seedCap*d : ℕ)*(2*h)*Real.exp ((2*h)*(s*d : ℕ)*T*Real.exp μ)*Real.exp μ
    let budget := seedCap*(1+2*c)*(1-((1+d*s : ℕ):ℝ)*Real.exp (-μ))⁻¹*m
    ‖(W b)ᴴ*Diagonal.realDiag E*W b-(W a)ᴴ*Diagonal.realDiag E*W a‖ ≤ 2*b₀*budget*(b-a) ∧
      (∑ i, Real.exp (θ*E i)*‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (W b) ψ) i‖^2) ≤
        Real.exp (3*θ*b₀*budget*(b-a))*
          ∑ i, Real.exp (θ*E i)*‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (W a) ψ) i‖^2 := by
  dsimp only
  let E := ∑ c, e c
  let c := T*(seedCap*d : ℕ)*(2*h)*Real.exp ((2*h)*(s*d : ℕ)*T*Real.exp μ)*Real.exp μ
  let budget := seedCap*(1+2*c)*(1-((1+d*s : ℕ):ℝ)*Real.exp (-μ))⁻¹*m
  let L := Y × Fin (N+1)
  let R (z : L) := siteBall patch (seed z.1) z.2.val
  let A (t : ℝ) (z : L) := PacketDefect.shell
    (ballObservable H (S t).val (B t z.1) patch (seed z.1) T) z.2.val
  let D (t : ℝ) (z : L) := Vᴴ*A t z*V
  have spatial (t : ℝ) (ht : t ∈ Set.Ico a b) :
      (∑ z, A t z) = ∑ y, forwardObservable H (S t).val (B t y) T ∧
      (∀ z, A t z ∈ algebra K (R z) ∧ (R z).card ≤ seedCap*(1+d*s)^N) ∧
      (∑ z, (R z).card*‖A t z‖) ≤ budget := by
    have p := dressed_decomposition H (S t).val (B t) patch seed s d seedCap herm supported
      (localB t ht) (time t ht) (dis t ht) size inc seedSize hT hh hμ nh decay (raw t ht)
    dsimp only at p
    refine ⟨?_,?_,?_⟩
    · simpa only [A,L,Fintype.sum_prod_type,Fin.sum_univ_eq_sum_range,(S t).property] using p.1
    · rintro ⟨y,k⟩
      let j : Fin ((S t).val.length+1) := k.cast (congrArg (fun n : ℕ => n+1) (S t).property.symm)
      simpa only [j,A,R,(S t).property] using p.2.1 (y,j)
    · let f y k := ((siteBall patch (seed y) k).card : ℝ)*
          ‖PacketDefect.shell (ballObservable H (S t).val (B t y) patch (seed y) T) k‖
      have hm := p.2.2
      change (∑ z : Y × Fin ((S t).val.length+1), f z.1 z.2.val) ≤ budget at hm
      change (∑ z : L, f z.1 z.2.val) ≤ budget
      rw [Fintype.sum_prod_type] at hm ⊢
      simp_rw [Fin.sum_univ_eq_sum_range (f _),(S t).property] at hm ⊢
      exact hm
  have steps (t : ℝ) (ht : t ∈ Set.Ico a b) :
      HasDerivWithinAt W (PacketTilt.generator (D t)*W t) (Set.Ici t) t := by
    have gen : PacketTilt.generator (D t) =
        Vᴴ*((-Complex.I) • ∑ y, forwardObservable H (S t).val (B t y) T)*V := by
      unfold PacketTilt.generator D
      rw [← Matrix.sum_mul,← Matrix.mul_sum,Matrix.mul_smul,Matrix.smul_mul,(spatial t ht).1]
    rw [gen]
    exact flow t ht
  have adj (t : ℝ) (ht : t ∈ Set.Ico a b) (z : L) : (D t z)ᴴ=D t z := by
    have az : (A t z)ᴴ=A t z := shell_adj _ (fun _ => observable_adj _ _ _ (hermB t ht z.1) _) _
    simp only [D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,az,Matrix.mul_assoc]
  have loc (t : ℝ) (ht : t ∈ Set.Ico a b) (z : L) :
      ContourSpinCost.Local E (b₀*((R z).card:ℝ)) (D t z) :=
    basis_local V unitV e checkPatch b₀ checks low high checkInc _ _ ((spatial t ht).2.1 z).1
  have mass (t : ℝ) (ht : t ∈ Set.Ico a b) : (∑ z, (R z).card*‖D t z‖) ≤ budget := by
    have vu := mul_eq_one_comm.mp unitV
    simpa only [D,Sylvester.right_norm vu,
      Sylvester.left_norm (U := Vᴴ) (by simpa using vu)] using (spatial t ht).2.2
  have cap (z : L) : (R z).card ≤ seedCap*(1+d*s)^N :=
    (site_ball_size patch (seed z.1) s d z.2.val size inc).trans
      (Nat.mul_le_mul (seedSize z.1) (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ z.2.isLt)))
  have sm (z : L) : θ*(b₀*((R z).card:ℝ)) ≤ 1 := by
    refine le_trans ?_ small
    gcongr
    exact_mod_cast cap z
  refine ⟨PacketTilt.mean_transfer E D (fun z => (R z).card) W hab (Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) unitW cont steps adj loc mass,?_⟩
  have hmoment := PacketTilt.moment E D (fun z => (R z).card) W ψ hab hθ (Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) sm unitW cont steps adj loc mass
  simp only [map_mul,ContinuousLinearMap.mul_apply,PacketTilt.spectral_moment] at hmoment
  exact hmoment


/-- Specialize the dressed-flow transfer to the relative evolution of a
physical and a comparison propagator. -/
theorem dressed_energy_transfer (H : J → Op X K)
    (N : ℕ) (S : ℝ → {L : List (ℝ × Finset J) // L.length=N})
    (B : ℝ → Y → Op X K) (patch : J → Finset X) (seed : Y → Finset X)
    (s d seedCap b₀ : ℕ) (e : C → (X → K) → ℝ) (checkPatch : C → Finset X)
    (V F : Op X K) (C₀ U G K₀ : ℝ → Op X K) (ψ : EuclideanSpace ℂ (X → K))
    {a b θ T h μ m : ℝ} (hab : a ≤ b) (hθ : 0 ≤ θ)
    (hT : 0 ≤ T) (hh : 0 ≤ h) (hμ : 0 ≤ μ)
    (unitV : Vᴴ*V=1) (unitF : Fᴴ*F=1)
    (unitC : ∀ t, (C₀ t)ᴴ*C₀ t=1) (unitU : ∀ t, (U t)ᴴ*U t=1)
    (contC : ContinuousOn C₀ (Set.Icc a b)) (contU : ContinuousOn U (Set.Icc a b))
    (herm : ∀ j, (H j)ᴴ=H j) (supported : ∀ j, H j ∈ algebra K (patch j))
    (size : ∀ j, (patch j).card ≤ s) (inc : ∀ x, (univ.filter (fun j => x ∈ patch j)).card ≤ d)
    (seedSize : ∀ y, (seed y).card ≤ seedCap) (nh : ∀ j, ‖H j‖ ≤ h)
    (decay : ((1+d*s : ℕ):ℝ)*Real.exp (-μ) < 1)
    (time : ∀ t ∈ Set.Ico a b, ∀ l ∈ (S t).val, 0 ≤ l.1)
    (dis : ∀ t ∈ Set.Ico a b, ∀ l ∈ (S t).val,
      (↑l.2 : Set J).Pairwise (fun j k => Disjoint (patch j) (patch k)))
    (localB : ∀ t ∈ Set.Ico a b, ∀ y, B t y ∈ algebra K (seed y))
    (hermB : ∀ t ∈ Set.Ico a b, ∀ y, (B t y)ᴴ=B t y)
    (raw : ∀ t ∈ Set.Ico a b, ∑ y, ‖B t y‖ ≤ m)
    (checks : ∀ c, V*Diagonal.realDiag (e c)*Vᴴ ∈ algebra K (checkPatch c))
    (low : ∀ c i, 0 ≤ e c i) (high : ∀ c i, e c i ≤ 1)
    (checkInc : ∀ x, (NativeSpinRates.siteChecks checkPatch x).card ≤ b₀)
    (small : θ*(b₀*(seedCap*(1+d*s)^N : ℕ)) ≤ 1)
    (meshHerm : ∀ t ∈ Set.Ico a b, (K₀ t)ᴴ=K₀ t)
    (gap : ∀ t ∈ Set.Ico a b, G t-K₀ t=∑ y, B t y)
    (suffix : ∀ t ∈ Set.Ico a b, F*(C₀ t)ᴴ=propagate (matrixSchedule H (S t).val id) T)
    (phys : ∀ t ∈ Set.Ico a b, HasDerivWithinAt U (((-Complex.I) • G t)*U t) (Set.Ici t) t)
    (mesh : ∀ t ∈ Set.Ico a b, HasDerivWithinAt C₀ (((-Complex.I) • K₀ t)*C₀ t) (Set.Ici t) t) :
    let W t := Vᴴ*(F*(C₀ t)ᴴ*U t)*V
    let E := ∑ c, e c
    let c := T*(seedCap*d : ℕ)*(2*h)*Real.exp ((2*h)*(s*d : ℕ)*T*Real.exp μ)*Real.exp μ
    let budget := seedCap*(1+2*c)*(1-((1+d*s : ℕ):ℝ)*Real.exp (-μ))⁻¹*m
    ‖(W b)ᴴ*Diagonal.realDiag E*W b-(W a)ᴴ*Diagonal.realDiag E*W a‖ ≤ 2*b₀*budget*(b-a) ∧
      (∑ i, Real.exp (θ*E i)*‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (W b) ψ) i‖^2) ≤
        Real.exp (3*θ*b₀*budget*(b-a))*
          ∑ i, Real.exp (θ*E i)*‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (W a) ψ) i‖^2 := by
  dsimp only
  let W t := Vᴴ*(F*(C₀ t)ᴴ*U t)*V
  have gram (A B : Op X K) (ha : Aᴴ*A=1) (hb : Bᴴ*B=1) :
      (A*B)ᴴ*(A*B)=1 := by
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc (Bᴴ*Aᴴ) A,
      Matrix.mul_assoc Bᴴ Aᴴ A,ha,Matrix.mul_one,hb]
  have unitW (t : ℝ) : (W t)ᴴ*W t=1 := by
    have v : (Vᴴ)ᴴ*Vᴴ=1 := by
      simpa only [Matrix.conjTranspose_conjTranspose] using (mul_eq_one_comm.mp unitV)
    have q : ((C₀ t)ᴴ)ᴴ*(C₀ t)ᴴ=1 := by
      simpa only [Matrix.conjTranspose_conjTranspose] using (mul_eq_one_comm.mp (unitC t))
    exact gram _ _ (gram _ _ v (gram _ _ (gram _ _ unitF q) (unitU t))) unitV
  have cont : ContinuousOn W (Set.Icc a b) :=
    (continuousOn_const.mul ((continuousOn_const.mul
      (ContourIntegrals.adjoint.continuous.comp_continuousOn contC)).mul contU)).mul continuousOn_const
  exact dressed_flow_energy_transfer H N S B patch seed s d seedCap b₀ e checkPatch V W ψ
    hab hθ hT hh hμ unitV unitW cont herm supported size inc seedSize nh decay time dis localB hermB raw
    checks low high checkInc small (fun t ht =>
      relative_right_derivative H (S t).val C₀ U F V (G t) (K₀ t) (B t) t T unitF
        (unitC t) unitV (meshHerm t ht) (gap t ht) (suffix t ht) (phys t ht) (mesh t ht))

end
end MemoryProofs.PacketEnergyClosure

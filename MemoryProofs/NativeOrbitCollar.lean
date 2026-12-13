import MemoryProofs.NativeStripClosure
import MemoryProofs.ThermalHistories
import MemoryProofs.PurifiedCollar

namespace MemoryProofs.NativeOrbitCollar
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.PhysicalMoments MemoryProofs.PhysicalCNOT MemoryProofs.NativeCNOTWork
open MemoryProofs.PhysicalBank MemoryProofs.BranchExpansion
open scoped BigOperators Matrix.L2OpNorm Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 4400000

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The second Cauchy-Schwarz comparison uses the fourth power of the
actual Hermitian observable, on the same Gibbs state as both waits. -/
theorem exact_observable_quartic (H K X O : Mat I) (hH : Hᴴ=H) (hK : Kᴴ=K)
    (hX : X*Xᴴ=1) (hO : Oᴴ=O) (β Z : ℝ) (hZ : 0 < Z) (t₁ t₂ : ℝ) :
    let σ := equilibrium H β Z
    let out := push (evolution H t₂) (push X (push (evolution H t₁) K))
    (Thermal.expect out O)^4 ≤ (Thermal.expect (K^2) σ⁻¹)^2 *
      Thermal.expect ((push X σ)^2) σ⁻¹ * Thermal.expect σ (O^4) := by
  obtain ⟨S,hS⟩ := gibbs_factor H hH β Z hZ
  have inv : (state S)⁻¹=inverseState S := Matrix.inv_eq_right_inv (state_inverse S)
  have hW : (push X (state S))ᴴ=push X (state S) := by
    simp [push,state,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  dsimp only
  rw [← hS,inv,← petz_trace S K hK,← petz_trace S _ hW]
  exact double_cs S K X _ _ O hX (evolution_unitary H hH t₁) (evolution_unitary H hH t₂)
    (hS ▸ gibbs_stationary H hH β Z t₁) (hS ▸ gibbs_stationary H hH β Z t₂) hO

private theorem observable_fourth_nonneg (S : (Mat I)ˣ) (O : Mat I) (hO : Oᴴ=O) :
    0 ≤ Thermal.expect (state S) (O^4) := by
  have h2 : (O^2)ᴴ=O^2 := by simp [pow_two,Matrix.conjTranspose_mul,hO]
  have eq : (O^2)ᴴ*O^2=O^4 := by
    rw [h2,← pow_add]
  rw [← eq]
  exact PurifiedCollar.gram_observable (O^2) (S:Mat I)

private theorem fourth_root_bound {a s : ℝ} (hs : 0 ≤ s) (h : a^4 ≤ s) :
    |a| ≤ Real.sqrt (Real.sqrt s) := by
  have hroot : (Real.sqrt (Real.sqrt s))^4=s := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg s),Real.sq_sqrt hs]
  by_contra! bad
  have b := pow_lt_pow_left₀ bad (Real.sqrt_nonneg _) (by decide : (4:ℕ) ≠ 0)
  rw [hroot,show |a|^4=a^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,← pow_mul]] at b
  exact (not_lt_of_ge h b)

theorem exact_observable_bound (H K X O : Mat I) (hH : Hᴴ=H) (hK : Kᴴ=K)
    (hX : X*Xᴴ=1) (hO : Oᴴ=O) (β Z : ℝ) (hZ : 0 < Z) (t₁ t₂ : ℝ)
    (M ℓ₀ ℓP h B : ℝ)
    (first : Thermal.expect (K^2) (equilibrium H β Z)⁻¹ ≤ Real.exp (M*ℓ₀))
    (work : Thermal.expect ((push X (equilibrium H β Z))^2) (equilibrium H β Z)⁻¹ ≤ Real.exp (M*ℓP))
    (tail : Thermal.expect (equilibrium H β Z) (O^4) ≤ B*Real.exp (-h*M)) :
    |Thermal.expect (push (evolution H t₂) (push X (push (evolution H t₁) K))) O| ≤
      Real.sqrt (Real.sqrt B)*Real.exp (-(h-2*ℓ₀-ℓP)*M/4) := by
  obtain ⟨S,hS⟩ := gibbs_factor H hH β Z hZ
  have a : 0 ≤ Thermal.expect (K^2) (equilibrium H β Z)⁻¹ := by
    rw [← hS,Matrix.inv_eq_right_inv (state_inverse S),← petz_trace S K hK]
    exact hs_nonneg _
  have hw : (push X (state S))ᴴ=push X (state S) := by
    simp [push,state,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have b : 0 ≤ Thermal.expect ((push X (equilibrium H β Z))^2) (equilibrium H β Z)⁻¹ := by
    rw [← hS,Matrix.inv_eq_right_inv (state_inverse S),← petz_trace S _ hw]
    exact hs_nonneg _
  have q : 0 ≤ Thermal.expect (equilibrium H β Z) (O^4) := hS ▸ observable_fourth_nonneg S O hO
  have B₀ : 0 ≤ B := nonneg_of_mul_nonneg_left (q.trans tail) (Real.exp_pos _)
  have quartic := (exact_observable_quartic H K X O hH hK hX hO β Z hZ t₁ t₂).trans
    (mul_le_mul (mul_le_mul (pow_le_pow_left₀ a first 2) work b (sq_nonneg _))
      tail q (by positivity))
  let r := Real.sqrt (Real.sqrt B)*Real.exp (-(h-2*ℓ₀-ℓP)*M/4)
  have r₄ : r^4=(Real.exp (M*ℓ₀))^2*Real.exp (M*ℓP)*(B*Real.exp (-h*M)) := by
    unfold r
    rw [mul_pow,show (Real.sqrt (Real.sqrt B))^4=B by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt B₀]]
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← mul_assoc _ B _,mul_comm _ B, mul_assoc B,
      ← Real.exp_add,← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [← r₄] at quartic
  have rr := fourth_root_bound (by positivity : 0 ≤ r^4) quartic
  rwa [show r^4=(r^2)^2 by ring,Real.sqrt_sq (sq_nonneg r),Real.sqrt_sq (by positivity : 0 ≤ r)] at rr

variable {A F C J : Type*} [Fintype A] [Fintype F] [DecidableEq F] [Fintype C]
  [DecidableEq C] [Fintype J]

omit [Fintype F] [DecidableEq F] [DecidableEq C] in
/-- The minimum of the disordered spin spectrum is available directly in
the finite hardware, independently of the chosen bare code vector. -/
theorem exists_ground (D : Hardware I A F C J) :
    ∃ a : Space I, ∀ i, D.spinHamiltonian_hermitian.eigenvalues a ≤
      D.spinHamiltonian_hermitian.eigenvalues i := by
  obtain ⟨a,_,h⟩ := Finset.exists_min_image univ D.spinHamiltonian_hermitian.eigenvalues Finset.univ_nonempty
  exact ⟨a,fun i => h i (mem_univ _)⟩

omit [Fintype A] [DecidableEq C] in
theorem pinned_zero (D : Hardware I A F C J) (μ : F → Measure ℝ)
    (u : Params) (m k : ℕ) (j : F) (r : ℝ) :
    D.pinnedEnergyCollar μ u m k j r 0=D.energyCollar u m k := by
  simp [Hardware.pinnedEnergyCollar]

omit [Fintype A] [DecidableEq C] in
theorem pinned_hermitian (D : Hardware I A F C J)
    (μ : F → Measure ℝ) (u : Params) (m k : ℕ) (j : F) (r : ℝ) (p : ℕ) :
    (D.pinnedEnergyCollar μ u m k j r p)ᴴ=D.pinnedEnergyCollar μ u m k j r p := by
  rw [NativeStripSamples.hardware_pinned_observable,CarrierSwap.adj_tensor,Matrix.conjTranspose_pow]
  let z : ℂ := ⟨0,r⟩
  let L := free F m (k+1)
  let B := insertion μ u.β m (k+1) j
  have hz : star z = -z := ThermalHistories.imag_star rfl
  have hL : L.IsHermitian := ThermalHistories.free_herm (m,k)
  have herm : (B z)ᴴ=B z := by
    change (insertion μ u.β m (k+1) j z)ᴴ=insertion μ u.β m (k+1) j z
    rw [← PhysicalBank.rotate μ u.β m (k+1) j z,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      ThermalHistories.heat_adj _ hL,ThermalHistories.heat_adj _ hL,star_neg,hz,neg_neg,
      PhysicalBank.bare_hermitian,Matrix.mul_assoc]
  let f (i : Space I) := if u.b*u.M ≤ (∑ c, D.e c i) then (1:ℝ) else 0
  have Q : (Diagonal.realDiag f).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ (f i:ℂ)
    unfold f
    split <;> simp
  change (Diagonal.realDiag f)ᴴ ⊗ₖ ((B z)ᴴ^p) = Diagonal.realDiag f ⊗ₖ ((B z)^p)
  rw [Q.isHermitian.eq,herm]

omit [Fintype A] [DecidableEq C] in
theorem pinned_power (D : Hardware I A F C J)
    (μ : F → Measure ℝ) (u : Params) (m k : ℕ) (j : F) (r : ℝ) (p n : ℕ) (hn : 0 < n) :
    (D.pinnedEnergyCollar μ u m k j r p)^n=D.pinnedEnergyCollar μ u m k j r (p*n) := by
  rw [NativeStripSamples.hardware_pinned_observable,NativeStripSamples.hardware_pinned_observable]
  let f (i : Space I) := if u.b*u.M ≤ (∑ c, D.e c i) then (1:ℝ) else 0
  let Q := Diagonal.realDiag f
  let B := insertion μ u.β m (k+1) j ⟨0,r⟩
  have q2 : Q^2=Q := by
    unfold Q Diagonal.realDiag
    rw [pow_two,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    unfold f
    split <;> simp
  have qn : Q^n=Q := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    subst n
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ,ih (Nat.succ_pos _),← pow_two,q2]
  have tensor (n : ℕ) : (Q ⊗ₖ (B^p))^n=(Q^n) ⊗ₖ ((B^p)^n) := by
    induction n with
    | zero => simp [Matrix.one_kronecker_one]
    | succ n ih => rw [pow_succ,ih,pow_succ Q,pow_succ (B^p),Matrix.mul_kronecker_mul]
  change (Q ⊗ₖ (B^p))^n=Q ⊗ₖ (B^(p*n))
  rw [tensor,qn,pow_mul]


omit [Fintype A] [DecidableEq C] in
/-- The pinned insertion norm on an unmodified purification carrier equals
the higher pinned observable on its joint density. At one pin this is the
squared field norm needed by the local swap commutator. -/
theorem pinned_carrier_mass (D : Hardware I A F C J)
    (μ : F → Measure ℝ) (u : Params) (m k : ℕ) (j : F) (r : ℝ) (p : ℕ)
    (T : Mat (Space I × Config F m (k+1))) :
    hs (D.pinnedEnergyCollar μ u m k j r p*T) =
      Thermal.expect (PurifiedCollar.density T) (D.pinnedEnergyCollar μ u m k j r (p*2)) := by
  let O := D.pinnedEnergyCollar μ u m k j r p
  have op : Oᴴ*O=D.pinnedEnergyCollar μ u m k j r (p*2) := by
    rw [show Oᴴ=O from pinned_hermitian D μ u m k j r p,← pow_two]
    exact pinned_power D μ u m k j r p 2 (by decide)
  rw [← op,← hs_trace]
  unfold Thermal.expect PurifiedCollar.density
  apply congrArg Complex.re
  calc
    _ = ((Tᴴ*(Oᴴ*O))*T).trace := by
      apply congrArg Matrix.trace
      simp [O,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm _ T,Matrix.mul_assoc]

/-- Gaussian Store--CNOT--Store on the same finite joint Hamiltonian.
In physical mode the full pulse is propagated up to τ. In moving mode
the time parameter selects an intermediate pulse point. Taking p=0
gives the collar probability, and p=2 uses the eighth field moment. -/
theorem native_observable_orbit (D : Hardware I A F C J) (μ : F → Measure ℝ)
    [∀ j, IsFiniteMeasure (μ j)] (u : Params) (m k : ℕ)
    (spec : PulseBath.Spectrum μ u.β u.v₂) (bath : ReverseWords.Bath μ u.β u.vβ)
    (hv : 0 ≤ u.v) (mass : ∀ j, (μ j).real Set.univ ≤ u.v)
    (aCode : Space I) (code : (∑ c, D.e c aCode)=0)
    (size : u.M=2*Fintype.card I) (siteCount : Fintype.card A=u.M)
    (fieldCount : Fintype.card F=3*u.M) (degree : u.q=D.q) (spread : u.d₀=2*D.width)
    (singleSite : ∀ l, (D.sitePatch l).card ≤ 1) (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g)
    (disorder : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g)
    (gamma : u.γ*u.q ≤ u.b/2) (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (hz : 1 ≤ u.z) (lb : 0 ≤ u.Lb) (hτ : 0 < u.τ)
    (η : Mat (Space I)) (pos : η.PosSemidef) (one : η.trace.re=1)
    (clean : η*(∑ c, Diagonal.realDiag (D.e c))=0)
    (physical : Bool) (s : ℝ) (hs : 0 ≤ s) (hsτ : s ≤ u.τ)
    (t₁ t₂ : ℝ) (j : F) (r : ℝ) (p : ℕ) :
    let P := D.finiteChip μ u.β u.τ m k
    let K := CleanPetz.prepared (J := F) η u.β m (k+1)
    let X := if physical then P.U u.τ else P.R s
    let O := D.pinnedEnergyCollar μ u m k j r p
    let bound := 2*PinnedWick.shifted u.v (u.z*u.β*u.g*u.v) (p*4)
    |Thermal.expect (push (evolution P.H t₂) (push X (push (evolution P.H t₁) K))) O| ≤
      Real.sqrt (Real.sqrt bound)*Real.exp (-(u.h-2*u.c-u.w)*u.M/4) := by
  dsimp only
  let P := D.finiteChip μ u.β u.τ m k
  let t := if physical then u.τ else s
  have ht : 0 ≤ t := by unfold t; split <;> first | exact hs | exact hτ.le
  have tend : t ≤ u.τ := by unfold t; split <;> first | exact hsτ | exact le_rfl
  have finish : physical=true → t=u.τ := by intro h; simp [t,h]
  have eq : P.X physical t = (if physical then P.U u.τ else P.R s) := by
    cases physical
    · simpa [t] using P.moving_X s
    · simpa [t] using P.physical_X (D.finiteChip_drive_hermitian μ u.β u.τ m k) u.τ
  rw [← eq]
  obtain ⟨a₀,ground⟩ := exists_ground D
  have moment := NativeStripClosure.native_pinned_moment D μ u m k a₀ aCode ground code siteCount
    fieldCount size degree singleSite ep gp disorder field gamma spec.beta hT hTβ hv mass hz lb j r (p*4)
  rw [← pinned_power D μ u m k j r p 4 (by decide)] at moment
  exact exact_observable_bound P.H _ (P.X physical t) _ (D.finiteChip_hermitian μ u.β u.τ m k).eq
    (CleanPetz.prepared_hermitian η pos.isHermitian u.β m (k+1)).eq
    (D.finiteChip_X_unitary μ u.β u.τ m k physical t)
    (pinned_hermitian D μ u m k j r p) u.β (ProtocolMoments.partition P u.β)
    (D.finite_partition_pos μ u.β u.τ m k aCode) t₁ t₂ u.M u.c u.w u.h _
    (D.native_clean_moment μ u bath hv mass gp j m k size siteCount fieldCount degree singleSite
      disorder field η pos one clean)
    (D.native_work_moment μ u spec j m k size siteCount fieldCount degree spread ep gp lb disorder field
      hτ physical ht tend finish aCode code) moment

end
end MemoryProofs.NativeOrbitCollar

import MemoryProofs.NativeStripSpin
import MemoryProofs.NativeStripCount

namespace MemoryProofs.NativeStripClosure
open Matrix Finset MeasureTheory MemoryProofs.Thermal
open MemoryProofs.ProtocolMoments MemoryProofs.MomentEstimates MemoryProofs.NativeStripSamples
open MemoryProofs.NativeStripSpin MemoryProofs.NativeStripCount MemoryProofs.BranchExpansion
open MemoryProofs.PhysicalMoments MemoryProofs.PhysicalCNOT MemoryProofs.NativeCNOTWork
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
set_option maxHeartbeats 1800000

variable {I A F C J : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J]

omit [Fintype F] in
private theorem word_nonneg {v : ℝ} (hv : 0 ≤ v) :
    ∀ n (w : Fin n → F), 0 ≤ Wick.word (Wick.equalLabel v) n w
  | 0,w => by simp [Wick.word]
  | 1,w => by simp [Wick.word]
  | n+2,w => by
    rw [Wick.word]
    exact sum_nonneg (fun i _ => mul_nonneg (by unfold Wick.equalLabel; split <;> positivity)
      (word_nonneg hv n _))

omit [Fintype F] in
private theorem pinned_nonneg {v : ℝ} (hv : 0 ≤ v) (j : F) :
    ∀ p n (w : Fin n → F), 0 ≤ PinnedWick.pinned (Wick.equalLabel v) j p n w
  | 0,n,w => word_nonneg hv n w
  | 1,0,w => by simp [PinnedWick.pinned]
  | 1,n+1,w => by
    rw [PinnedWick.pinned]
    apply sum_nonneg
    intro a _
    exact mul_nonneg (by unfold Wick.equalLabel; split <;> positivity) (pinned_nonneg hv j 0 n _)
  | p+2,0,w => by
    simp only [PinnedWick.pinned,Wick.equalLabel,if_true]
    exact mul_nonneg (by positivity) (pinned_nonneg hv j p 0 w)
  | p+2,n+1,w => by
    simp only [PinnedWick.pinned,Wick.equalLabel,if_true]
    apply add_nonneg (mul_nonneg (by positivity) (pinned_nonneg hv j p (n+1) w))
    exact sum_nonneg (fun a _ => mul_nonneg (by split <;> positivity) (pinned_nonneg hv j (p+1) n _))

/-- The short and long Gaussian coefficient bounds now follow for the
same joint Hamiltonian, normalization and observation used by S9. -/
theorem native_strip_bounds (D : Hardware I A F C J) (μ : F → Measure ℝ)
    [∀ j, IsFiniteMeasure (μ j)] (u : Params) (m k : ℕ)
    (a₀ aCode : Space I) (ground : ∀ i, D.spinHamiltonian_hermitian.eigenvalues a₀ ≤
      D.spinHamiltonian_hermitian.eigenvalues i) (code : (∑ c, D.e c aCode)=0)
    (siteCount : Fintype.card A=u.M) (fieldCount : Fintype.card F=3*u.M)
    (size : u.M=2*Fintype.card I) (degree : u.q=D.q)
    (singleSite : ∀ l, (D.sitePatch l).card ≤ 1) (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g)
    (disorder : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g)
    (gamma : u.γ*u.q ≤ u.b/2) (hb : 0 < u.β) (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (hv : 0 ≤ u.v) (mass : ∀ j, (μ j).real Set.univ ≤ u.v) (j : F) (r : ℝ) (p : ℕ) :
    D.StripBounds μ u m k a₀ (D.pinnedEnergyCollar μ u m k j r p) p hT hTβ := by
  classical
  let P := D.finiteChip μ u.β u.τ m k
  let Z := D.shiftedBathZ u.β m k a₀
  let O := D.pinnedEnergyCollar μ u m k j r p
  let E := strip P O u.β u.T hT hTβ
  let R (short : Bool) := (2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε)*
    (if short then Real.exp (-u.M*(u.T*u.b/2)) else 1)
  let W := weight (A := A) u.β u.T u.ε u.g u.v j p
  have Rpos (s : Bool) : 0 ≤ R s := by unfold R; split <;> positivity
  have Wpos (w : Strip A F) : 0 ≤ W w := by
    have wp := pinned_nonneg hv j p (labels w).length (labels w).get
    have T₁ := sub_nonneg.mpr hTβ
    unfold W weight stripVolume coeff pinnedWeight
    positivity
  have allOrder (s : Set (Strip A F)) (short : Bool)
      (ls : ∀ w ∈ s, short=true → w ∈ ProtocolMoments.low u) (i n : ℕ) :
      ‖(part E s).byOrder (fun a => stripDegree a.val) Z i n‖≤
        R short * envelope u.M u.v (u.M*u.T*u.ε) (u.β*u.g) p i n := by
    let F₀ := TotalFiber A F i n
    let L := (fun a : s => stripDegree a.val) ⁻¹' {(i,n)}
    let map : L ↪ F₀ :=
      ⟨fun w => ⟨w.val.val,w.property⟩,by
        intro a b h
        exact Subtype.ext (Subtype.ext (congrArg (fun x : F₀ => x.val) h))⟩
    letI : Fintype L := Fintype.ofInjective map map.injective
    have coeffBound (w : L) : ‖(E.term w.val.val).trace/(Z:ℂ)‖ ≤ R short * W w.val.val := by
      have bound := hardware_collar_coefficient D μ u m k a₀ j r p hb hT hTβ hv mass w.val.val
        (R := R short*(u.ε^(stripDegree w.val.val).1*u.g^(stripDegree w.val.val).2))
        (mul_nonneg (Rpos short) (by positivity))
        (fun a b ha hb => hardware_shifted_spin D u a₀ aCode ground code siteCount size degree singleSite gp
          disorder field gamma hT hTβ w.val.val short (ls _ w.val.property) a b ha hb)
      dsimp only at bound
      exact bound.trans_eq (by unfold W weight; ring)
    change ‖∑' w : L, (E.term w.val.val).trace/(Z:ℂ)‖ ≤ _
    rw [tsum_fintype]
    refine (norm_sum_le ..).trans ((sum_le_sum (fun w _ => coeffBound w)).trans ?_)
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Rpos short)
    have h : (∑ w : L, W w.val.val) ≤ ∑ w : F₀, W w.val := by
      change (∑ w : L, W (map w).val) ≤ _
      calc
        _ = ∑ w ∈ (univ : Finset L).map map, W w.val := by rw [Finset.sum_map]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => Wpos w.val)
    have total := total_order (A := A) u.β u.T u.ε u.g u.v j p i n
    rw [tsum_fintype] at total
    change (∑ w : F₀, W w.val) = _ at total
    rw [total] at h
    rw [siteCount,fieldCount,Nat.cast_mul,Nat.cast_ofNat,mul_comm u.T (u.M:ℝ)] at h
    simpa only [envelope,mul_assoc] using h
  constructor
  · intro i n
    have p := allOrder (ProtocolMoments.low u) true (fun _ hw _ => hw) i n
    simpa only [lowOrders,P,Z,O,E,R,if_pos rfl] using p
  · intro i n
    have p := allOrder (ProtocolMoments.low u)ᶜ false (fun _ _ h => Bool.false_ne_true h |>.elim) i n
    simpa only [highOrders,P,Z,O,E,R,if_neg Bool.false_ne_true,mul_one] using p


/-- Finite-cutoff Gaussian equilibrium collar moments with the two
strip coefficient estimates supplied internally. -/
theorem native_pinned_moment (D : Hardware I A F C J) (μ : F → Measure ℝ)
    [∀ j, IsFiniteMeasure (μ j)] (u : Params) (m k : ℕ)
    (a₀ aCode : Space I) (ground : ∀ i, D.spinHamiltonian_hermitian.eigenvalues a₀ ≤
      D.spinHamiltonian_hermitian.eigenvalues i) (code : (∑ c, D.e c aCode)=0)
    (siteCount : Fintype.card A=u.M) (fieldCount : Fintype.card F=3*u.M)
    (size : u.M=2*Fintype.card I) (degree : u.q=D.q)
    (singleSite : ∀ l, (D.sitePatch l).card ≤ 1) (ep : 0 ≤ u.ε) (gp : 0 ≤ u.g)
    (disorder : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g)
    (gamma : u.γ*u.q ≤ u.b/2) (hb : 0 < u.β) (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (hv : 0 ≤ u.v) (mass : ∀ j, (μ j).real Set.univ ≤ u.v)
    (hz : 1 ≤ u.z) (lb : 0 ≤ u.Lb) (j : F) (r : ℝ) (p : ℕ) :
    let P := D.finiteChip μ u.β u.τ m k
    Thermal.expect (Gibbs.equilibrium P.H u.β (ProtocolMoments.partition P u.β))
      (D.pinnedEnergyCollar μ u m k j r p) ≤
      2*PinnedWick.shifted u.v (u.z*u.β*u.g*u.v) p*Real.exp (-u.h*u.M) :=
  D.native_pinned_collar μ u m k a₀ j r p hT hTβ hz hv ep gp lb
    (native_strip_bounds D μ u m k a₀ aCode ground code siteCount fieldCount size degree
      singleSite ep gp disorder field gamma hb hT hTβ hv mass j r p)

end
end MemoryProofs.NativeStripClosure

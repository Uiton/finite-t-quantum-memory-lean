import MemoryProofs.PacketDecodedSupport
import MemoryProofs.PacketOrbitReturn

namespace MemoryProofs.PacketProbability
open Matrix Finset MemoryProofs.Thermal MemoryProofs.TensorDynamics
open MemoryProofs.PacketOrbitReturn (pureDensity upperBand born born_upper_band)
open scoped BigOperators Matrix.L2OpNorm Kronecker ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

variable {X A L : Type*} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]

omit [DecidableEq X] in
/-- A uniform Born tail for unit columns gives an operator-norm bound,
without summing over the logical input dimension. -/
theorem norm_of_unit_test (C : Matrix X L ℂ) (p : ℝ) (hp : 0≤p)
    (tails : ∀ v : EuclideanSpace ℂ L, ‖v‖=1 →
      ‖(WithLp.equiv 2 _).symm (C *ᵥ (fun i => v i))‖^2 ≤ p) :
    ‖C‖≤Real.sqrt p := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  change ‖(WithLp.equiv 2 _).symm (C *ᵥ (fun i => v i))‖≤Real.sqrt p*‖v‖
  by_cases h : v=0
  · subst v
    change ‖(WithLp.equiv 2 _).symm (C *ᵥ (0 : L → ℂ))‖≤Real.sqrt p*‖(0 : EuclideanSpace ℂ L)‖
    rw [Matrix.mulVec_zero]
    change ‖(0 : EuclideanSpace ℂ X)‖≤Real.sqrt p*‖(0 : EuclideanSpace ℂ L)‖
    simp
  let q : ℂ := (‖v‖:ℂ)
  have hq : q≠0 := by
    change (‖v‖:ℂ)≠0
    exact_mod_cast (norm_ne_zero_iff.mpr h)
  let u := q⁻¹ • v
  have hu : ‖u‖=1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have vu : v=q • u := by simp [u,smul_smul,hq]
  have mass := tails u hu
  have au : ‖(WithLp.equiv 2 _).symm (C *ᵥ (fun i => u i))‖≤Real.sqrt p := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg p)
    rwa [Real.sq_sqrt hp]
  conv_lhs => rw [vu]
  calc
    _ = ‖q‖*‖(WithLp.equiv 2 _).symm (C *ᵥ (fun i => u i))‖ := by
      have eq : (WithLp.equiv 2 _).symm (C *ᵥ (fun i => (q • u) i)) =
          q • (WithLp.equiv 2 _).symm (C *ᵥ (fun i => u i)) := by
        apply WithLp.equiv 2 _ |>.injective
        simp only [Equiv.apply_symm_apply]
        ext i
        change (C *ᵥ (q • fun j => u j)) i=(q • (C *ᵥ fun j => u j)) i
        rw [Matrix.mulVec_smul]
      rw [eq,norm_smul]
    _ ≤ ‖q‖*Real.sqrt p := mul_le_mul_of_nonneg_left au (norm_nonneg _)
    _ = Real.sqrt p*‖v‖ := by rw [mul_comm,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

/-- For a high-band orthogonal projection, its projected norm squared
is exactly the associated quantum probability. -/
theorem norm_upper_band (W : Mat X) (v : EuclideanSpace ℂ X)
    (e : X → ℝ) (cut : ℝ) :
    ‖(WithLp.equiv 2 _).symm ((upperBand e cut*W) *ᵥ (fun i => v i))‖^2 =
      Thermal.expect (push W (pureDensity v)) (upperBand e cut) := by
  rw [born_upper_band,PiLp.norm_sq_eq_of_L2]
  apply sum_congr rfl
  intro i _
  change ‖((upperBand e cut*W) *ᵥ (fun j => v j)) i‖^2 =
    if cut < e i then ‖(W *ᵥ (fun j => v j)) i‖^2 else 0
  rw [← Matrix.mulVec_mulVec]
  by_cases h : cut<e i <;> simp [upperBand,Diagonal.realDiag,Matrix.mulVec_diagonal,h]

/-- Square-root conversion from the finite spectral probability estimate
to a bound on the corresponding unsafe rectangular column. -/
theorem upper_band_amplitude (W : Mat X) (C : Matrix X L ℂ)
    (e : X → ℝ) (cut p : ℝ) (hp : 0≤p)
    (tails : ∀ v : EuclideanSpace ℂ L, ‖v‖=1 →
      Thermal.expect (push W (pureDensity ((WithLp.equiv 2 _).symm (C *ᵥ (fun i => v i)))))
        (upperBand e cut)≤p) :
    ‖upperBand e cut*(W*C)‖≤Real.sqrt p := by
  apply norm_of_unit_test _ p hp
  intro v hv
  rw [← Matrix.mul_assoc,← Matrix.mulVec_mulVec,norm_upper_band]
  exact tails v hv

/-- The marginal of a pure joint carrier, retaining all correlations on
the retained register and summing just the discarded coordinate. -/
def marginal (v : EuclideanSpace ℂ (X × A)) : Mat X :=
  ∑ a : A, pureDensity ((WithLp.equiv 2 _).symm (fun i : X => v (i,a)))

omit [Fintype X] [DecidableEq X] [DecidableEq A] in
theorem marginal_entry (v : EuclideanSpace ℂ (X × A)) (i j : X) :
    marginal v i j=∑ a : A, v (i,a)*conj (v (j,a)) := by
  simp [marginal,pureDensity,Matrix.vecMulVec,Matrix.sum_apply]

/-- An idle auxiliary factor can be discarded before or after system
evolution for purposes of a high-band population bound. -/
theorem lifted_band_probability (W : Mat X) (v : EuclideanSpace ℂ (X × A))
    (e : X → ℝ) (cut : ℝ) :
    Thermal.expect (push (system A W) (pureDensity v))
      (upperBand (fun i : X × A => e i.1) cut)=
      Thermal.expect (push W (marginal v)) (upperBand e cut) := by
  rw [born_upper_band,Fintype.sum_prod_type]
  have traceSum : ∀ (V : A → Mat X) (O : Mat X),
      Thermal.expect (push W (∑ a, V a)) O=∑ a, Thermal.expect (push W (V a)) O := by
    intro V O
    simp [Thermal.expect,push,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  rw [marginal,traceSum]
  simp_rw [born_upper_band]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  congr 1
  have coord : ((system A W) *ᵥ (fun j : X × A => v j)) (i,a) =
      (W *ᵥ (fun j : X => v (j,a))) i := by
    simp [system,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,
      Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
  exact congrArg (fun x : ℂ => ‖x‖^2) coord

/-- A mixed-state tail for the reduced input therefore bounds the actual
purification column in Euclidean operator norm. -/
theorem lifted_band_amplitude (W : Mat X) (C : Matrix (X × A) L ℂ)
    (e : X → ℝ) (cut p : ℝ) (hp : 0≤p)
    (tails : ∀ v : EuclideanSpace ℂ L, ‖v‖=1 →
      Thermal.expect (push W (marginal ((WithLp.equiv 2 _).symm (C *ᵥ (fun i => v i)))))
        (upperBand e cut)≤p) :
    ‖upperBand (fun i : X × A => e i.1) cut*(system A W*C)‖≤Real.sqrt p := by
  apply upper_band_amplitude (system A W) C _ cut p hp
  intro v hv
  rw [lifted_band_probability]
  exact tails v hv

section Decoded
open MemoryProofs.PacketDecodedSupport MemoryProofs.PacketSupport MemoryProofs.DecodedHold
open MemoryProofs.SafeSwap MemoryProofs.CarrierSwap
open MemoryProofs.PacketProtocolPath MemoryProofs.PacketMeshClosure MemoryProofs.PacketHamiltonianVolterra
open MemoryProofs.CSSDecodedPauli (raw)

variable {I J S T : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [AddCommGroup S] [AddCommGroup T]
local notation "Bath" => (J → Bool)
local notation "DChip" => (L × Gauge S T Bath)

omit [DecidableEq J] [Fintype L] [Fintype S] [Fintype T] [AddCommGroup S] [AddCommGroup T] in
/-- The low-energy decoder mask and the physical high-band spectral test
are complementary in decoded coordinates, including the logical spectator. -/
theorem decoder_band (E : S × T → ℝ) (cut : ℝ) :
    (1:Mat (L × DChip))-lift L ((1:Mat L) ⊗ₖ safeGauge (B := Bath) (fun s => E s≤cut)) =
      upperBand (fun i : L × DChip => E i.2.2.1) cut := by
  classical
  rw [safe_input_diagonal]
  ext ⟨a,i,s,b⟩ ⟨a',j,t,c⟩
  by_cases ha : a=a' <;> by_cases hj : (i,s,b)=(j,t,c) <;> by_cases hs : E t≤cut <;>
    simp [lift,Matrix.one_apply,Matrix.kronecker_apply,Matrix.diagonal_apply,upperBand,
      Diagonal.realDiag,ha,hj,hs,not_lt_of_ge,lt_of_not_ge]

/-- The uniformly bounded pure-state collar probability on the exact
decoded hold gives the decoded logical swap estimate. -/
theorem schedule_twist_from_tail {K Y : Type*} [Fintype K] [DecidableEq K] [Fintype Y]
    (U : Matrix (I → Bool) (Chip L S T) ℂ)
    (unit : Uᴴ*U=1) (onto : U*Uᴴ=1)
    (hx : I → S) (hz : I → T) (r R : ℝ)
    (corr : Corrects (CSSFrame.decoded U raw) hx hz R)
    (E : S × T → ℝ) (cut : ℝ) (live : ∀ s, E s≤cut → Safe hx hz r s)
    (base : L) (G : Mat L) (unitG : Gᴴ*G=1) (patch : K ⊕ Y → Finset (I ⊕ J))
    (small : ∀ k, r+((patch k).card:ℝ)<R)
    (H : K → Op (I ⊕ J) Bool) (V : Y → Op (I ⊕ J) Bool)
    (hH : ∀ k, (H k)ᴴ=H k) (hV : ∀ y, (V y)ᴴ=V y)
    (suppH : ∀ k, H k ∈ algebra Bool (patch (.inl k)))
    (suppV : ∀ y, V y ∈ algebra Bool (patch (.inr y)))
    (packets : Mesh K) (times : ∀ l ∈ packets, 0 ≤ l.1)
    (C : Matrix (L × DChip) L ℂ) (h p : ℝ) (hh : 0≤h) (hp : 0≤p) :
    let sched := physicalSchedule (physicalPhase H (∑ y, V y)) packets
    let W s := lift L (jointDecoder U (propagate sched s))
    (∀ s ∈ Set.Ico 0 (duration packets), ∀ v : EuclideanSpace ℂ L, ‖v‖=1 →
      Thermal.expect (push (W s) (pureDensity ((WithLp.equiv 2 _).symm (C *ᵥ (fun i => v i)))))
        (upperBand (fun i : L × DChip => E i.2.2.1) cut)≤p) →
    (∀ s ∈ Set.Ico 0 (duration packets), ‖lift L (jointDecoder U (layerGenerator sched s))‖≤h) →
    ‖(W (duration packets)*twist G-twist G*W (duration packets))*C‖≤
      2*h*Real.sqrt p*duration packets := by
  intro sched W tails strength
  have normG : ‖twist (B := Gauge S T Bath) G‖≤1 := by
    apply opnorm_of_gram _ (twist_unit G unitG _)
    change (Gᴴ)ᴴ*Gᴴ=1
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp unitG
  apply physical_schedule_twist U unit onto hx hz r R corr (fun s => E s≤cut) live base G
    patch small H V hH hV suppH suppV packets times C h (Real.sqrt p) hh normG _ strength
  intro s hs
  rw [decoder_band E cut]
  exact upper_band_amplitude (W s) C _ cut p hp (tails s hs)

end Decoded
end
end MemoryProofs.PacketProbability

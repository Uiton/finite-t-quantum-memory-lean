import MemoryProofs.PacketLogicalRate

namespace MemoryProofs.PacketLogicalClock
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketThermalReturn MemoryProofs.PrivatePacket MemoryProofs.PacketRemainder
open MemoryProofs.PacketOperatorClock MemoryProofs.PacketLogicalRate
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

section Lift
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

local instance : NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

/-- A scalar observable of the syndrome acts on every copy of that
syndrome with the same coefficient. -/
def readout (label : I → S) : (S → ℝ) →L[ℝ] Mat I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => Diagonal.realDiag (f ∘ label)
      map_add' := fun f h => by
        ext x y
        by_cases eq : x=y <;> simp [Diagonal.realDiag,Matrix.diagonal_apply,Matrix.add_apply,eq]
      map_smul' := fun c f => by
        ext x y
        by_cases eq : x=y <;>
          simp [Diagonal.realDiag,Matrix.diagonal_apply,Matrix.smul_apply,eq,Complex.real_smul] }

omit [Fintype I] in
theorem readout_apply (label : I → S) (f : S → ℝ) :
    readout label f=Diagonal.realDiag (f ∘ label) := rfl

theorem readout_norm (label : I → S) (f : S → ℝ) : ‖readout label f‖ ≤ ‖f‖ := by
  exact Diagonal.diag_norm_le _ (norm_nonneg f) (fun x => by
    simpa only [Complex.norm_real] using norm_le_pi_norm f (label x))

end Lift

section OneStep
variable {I S J P : Type*} [Fintype I] [DecidableEq I] [Fintype S]
  [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]
local notation "Bath" => J → Bool
local instance : NormedAlgebra ℝ (Mat (I × Bath)) :=
  NormedAlgebra.restrictScalars ℝ ℂ (Mat (I × Bath))
local instance : NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

/-- The actual collision admits a cubic one-step defect in full operator
norm for a syndrome readout. The quadratic coefficient has the same
action on every logical state in that syndrome. -/
theorem operator_collision_clock (label : I → S) (e : S → ℝ)
    (ω : J → ℝ) (owner : J → P) (A : P → Mat I) (dest : P → S → S)
    (herm : ∀ p, (A p)ᴴ=A p) (unitary : ∀ p, (A p)ᴴ*A p=1)
    (shift : ∀ p y x, A p y x ≠ 0 → label y=dest p (label x))
    (gaps : ∀ j, 0 ≤ ω j)
    (present : ∀ p x, ∃! j, owner j=p ∧ |e (dest p x)-e x|=ω j)
    (β : ℝ) (f : S → ℝ) (g dt : ℝ) (ha : 0 ≤ g*dt) :
    let α := g*dt
    let K := ∑ j, contact (e ∘ label) ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare (e ∘ label) (energy ω))+(g:ℂ) • K) dt
    let F := Diagonal.realDiag (fun x : I × Bath => f (label x.1))
    let G := LogisticSemigroup.generator e dest β
    let W := Complex.I • K
    ‖packetStep U (energy ω) β (readout label f)-readout label (f+α^2 • G f)‖ ≤
      ‖commutator W (commutator W (commutator W F))‖*α^3 := by
  let α := g*dt
  let K := ∑ j, contact (e ∘ label) ω j (A (owner j))
  let U := evolution (Diagonal.realDiag (bare (e ∘ label) (energy ω))+(g:ℂ) • K) dt
  let F := Diagonal.realDiag (fun x : I × Bath => f (label x.1))
  let G := LogisticSemigroup.generator e dest β
  let W := Complex.I • K
  let Z := (compressLinear (S := I) (energy ω) β).restrictScalars ℝ
  have z_apply (N : Mat (I × Bath)) : Z N=thermalCompress (energy ω) β N := rfl
  have kHerm : Kᴴ=K := by simp [K,Matrix.conjTranspose_sum,contact_hermitian]
  have lin : Z (commutator W F)=0 := by
    have zero := thermal_linear_zero (e ∘ label) ω (fun j => A (owner j)) β (f ∘ label)
    have scale : thermalCompress (energy ω) β (Complex.I • (K*F-F*K)) =
        Complex.I • thermalCompress (energy ω) β (K*F-F*K) :=
      (compressLinear (energy ω) β).map_smul Complex.I _
    change thermalCompress (energy ω) β (K*F-F*K)=0 at zero
    rw [z_apply]
    simp only [PacketRemainder.commutator,W,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,scale,zero,smul_zero]
  have quadratic : Z ((1/2:ℝ) • commutator W (commutator W F))=readout label (G f) :=
    operator_quadratic_clock label e ω owner A dest herm unitary shift gaps present β f
  have f0 : Z F=readout label f := by
    rw [z_apply,← show PacketContactConstruction.chipLift (B := Bath) (readout label f)=F from lift_realDiag _,
      PacketContactConstruction.chipLift_apply]
    ext x y
    simp only [thermalCompress,Matrix.kronecker_apply,Matrix.one_apply_eq,mul_one,
      ← sum_mul,← Complex.ofReal_sum,probabilities_sum,Complex.ofReal_one,one_mul]
  let Q := F+α • commutator W F+(α^2/2) • commutator W (commutator W F)
  have zQ : Z Q=readout label (f+α^2 • G f) := by
    have scale (X : Mat (I × Bath)) : (α^2/2:ℝ) • X=α^2 • ((1/2:ℝ) • X) := by
      rw [smul_smul,div_eq_mul_inv,one_div]
    simp only [Q,scale,map_add,map_smul,lin,smul_zero,add_zero,quadratic,f0]
  change ‖packetStep U (energy ω) β (readout label f)-_‖ ≤ _
  rw [packetStep_apply,show PacketContactConstruction.chipLift (B := Bath) (readout label f)=F from lift_realDiag _,
    show pull U F=pull (evolution K α) F from clean_free_cancels _ ω _ (f ∘ label) g dt,← zQ,
    ← z_apply,← map_sub,z_apply]
  exact (compress_norm _ _ _).trans (quadratic_remainder K F kHerm ha)

end OneStep

section Endpoint
open MemoryProofs.LogisticSemigroup
variable {I S J P : Type*} [Fintype I] [DecidableEq I] [Fintype S]
  [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]
local notation "Bath" => J → Bool
local instance : NormedAlgebra ℝ (Mat I) := NormedAlgebra.restrictScalars ℝ ℂ (Mat I)

/-- The clock compares against the entire chip observable. The exact
iteration is on the physical matrix space and needs only the one-step
defects on the reference shells. -/
theorem repeated_operator_clock (label : I → S) (e : S → ℝ)
    (ω : J → ℝ) (owner : J → P) (A : P → Mat I) (dest : P → S → S)
    (herm : ∀ p, (A p)ᴴ=A p) (unitary : ∀ p, (A p)ᴴ*A p=1)
    (shift : ∀ p y x, A p y x ≠ 0 → label y=dest p (label x))
    (gaps : ∀ j, 0 ≤ ω j)
    (present : ∀ p x, ∃! j, owner j=p ∧ |e (dest p x)-e x|=ω j)
    (β g dt : ℝ) (f : S → ℝ) {t α C b d h η : ℝ} (angle : α=g*dt)
    (ht : 0 ≤ t) (ha : 0 < α) (ha1 : α ≤ 1)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hd : 0 ≤ d) (hh : 0 ≤ h) (hη : 0 ≤ η) (ratio : d^3*η<1)
    (shell : ℕ → ℕ → S → ℝ)
    (expand : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → HasSum (shell i) (clock e dest β (i*α^2) f))
    (decay : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ‖shell i k‖ ≤ h*η^k) :
    let K := ∑ j, contact (e ∘ label) ω j (A (owner j))
    let H := Diagonal.realDiag (bare (e ∘ label) (energy ω))+(g:ℂ) • K
    let W := Complex.I • K
    let F (a : S → ℝ) := Diagonal.realDiag (fun x : I × Bath => a (label x.1))
    let G := generator e dest β
    (∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k,
      ‖commutator W (commutator W (commutator W (F (shell i k))))‖ ≤
        C*(b*d^k)^3*‖shell i k‖) →
    (∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ‖G (G (shell i k))‖ ≤ C*(b*d^k)^3*‖shell i k‖) →
    ‖(packetStep (evolution H dt) (energy ω) β)^[⌈t/α^2⌉₊] (readout label f) -
      readout label (clock e dest β t f)‖ ≤ (2*(t+1)*(C*b^3*h*(1-d^3*η)⁻¹)+‖G f‖)*α := by
  intro K H W F G quantum classical
  let U := evolution H dt
  let Q := (packetStep U (energy ω) β).restrictScalars ℝ
  let D := readout label
  let R := clock e dest β
  let err := Q.comp D-D.comp (R (α^2))
  have hermH : Hᴴ=H := by
    simp [H,K,Diagonal.realDiag,Matrix.diagonal_conjTranspose,Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,contact_hermitian]
  have u : Uᴴ*U=1 := mul_eq_one_comm.mp (evolution_unitary H hermH dt)
  have localCost (i : ℕ) (hi : i < ⌈t/α^2⌉₊) (k : ℕ) :
      ‖err (shell i k)‖ ≤ C*(α^3+α^4)*(b*d^k)^3*‖shell i k‖ := by
    let a := shell i k
    have localStep := operator_collision_clock label e ω owner A dest herm unitary shift gaps present β a g dt
      (by simpa only [← angle] using ha.le)
    dsimp only at localStep
    rw [← angle] at localStep
    have ref := PacketClockBridge.reference_euler R G
      (clock_zero e dest β) (clock_contract e dest β) (clock_derivative e dest β) a (sq_nonneg α)
    change ‖Q (D a)-D (R (α^2) a)‖ ≤ _
    calc
      _ ≤ ‖Q (D a)-D (a+α^2 • G a)‖+‖D (a+α^2 • G a)-D (R (α^2) a)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (Q (D a)) (D (a+α^2 • G a)) (D (R (α^2) a))
      _ ≤ _ := by
        have r : ‖D (a+α^2 • G a)-D (R (α^2) a)‖ ≤ ‖G (G a)‖*α^4 := by
          rw [← map_sub]
          exact (readout_norm label _).trans (by simpa only [norm_sub_rev,(by ring : (α^2)^2=α^4)] using ref)
        exact (add_le_add (localStep.trans (mul_le_mul_of_nonneg_right (quantum i hi k) (by positivity)))
          (r.trans (mul_le_mul_of_nonneg_right (classical i hi k) (by positivity)))).trans_eq (by ring)
  have step (i : ℕ) (hi : i < ⌈t/α^2⌉₊) :
      ‖Q (D (R (i*α^2) f))-D (R (((i+1:ℕ):ℝ)*α^2) f)‖ ≤
        (C*b^3*h*(1-d^3*η)⁻¹)*(α^3+α^4) := by
    have refStep : R (α^2) (R (i*α^2) f)=R (((i+1:ℕ):ℝ)*α^2) f := by
      rw [clock_add]
      congr 2
      push_cast
      ring
    rw [← refStep]
    change ‖err (R (i*α^2) f)‖ ≤ _
    let a := C*(α^3+α^4)*b^3*h
    have series := (hasSum_geometric_of_lt_one (mul_nonneg (pow_nonneg hd 3) hη) ratio).mul_left a
    have major (k : ℕ) : ‖err (shell i k)‖ ≤ a*(d^3*η)^k := by
      refine (localCost i hi k).trans ((mul_le_mul_of_nonneg_left (decay i hi k) (by positivity)).trans_eq ?_)
      simp only [a,mul_pow,← pow_mul,Nat.mul_comm k 3]
      ring
    have summable := Summable.of_nonneg_of_le (fun k => norm_nonneg _) major series.summable
    rw [← (err.hasSum (expand i hi)).tsum_eq]
    exact (norm_tsum_le_tsum_norm summable).trans ((summable.tsum_le_tsum major series.summable).trans
      (series.tsum_eq.le.trans_eq (by dsimp only [a]; ring)))
  have speed (s : ℝ) (hs : t ≤ s) (_ : s ≤ t+α^2) :
      ‖D (R s f)-D (R t f)‖ ≤ ‖G f‖*(s-t) := by
    rw [← map_sub]
    exact (readout_norm label _).trans (norm_image_sub_le_of_norm_deriv_le_segment'
      (fun v _ => (clock_derivative e dest β f v).hasDerivWithinAt)
      (fun v (hv : v ∈ Set.Ico t s) => clock_contract e dest β v (ht.trans hv.1) (G f)) s
      (show s ∈ Set.Icc t s from ⟨hs,le_rfl⟩))
  have sum : 0 ≤ C*b^3*h*(1-d^3*η)⁻¹ := by
    have positive := sub_pos.mpr ratio
    positivity
  have conclusion := PacketClock.endpoint Q (fun s => D (R s f)) (packetStep_contract U u (energy ω) β)
    ht ha ha1 sum (norm_nonneg (G f)) step speed
  simpa only [R,D,clock_zero] using conclusion

end Endpoint
end
end MemoryProofs.PacketLogicalClock

import MemoryProofs.PacketClockBridge

namespace MemoryProofs.LogisticSemigroup
open Finset MemoryProofs.PrivatePacket
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {S P : Type*} [Fintype S] [Fintype P]
abbrev Obs (S : Type*) := S → ℝ

def rate (e : S → ℝ) (dest : P → S → S) (β : ℝ) (p : P) (x : S) :=
  logistic β (e (dest p x)-e x)

omit [Fintype S] [Fintype P] in
theorem rate_nonneg (e : S → ℝ) (dest : P → S → S) (β : ℝ) (p : P) (x : S) :
    0 ≤ rate e dest β p x := by unfold rate logistic; positivity

omit [Fintype S] [Fintype P] in
theorem rate_le_one (e : S → ℝ) (dest : P → S → S) (β : ℝ) (p : P) (x : S) :
    rate e dest β p x ≤ 1 := by
  unfold rate logistic
  rw [← one_div]
  exact (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (β*(e (dest p x)-e x))])

def generator (e : S → ℝ) (dest : P → S → S) (β : ℝ) : Obs S →L[ℝ] Obs S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f x => ∑ p, rate e dest β p x*(f (dest p x)-f x)
      map_add' := fun f g => by
        funext x
        simp only [Pi.add_apply,← sum_add_distrib]
        apply sum_congr rfl
        intro p _
        ring
      map_smul' := fun c f => by
        funext x
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
        apply sum_congr rfl
        intro p _
        ring }

theorem generator_apply (e : S → ℝ) (dest : P → S → S) (β : ℝ) (f : Obs S) (x : S) :
    generator e dest β f x = ∑ p, rate e dest β p x*(f (dest p x)-f x) := rfl

/-- Adding the total proposal rate as a holding weight gives a positive
operator with constant row sum. The proposal count need not be small. -/
theorem shift_bound (e : S → ℝ) (dest : P → S → S) (β : ℝ) :
    ‖generator e dest β+(Fintype.card P:ℝ) • (1:Obs S →L[ℝ] Obs S)‖ ≤ Fintype.card P := by
  let c : ℝ := Fintype.card P
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _)
  intro f
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  let w := fun p => rate e dest β p x
  have budget : (∑ p, w p) ≤ c := by simpa [c] using
    (sum_le_sum (fun p _ => rate_le_one e dest β p x) : (∑ p, w p) ≤ ∑ _p : P, (1:ℝ))
  have row : ((generator e dest β+c • (1:Obs S →L[ℝ] Obs S)) f) x =
      (c-∑ p,w p)*f x+∑ p, w p*f (dest p x) := by
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.one_apply,generator_apply,w,
      mul_sub,sum_sub_distrib,← sum_mul]
    ring
  rw [row]
  refine (norm_add_le _ _).trans (add_le_add (le_refl _) (norm_sum_le _ _)) |>.trans ?_
  rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr budget)]
  calc
    _ ≤ (c-∑ p,w p)*‖f‖+∑ p, w p*‖f‖ := by
      apply add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm f x) (sub_nonneg.mpr budget))
      apply sum_le_sum
      intro p _
      rw [norm_mul,Real.norm_of_nonneg (rate_nonneg e dest β p x)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm f (dest p x)) (rate_nonneg e dest β p x)
    _ = _ := by rw [← sum_mul]; ring

def clock (e : S → ℝ) (dest : P → S → S) (β t : ℝ) : Obs S →L[ℝ] Obs S :=
  NormedSpace.exp ℝ (t • generator e dest β)

theorem clock_zero (e : S → ℝ) (dest : P → S → S) (β : ℝ) (f : Obs S) :
    clock e dest β 0 f=f := by simp [clock]

theorem clock_add (e : S → ℝ) (dest : P → S → S) (β s t : ℝ) (f : Obs S) :
    clock e dest β s (clock e dest β t f)=clock e dest β (s+t) f := by
  unfold clock
  rw [add_smul,NormedSpace.exp_add_of_commute (((Commute.refl (generator e dest β)).smul_left s).smul_right t)]
  rfl

theorem clock_derivative (e : S → ℝ) (dest : P → S → S) (β : ℝ) (f : Obs S) (s : ℝ) :
    HasDerivAt (fun t => clock e dest β t f) (clock e dest β s (generator e dest β f)) s :=
  (ContinuousLinearMap.apply ℝ (Obs S) f).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_exp_smul_const (generator e dest β) s)

private theorem exp_bound (X : Obs S →L[ℝ] Obs S) : ‖NormedSpace.exp ℝ X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum]
  have hs := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X
  have ht := NormedSpace.expSeries_div_hasSum_exp ℝ ‖X‖
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum ?_ ht.summable).trans ?_)
  · intro n
    refine (ContinuousLinearMap.opNorm_smul_le ((↑n.factorial:ℝ)⁻¹) (X^n)).trans ?_
    rw [Real.norm_of_nonneg (by positivity : 0≤ (↑n.factorial:ℝ)⁻¹)]
    have powBound : ‖X^n‖ ≤ ‖X‖^n := by
      cases n with
      | zero =>
        simp only [pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by simp)
      | succ n => exact norm_pow_le' X (Nat.succ_pos _)
    simpa [div_eq_mul_inv,mul_comm] using
      mul_le_mul_of_nonneg_left powBound (by positivity : 0≤ (↑n.factorial:ℝ)⁻¹)
  · exact le_of_eq (ht.tsum_eq.trans (congrFun Real.exp_eq_exp_ℝ _).symm)

/-- Uniformization of the finite logistic clock gives sup-norm
contractivity at all nonnegative times. -/
theorem clock_contract (e : S → ℝ) (dest : P → S → S) (β t : ℝ)
    (ht : 0 ≤ t) (f : Obs S) : ‖clock e dest β t f‖ ≤ ‖f‖ := by
  let c : ℝ := Fintype.card P
  let K := generator e dest β
  let A := K+c • (1:Obs S →L[ℝ] Obs S)
  have normA : ‖A‖≤c := shift_bound e dest β
  have split : t • K=t • A+(-t*c) • (1:Obs S →L[ℝ] Obs S) := by
    simp only [A,smul_add,smul_smul]
    module
  have comm : Commute (t • A) ((-t*c) • (1:Obs S →L[ℝ] Obs S)) :=
    (Commute.one_right _).smul_right _
  have scal : NormedSpace.exp ℝ ((-t*c) • (1:Obs S →L[ℝ] Obs S)) =
      Real.exp (-t*c) • (1:Obs S →L[ℝ] Obs S) := by
    rw [← Algebra.algebraMap_eq_smul_one,← NormedSpace.algebraMap_exp_comm,← Real.exp_eq_exp_ℝ,
      Algebra.algebraMap_eq_smul_one]
  have bound : ‖t • A‖≤t*c := (ContinuousLinearMap.opNorm_smul_le t A).trans (by
    rw [Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left normA ht)
  have h := (exp_bound (t • A)).trans (Real.exp_le_exp.mpr bound)
  change ‖(NormedSpace.exp ℝ (t • K)) f‖≤_
  rw [split,NormedSpace.exp_add_of_commute comm,scal]
  change ‖(NormedSpace.exp ℝ (t • A)) (Real.exp (-t*c) • f)‖≤_
  refine ((NormedSpace.exp ℝ (t • A)).le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (t*c)*(Real.exp (-t*c)*‖f‖) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← mul_assoc,← Real.exp_add,show t*c+(-t*c)=0 by ring,Real.exp_zero,one_mul]

/-- The exact logistic rates obey detailed balance against the
unnormalized Boltzmann weights, including a zero energy jump. -/
theorem logistic_balance (β a b : ℝ) :
    Real.exp (-β*a)*logistic β (b-a)=Real.exp (-β*b)*logistic β (a-b) := by
  let x := Real.exp (-β*a)
  let y := Real.exp (-β*b)
  have px : 0<x := Real.exp_pos _
  have py : 0<y := Real.exp_pos _
  have up : Real.exp (β*(b-a))=x/y := by
    dsimp only [x,y]
    rw [← Real.exp_sub]
    congr 1
    ring
  have down : Real.exp (β*(a-b))=y/x := by
    dsimp only [x,y]
    rw [← Real.exp_sub]
    congr 1
    ring
  change x*logistic β (b-a)=y*logistic β (a-b)
  unfold logistic
  rw [up,down]
  have one : 0 < 1+x/y := by positivity
  have two : 0 < 1+y/x := by positivity
  field_simp [one.ne',two.ne',px.ne',py.ne']
  ring

variable {J : Type*} [Fintype J] [DecidableEq J] [DecidableEq S] [DecidableEq P]
open Matrix MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.ResonantPackets
open MemoryProofs.PacketRemainder MemoryProofs.PacketClockBridge
open scoped BigOperators Matrix.L2OpNorm Kronecker

/-- Compare the physical fresh-packet sequence to the explicit logistic
semigroup. The remaining inputs are diagonal closure and the local shell
budgets, rather than abstract reference clock laws. -/
theorem physical_reference_comparison
    (e : S → ℝ) (ω : J → ℝ) (owner : J → P) (A : P → Mat S) (dest : P → S → S)
    (herm : ∀ p, (A p)ᴴ=A p) (gaps : ∀ j, 0 ≤ ω j)
    (seed : ∀ p x y, ‖A p y x‖^2=if y=dest p x then 1 else 0)
    (present : ∀ p x, ∃! j, owner j=p ∧ |e (dest p x)-e x|=ω j)
    (β g dt : ℝ) (α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    (f : S → ℝ) {t C b d H η : ℝ} (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hd : 0 ≤ d) (hH : 0 ≤ H) (hη : 0 ≤ η) (ratio : d^3*η<1)
    (shell : ℕ → ℕ → S → ℝ)
    (expand : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → HasSum (shell i) (clock e dest β (i*α^2) f))
    (decay : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ‖shell i k‖ ≤ H*η^k)
    (refError : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k,
      ‖generator e dest β (generator e dest β (shell i k))‖ ≤ C*(b*d^k)^3*‖shell i k‖) :
    let V := ∑ j, contact e ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare e (energy ω))+(g:ℂ) • V) dt
    let W := Complex.I • V
    let F (a : S → ℝ) := Diagonal.realDiag (fun i : S × (J → Bool) => a i.1)
    (∀ a : S → ℝ, ∃ u : S → ℝ,
      PacketThermalReturn.thermalCompress (energy ω) β (pull U (F a))=Diagonal.realDiag u) →
    (∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k,
      ‖commutator W (commutator W (commutator W (F (shell i k))))‖ ≤ C*(b*d^k)^3*‖shell i k‖) →
    ∀ x : S, |((fun Z =>
        PacketThermalReturn.thermalCompress (energy ω) β (pull U (Z ⊗ₖ (1:Mat (J → Bool)))))^[⌈t/α^2⌉₊]
          (Diagonal.realDiag f) x x).re-clock e dest β t f x| ≤
      (2*(t+1)*(C*b^3*H*(1-d^3*η)⁻¹)+‖generator e dest β f‖)*α :=
  repeated_clean_clock e ω owner A dest herm gaps seed present β g dt α angle ha ha1
    (clock e dest β) (generator e dest β) (generator_apply e dest β)
    (clock_zero e dest β) (clock_contract e dest β)
    (fun s t _ _ => clock_add e dest β s t) (clock_derivative e dest β)
    f ht hC hb hd hH hη ratio shell expand decay refError

end
end MemoryProofs.LogisticSemigroup

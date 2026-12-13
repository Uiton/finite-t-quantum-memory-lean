import MemoryProofs.Gibbs

namespace MemoryProofs.ResonantPackets
open Matrix MemoryProofs.Thermal MemoryProofs.Diagonal MemoryProofs.Gibbs
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
variable {S B J : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype J]

def bare (e : S → ℝ) (b : B → ℝ) (i : S × B) := e i.1 + b i.2

/-- An incoming bath label may be a state of the entire fresh packet.
Keep only a chip drop and a bath gain of the same signed energy. -/
def transfer (e : S → ℝ) (b : B → ℝ) (ω : ℝ) (A : Mat S) (R : Mat B) : Mat (S × B) :=
  fun i j => if e j.1 - e i.1 = ω ∧ b i.2 - b j.2 = ω then A i.1 j.1 * R i.2 j.2 else 0

def exchange (e : S → ℝ) (b : B → ℝ) (ω : ℝ) (A : Mat S) (R : Mat B) : Mat (S × B) :=
  transfer e b ω A R + (transfer e b ω A R)ᴴ

omit [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] in
theorem exchange_shell (e : S → ℝ) (b : B → ℝ) (ω : ℝ) (A : Mat S) (R : Mat B)
    (i j : S × B) (different : bare e b i ≠ bare e b j) : exchange e b ω A R i j = 0 := by
  have vanishes (x y : S × B) (h : bare e b x ≠ bare e b y) : transfer e b ω A R x y = 0 := by
    apply if_neg
    intro ⟨hs,hb⟩
    apply h
    unfold bare; linarith
  simp [exchange,Matrix.conjTranspose_apply,vanishes i j different,vanishes j i different.symm]

def generator (e : S → ℝ) (b : B → ℝ) (ω : J → ℝ) (A : J → Mat S) (R : J → Mat B)
    (g : ℝ) : Mat (S × B) :=
  realDiag (bare e b) + (g:ℂ) • ∑ k, exchange e b (ω k) (A k) (R k)

omit [Fintype S] [Fintype B] in
theorem generator_hermitian (e : S → ℝ) (b : B → ℝ) (ω : J → ℝ) (A : J → Mat S)
    (R : J → Mat B) (g : ℝ) : (generator e b ω A R g)ᴴ = generator e b ω A R g := by
  simp only [generator,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,
    exchange,Matrix.conjTranspose_conjTranspose,Complex.star_def,Complex.conj_ofReal]
  congr 1
  · ext i j; by_cases eq : i=j
    · subst j; simp [realDiag, Matrix.conjTranspose_apply]
    · simp [realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply,eq,Ne.symm eq]
  · congr 1; apply Finset.sum_congr rfl; intro k _; exact add_comm _ _

theorem commutes_shell_function (e : S → ℝ) (b : B → ℝ) (ω : J → ℝ) (A : J → Mat S)
    (R : J → Mat B) (g : ℝ) (f : ℝ → ℝ) :
    Commute (generator e b ω A R g) (realDiag (fun i => f (bare e b i))) := by
  change _ * _ = _ * _
  ext i j
  simp only [realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases eq : bare e b i = bare e b j
  · rw [eq]; exact mul_comm _ _
  · have ij : i ≠ j := fun h => eq (congrArg _ h)
    have hz : generator e b ω A R g i j = 0 := by
      simp [generator,realDiag,Matrix.diagonal_apply,ij,Matrix.sum_apply,exchange_shell,eq]
    rw [hz,zero_mul,mul_zero]

def probability {I : Type*} [Fintype I] (e : I → ℝ) (β : ℝ) (i : I) : ℝ :=
  Real.exp (-β * e i) / ∑ j, Real.exp (-β * e j)

theorem probabilities_sum {I : Type*} [Fintype I] [Nonempty I] (e : I → ℝ) (β : ℝ) :
    ∑ i, probability e β i = 1 := by
  have pos : 0 < ∑ i, Real.exp (-β * e i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [probability,← Finset.sum_div,div_self pos.ne']

def jointGibbs (e : S → ℝ) (b : B → ℝ) (β : ℝ) : Mat (S × B) :=
  realDiag fun i => probability e β i.1 * probability b β i.2

theorem stationary_joint (e : S → ℝ) (b : B → ℝ) (ω : J → ℝ) (A : J → Mat S)
    (R : J → Mat B) (g β t : ℝ) :
    push (evolution (generator e b ω A R g) t) (jointGibbs e b β) = jointGibbs e b β := by
  let f (x : ℝ) := Real.exp (-β*x) / ((∑ i, Real.exp (-β*e i))*(∑ j, Real.exp (-β*b j)))
  have fact : jointGibbs e b β = realDiag (fun i => f (bare e b i)) := by
    unfold jointGibbs
    apply congrArg realDiag
    funext i
    simp [probability,f,bare,mul_add,Real.exp_add,div_mul_div_comm,mul_comm]
  have co := commutes_shell_function e b ω A R g f
  have lifted := (co.smul_left ((-(t:ℂ))*Complex.I)).exp_left ℂ
  rw [fact,push]
  change evolution _ t * _ * _ = _
  rw [show evolution (generator e b ω A R g) t * realDiag (fun i => f (bare e b i)) =
      realDiag (fun i => f (bare e b i)) * evolution (generator e b ω A R g) t from lifted.eq,
      Matrix.mul_assoc, evolution_unitary _ (generator_hermitian ..), Matrix.mul_one]

def withPacket (ρ : Mat S) (b : B → ℝ) (β : ℝ) : Mat (S × B) :=
  fun i j => ρ i.1 j.1 * if i.2 = j.2 then (probability b β i.2 : ℂ) else 0

def discard (X : Mat (S × B)) : Mat S := fun i j => ∑ k : B, X (i,k) (j,k)

theorem withPacket_gibbs (e : S → ℝ) (b : B → ℝ) (β : ℝ) :
    withPacket (realDiag (probability e β)) b β = jointGibbs e b β := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases hij : i=j <;> by_cases hkl : k=l <;>
    simp [withPacket,jointGibbs,realDiag,Matrix.diagonal_apply,hij,hkl,Prod.mk.injEq]

omit [Fintype S] [DecidableEq S] in
theorem discard_packet [Nonempty B] (ρ : Mat S) (b : B → ℝ) (β : ℝ) :
    discard (withPacket ρ b β) = ρ := by
  ext i j
  simp only [discard,withPacket,ite_true,if_pos rfl,← Finset.mul_sum,← Complex.ofReal_sum,
    probabilities_sum,Complex.ofReal_one,mul_one]

theorem stationary_reduced [Nonempty B] (e : S → ℝ) (b : B → ℝ) (ω : J → ℝ)
    (A : J → Mat S) (R : J → Mat B) (g β t : ℝ) :
    discard (push (evolution (generator e b ω A R g) t)
      (withPacket (realDiag (probability e β)) b β)) = realDiag (probability e β) := by
  rw [withPacket_gibbs,stationary_joint,← withPacket_gibbs,discard_packet]

/-- Equality of bare energies for any joint input, including a correlated one. -/
theorem zero_bare_work (e : S → ℝ) (b : B → ℝ) (ω : J → ℝ) (A : J → Mat S)
    (R : J → Mat B) (g t : ℝ) (ρ : Mat (S × B)) :
    expect (push (evolution (generator e b ω A R g) t) ρ) (realDiag (bare e b)) =
      expect ρ (realDiag (bare e b)) := by
  let U := evolution (generator e b ω A R g) t
  have comm : Commute U (realDiag (bare e b)) :=
    ((commutes_shell_function e b ω A R g id).smul_left ((-(t:ℂ))*Complex.I)).exp_left ℂ
  have unit : Uᴴ * U = 1 := mul_eq_one_comm.mp (evolution_unitary _ (generator_hermitian ..) t)
  rw [transport]; congr 1
  change Uᴴ * realDiag (bare e b) * U = realDiag (bare e b)
  rw [Matrix.mul_assoc,← comm.eq,← Matrix.mul_assoc,unit,Matrix.one_mul]


/-- Finite spectral Markov inequality for the energy measured at the end
of a hold. It applies to the Born weights of any band-supported input. -/
theorem spectral_tail {I : Type*} [Fintype I] (p e : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) {θ : ℝ} (ht : 0 ≤ θ) (cut : ℝ) :
    (∑ i, if cut < e i then p i else 0) * Real.exp (θ*cut) ≤
      ∑ i, p i * Real.exp (θ*e i) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i active
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left active.le ht)) (hp i)
  · simp only [zero_mul]; exact mul_nonneg (hp i) (Real.exp_pos _).le

/-- Given the circuit concentration and the moment transfer estimates,
the remaining positive density margin is the return exponent divided by θ.
Here μ is the circuit mean bound per spin, d the transfer cost per spin,
and v the coefficient of the quadratic tilt per spin. -/
theorem return_tail {I : Type*} [Fintype I] (p e : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (M : ℕ) (θ μ d v x circuitMoment : ℝ) (ht : 0 < θ) (margin : μ + d + θ*v < x)
    (circuit : circuitMoment ≤ Real.exp ((θ*μ + θ^2*v)*M))
    (transfer_bound : (∑ i, p i * Real.exp (θ*e i)) ≤ Real.exp (θ*d*M)*circuitMoment) :
    0 < θ*(x-μ-d-θ*v) ∧
      (∑ i, if x*M < e i then p i else 0) ≤ Real.exp (-(θ*(x-μ-d-θ*v))*M) := by
  refine ⟨mul_pos ht (by linarith), ?_⟩
  have estimate := (spectral_tail p e hp ht.le (x*M)).trans
    (transfer_bound.trans (mul_le_mul_of_nonneg_left circuit (Real.exp_pos _).le))
  apply le_of_mul_le_mul_right _ (Real.exp_pos (θ*(x*M)))
  apply estimate.trans_eq
  rw [← Real.exp_add,← Real.exp_add]
  congr 1; ring

end
end MemoryProofs.ResonantPackets


import MemoryProofs.PhysicalCNOT
import MemoryProofs.Gibbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
namespace MemoryProofs.NativeDrive
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.CNOT MemoryProofs.PhysicalCNOT
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
variable {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

/-- The exponential of a projection, including its untouched complement. -/
theorem exp_projector (P : Mat D) (h : P*P=P) (z : ℂ) :
    NormedSpace.exp ℂ (z • P)=1+(Complex.exp z-1) • P := by
  have pw (n : ℕ) : P^(n+1)=P := by induction n with
    | zero => simp
    | succ n ih => rw [pow_succ _ (n+1),ih,h]
  let f := fun n : ℕ => z^n/(n.factorial:ℂ)
  have hs := NormedSpace.expSeries_div_hasSum_exp ℂ z
  have sf : Summable f := hs.summable
  have sf' : Summable (fun n : ℕ => f (n+1)) := sf.comp_injective Nat.succ_injective
  have ev : (∑' n, f n)=Complex.exp z := hs.tsum_eq.trans (congrFun Complex.exp_eq_exp_ℂ z).symm
  have tail : (∑' n, f (n+1))=Complex.exp z-1 := by
    have v := sf.tsum_eq_zero_add; rw [ev] at v
    have h0 : f 0=1 := by simp [f]
    rw [h0] at v; linear_combination -v
  rw [NormedSpace.exp_eq_tsum]
  change (∑' n : ℕ, (n.factorial:ℂ)⁻¹ • (z • P)^n)=_
  rw [(NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • P)).tsum_eq_zero_add]
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul]
  congr 1
  calc _ = ∑' n, f (n+1) • P := by
          apply tsum_congr; intro n; rw [smul_pow,pw,smul_smul]
          congr 1; unfold f; ring
       _ = _ := (sf'.tsum_smul_const P).trans (congrArg (fun a : ℂ => a • P) tail)

def mask (s : Finset I) (v : Space I) : Space I := (v.1,fun i => v.2 i + if i∈s then v.1 i else 0)
def partialGate (s : Finset I) : Mat (Space I) := mono (mask s) (fun _ => 1)
def pairGate (i : I) := partialGate {i}

omit [Fintype I] in
theorem mask_twice (s : Finset I) : Function.Involutive (mask s) := by
  intro v; refine Prod.ext (by rfl) ?_; funext j
  by_cases h : j∈s <;> simp [mask,h,add_assoc,add_self_bit]
omit [Fintype I] in
theorem mask_comm (s t : Finset I) (v : Space I) : mask s (mask t v)=mask t (mask s v) := by
  refine Prod.ext (by rfl) ?_; funext j; dsimp [mask]; abel

theorem partial_herm (s : Finset I) : (partialGate s)ᴴ=partialGate s :=
  mono_herm _ _ (mask_twice s) (by simp)
theorem partial_sq (s : Finset I) : partialGate s*partialGate s=1 := by
  rw [partialGate,mono_mul,← mono_id]; apply congrArg₂ mono
  · funext v; exact mask_twice s v
  · simp

theorem partial_comm (s t : Finset I) : Commute (partialGate s) (partialGate t) := by
  show _*_=_*_; unfold partialGate; rw [mono_mul,mono_mul]; apply congrArg₂ mono
  · funext v; exact mask_comm t s v
  · rfl

theorem insert_gate (s : Finset I) (i : I) (fresh : i∉s) :
    pairGate i*partialGate s=partialGate (insert i s) := by
  unfold pairGate partialGate; rw [mono_mul]; apply congrArg₂ mono
  · funext v; refine Prod.ext (by rfl) ?_; funext j
    by_cases h : j=i
    · subst j; simp [mask,fresh]
    · by_cases m : j∈s <;> simp [mask,h,m]
  · simp

def projection (U : Mat D) := (2:ℂ)⁻¹ • (1-U)
theorem projection_sq (U : Mat D) (hu : U*U=1) : projection U*projection U=projection U := by
  have h : (1-U)*(1-U)=(2:ℂ) • (1-U) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hu]; module
  unfold projection; rw [Matrix.smul_mul,Matrix.mul_smul,h,smul_smul,smul_smul]; norm_num

def term (τ : ℝ) (i : I) := ((Real.pi/τ : ℝ):ℂ) • projection (pairGate i)
def control (I : Type*) [Fintype I] [DecidableEq I] (τ : ℝ) : Mat (Space I) := ∑ i, term τ i

theorem pair_path (τ t : ℝ) (i : I) : evolution (term τ i) t=
    1+(Complex.exp (((-t:ℂ)*Complex.I)*(Real.pi/τ:ℝ))-1) • projection (pairGate i) := by
  unfold evolution term; rw [smul_smul]; exact exp_projector _ (projection_sq (pairGate i) (partial_sq {i})) _

theorem pair_end (τ : ℝ) (positive : 0<τ) (i : I) : evolution (term τ i) τ=pairGate i := by
  rw [pair_path]
  have ht : (τ:ℂ)≠0 := by exact_mod_cast positive.ne'
  have arg : ((-(τ:ℂ))*Complex.I)*((Real.pi/τ:ℝ):ℂ) = -((Real.pi:ℂ)*Complex.I) := by
    push_cast; field_simp; ring
  rw [arg,Complex.exp_neg,Complex.exp_pi_mul_I,projection,smul_smul]
  norm_num

theorem term_comm (τ : ℝ) (i j : I) : Commute (term τ i) (term τ j) := by
  unfold term projection pairGate
  apply Commute.smul_left; apply Commute.smul_right; apply Commute.smul_left; apply Commute.smul_right
  exact ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (partial_comm {i} {j})))

theorem control_herm (τ : ℝ) : (control I τ)ᴴ=control I τ := by
  unfold control; rw [Matrix.conjTranspose_sum]; apply sum_congr rfl
  intro j _; simp [term,projection,pairGate,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,partial_herm,Complex.star_def]

/-- Simultaneous disjoint physical terms with positive duration implement the
transversal CNOT with precisely the phase of the code-space gate. -/
theorem native_endpoint (τ : ℝ) (ht : 0<τ) : evolution (control I τ) τ=G (I := I) := by
  have all (s : Finset I) : evolution (∑ i∈s, term τ i) τ=partialGate s := by
    induction s using Finset.induction_on with
    | empty =>
      have empty : mask (∅:Finset I)=id := by funext v; refine Prod.ext (by rfl) ?_; funext i; simp [mask]
      simp [evolution,partialGate,empty,mono_id]
    | @insert i s hi ih =>
      rw [sum_insert hi]
      let z := (-(τ:ℂ))*Complex.I
      have c : Commute (term τ i) (∑ j∈s, term τ j) := Commute.sum_right _ _ _ (fun j _ => term_comm τ i j)
      unfold evolution
      rw [smul_add,Matrix.exp_add_of_commute ℂ _ _ ((c.smul_left z).smul_right z)]
      change evolution (term τ i) τ*evolution (∑ j∈s, term τ j) τ=_
      rw [pair_end _ ht,ih,insert_gate _ _ hi]
  have g : mask (univ:Finset I)=gate := by funext v; refine Prod.ext (by rfl) ?_; funext i; simp [mask,gate]
  exact (all univ).trans (by simp [partialGate,G,g])

/-- Along the entire simultaneous pulse, every pair commuting with the
observable cancels. The inverse conjugation only uses the remaining pairs. -/
theorem local_path (s : Finset I) (A : Mat (Space I)) (τ t : ℝ)
    (remote : ∀ i∉s, Commute (pairGate i) A) :
    (evolution (control I τ) t)ᴴ*A*evolution (control I τ) t=
      (evolution (∑ i∈s, term τ i) t)ᴴ*A*evolution (∑ i∈s, term τ i) t := by
  let f := ∑ i∈sᶜ, term τ i
  let n := ∑ i∈s, term τ i
  have total : control I τ=f+n := by
    unfold control f n; rw [add_comm]; exact (Finset.sum_add_sum_compl s _).symm
  have comm : Commute f n := Commute.sum_left _ _ _ (fun i _ =>
    Commute.sum_right _ _ _ (fun j _ => term_comm τ i j))
  have hf : fᴴ=f := by
    unfold f; rw [Matrix.conjTranspose_sum]; apply Finset.sum_congr rfl; intro j _
    simp [term,projection,pairGate,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,partial_herm,Complex.star_def]
  have dis : Commute f A := Commute.sum_left _ _ _ (fun i hi =>
    (((Commute.one_left A).sub_left (remote i (Finset.mem_compl.mp hi))).smul_left _).smul_left _)
  have dc : Commute (evolution f t) A := (dis.smul_left _).exp_left ℂ
  have u : (evolution f t)ᴴ*evolution f t=1 := mul_eq_one_comm.mp (evolution_unitary f hf t)
  have split : evolution (control I τ) t=evolution f t*evolution n t := by
    unfold evolution; rw [total,smul_add,Matrix.exp_add_of_commute ℂ _ _ ((comm.smul_left _).smul_right _)]
  rw [split,Matrix.conjTranspose_mul]
  calc _ = (evolution n t)ᴴ*((evolution f t)ᴴ*(A*evolution f t))*evolution n t := by simp only [Matrix.mul_assoc]
       _ = _ := by rw [← dc.eq,← Matrix.mul_assoc (evolution f t)ᴴ,u,Matrix.one_mul]

end
end MemoryProofs.NativeDrive

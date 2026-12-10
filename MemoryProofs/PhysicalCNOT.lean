import MemoryProofs.CheckGate

namespace MemoryProofs.PhysicalCNOT
open Matrix MemoryProofs.CNOT MemoryProofs.CheckGate
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section

variable {D : Type*}
def mono [DecidableEq D] (f : D → D) (a : D → ℂ) : Mat D :=
  fun i j => if j=f i then a i else 0
theorem mono_mul [Fintype D] [DecidableEq D] (f g : D → D) (a b : D → ℂ) :
    mono f a * mono g b = mono (fun i => g (f i)) (fun i => a i*b (f i)) := by
  ext i j
  simp only [mono,Matrix.mul_apply,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [mul_ite,mul_zero]
theorem mono_id [DecidableEq D] : mono (id : D → D) (fun _ => 1) = 1 := by
  ext i j; simp [mono, Matrix.one_apply,eq_comm]
theorem mono_herm [DecidableEq D] (f : D → D) (a : D → ℂ)
    (hf : Function.Involutive f) (ha : ∀ i, star (a (f i)) = a i) : (mono f a)ᴴ=mono f a := by
  ext i j
  by_cases h : j=f i
  · subst j; simp [Matrix.conjTranspose_apply, mono,hf i,ha]
  · have h' : i ≠ f j := fun hh => h (hh ▸ (hf j).symm)
    simp [Matrix.conjTranspose_apply,mono,h,h']

def sign (x : Bit) : ℂ := if x=0 then 1 else -1
@[simp] theorem sign_zero : sign 0=1 := by simp [sign]
theorem sign_add (a b : Bit) : sign (a+b)=sign a*sign b := by
  have vals (v : Bit) : v=0 ∨ v=1 := by fin_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases vals a with rfl | rfl <;> rcases vals b with rfl | rfl <;>
    simp [sign,add_self_bit]
@[simp] theorem star_sign (a : Bit) : star (sign a)=sign a := by
  unfold sign; split_ifs <;> simp
@[simp] theorem sign_sq (a : Bit) : sign a * sign a = 1 := by
  rw [← sign_add,add_self_bit,sign_zero]

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Space (I : Type*) := Bits I × Bits I
inductive Seed (I : Type*) | X (mask : Bits I) | Z (parity : Bits I →+ Bit)
def copied : Seed I → Bool | .X _ => true | .Z _ => false
def action (ctrl : Bool) (s : Seed I) (v : Space I) : Space I :=
  match s with
  | .X a => if ctrl then (v.1+a,v.2) else (v.1,v.2+a)
  | .Z _ => v
def amp (ctrl : Bool) (s : Seed I) (v : Space I) : ℂ :=
  match s with
  | .X _ => 1
  | .Z l => sign (l (if ctrl then v.1 else v.2))
def stabilizer (b : Bool) (s : Seed I) : Mat (Space I) := mono (action b s) (amp b s)
def G : Mat (Space I) := mono gate (fun _ => 1)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem bits_twice (x : Bits I) : x+x=0 := by ext i; exact add_self_bit _
omit [Fintype I] [DecidableEq I] in
theorem action_twice (b : Bool) (s : Seed I) : Function.Involutive (action b s) := by
  intro v; cases s <;> cases b <;> simp [action,add_assoc]
omit [Fintype I] [DecidableEq I] in
theorem amp_twice (b : Bool) (s : Seed I) (v : Space I) :
    amp b s v * amp b s (action b s v)=1 := by cases s <;> simp [amp,action]

omit [DecidableEq I] in
theorem stabilizer_herm (b : Bool) (s : Seed I) : (stabilizer b s)ᴴ=stabilizer b s := by
  apply mono_herm _ _ (action_twice b s)
  intro v; cases s <;> simp [action,amp]
theorem stabilizer_sq (b : Bool) (s : Seed I) : stabilizer b s*stabilizer b s=1 := by
  rw [stabilizer,mono_mul,← mono_id]
  apply congrArg₂ mono
  · funext i; exact action_twice b s i
  · funext i; exact amp_twice b s i

omit [DecidableEq I] in
theorem gate_herm : (G (I := I))ᴴ = G := mono_herm _ _ gate_involutive (by simp)
theorem gate_sq : G (I := I)*G=1 := by
  rw [G,mono_mul,← mono_id]
  apply congrArg₂ mono
  · funext v; exact gate_involutive v
  · simp
theorem gate_unit : (G (I := I))ᴴ * G = 1 := by rw [gate_herm,gate_sq]

/-- CSS parity condition on every pair. A list can have repeated or dependent rows. -/
def Orth : Seed I → Seed I → Prop
  | .X a, .Z l | .Z l, .X a => l a = 0
  | _,_ => True

theorem check_comm (b c : Bool) (s t : Seed I) (orth : Orth s t) :
    Commute (stabilizer b s) (stabilizer c t) := by
  show _ * _ = _ * _
  simp only [stabilizer,mono_mul]
  apply congrArg₂ mono
  · funext v; cases s <;> cases t <;> cases b <;> cases c <;>
      simp [action,add_assoc,add_comm,add_left_comm]
  · funext v; cases s <;> cases t <;> cases b <;> cases c <;>
      simp_all [Orth,action,amp,sign_add,mul_comm]

omit [Fintype I] [DecidableEq I] in
private theorem cancel_bits (a b c : Bits I) : (a+b)+(b+c)=a+c := by
  calc _ = a+(b+b)+c := by abel
       _ = _ := by simp

omit [Fintype I] [DecidableEq I] in
@[simp] theorem bits_cancel (a b : Bits I) : a+(a+b)=b := by rw [← add_assoc,bits_twice,zero_add]

theorem copied_conjugation (s : Seed I) :
    pull G (stabilizer (copied s) s) =
      stabilizer (copied s) s * stabilizer (!(copied s)) s := by
  unfold pull; rw [gate_herm]
  simp only [G,stabilizer,mono_mul]
  apply congrArg₂ mono
  · funext v
    cases s <;> simp [gate,copied,action,cancel_bits,add_assoc]
  · funext v
    cases s <;> simp [gate,copied,action,amp,sign_add]

theorem fixed_conjugation (s : Seed I) :
    pull G (stabilizer (!(copied s)) s) = stabilizer (!(copied s)) s := by
  unfold pull; rw [gate_herm]
  simp only [G,stabilizer,mono_mul]
  apply congrArg₂ mono
  · funext v; cases s <;> simp [gate,copied,action,add_assoc,add_comm,add_left_comm]
  · funext v; cases s <;> simp [gate,copied,action,amp]

variable {n : Type*} [Fintype n] [DecidableEq n]
def penalty (A : Mat n) : Mat n := (2:ℂ)⁻¹ • (1-A)
omit [Fintype n] [DecidableEq n] in
theorem half_double (A : Mat n) : (2:ℂ)⁻¹ • (A+A)=A := by
  rw [smul_add,← add_smul]; norm_num
omit [Fintype n] in
theorem recover_sign (A : Mat n) : 1-(penalty A+penalty A)=A := by
  unfold penalty; rw [← add_smul]; norm_num
theorem penalty_product (A B : Mat n) : penalty (A*B) =
    penalty A+penalty B-(penalty A*penalty B+penalty A*penalty B) := by
  let p := penalty A; let q := penalty B
  have h : 1-A*B = (p+q-(p*q+p*q))+(p+q-(p*q+p*q)) := calc
    _ = 1-(1-(p+p))*(1-(q+q)) := by rw [recover_sign,recover_sign]
    _ = _ := by noncomm_ring
  exact (congrArg (fun x : Mat n => (2:ℂ)⁻¹ • x) h).trans (half_double _)
theorem penalty_projection (A : Mat n) (ha : A*A=1) : penalty A * penalty A=penalty A := by
  have h := penalty_product A A
  rw [ha,show penalty (1:Mat n)=0 by simp [penalty]] at h
  have eq := sub_eq_zero.mp h.symm
  exact ((half_double _).symm.trans ((congrArg (fun x : Mat n => (2:ℂ)⁻¹ • x) eq.symm).trans (half_double _)))
omit [Fintype n] in
theorem penalty_hermitian (A : Mat n) (ha : Aᴴ=A) : (penalty A)ᴴ=penalty A := by
  simp [penalty,Matrix.conjTranspose_sub,ha]
theorem penalty_comm {A B : Mat n} (h : Commute A B) : Commute (penalty A) (penalty B) :=
  (((Commute.one_left _).sub_left ((Commute.one_right A).sub_right h)).smul_left _).smul_right _
theorem pull_penalty {U : Mat n} (hu : Uᴴ*U=1) (A : Mat n) : pull U (penalty A)=penalty (pull U A) := by
  simp [pull,penalty,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_sub,hu]

variable {J : Type*} [Fintype J]
def P (rows : J → Seed I) (i : J) := penalty (stabilizer (copied (rows i)) (rows i))
def Q (rows : J → Seed I) (i : J) := penalty (stabilizer (!(copied (rows i))) (rows i))
def energyMatrix (rows : J → Seed I) := H (P rows) (Q rows)

theorem native_post (rows : J → Seed I) :
    pull G (energyMatrix rows) = post (P rows) (Q rows) := by
  apply pull_sum
  · intro i; rw [P, pull_penalty gate_unit,copied_conjugation,penalty_product]; rfl
  · intro i; rw [Q, pull_penalty gate_unit,fixed_conjugation]

theorem native_double_energy (rows : J → Seed I) (css : ∀ i j, Orth (rows i) (rows j)) :
    (2 • energyMatrix rows - (G (I := I))ᴴ*energyMatrix rows*G).PosSemidef := by
  change (2 • H (P rows) (Q rows)-pull G (energyMatrix rows)).PosSemidef
  rw [native_post]
  apply deficit_positive
  · intro i; exact penalty_hermitian _ (stabilizer_herm ..)
  · intro i; exact penalty_hermitian _ (stabilizer_herm ..)
  · intro i; exact penalty_projection _ (stabilizer_sq ..)
  · intro i; exact penalty_projection _ (stabilizer_sq ..)
  · intro i; exact penalty_comm (check_comm _ _ _ _ (css i i))

theorem native_commutes (rows : J → Seed I) (css : ∀ i j, Orth (rows i) (rows j)) :
    Commute (pull G (energyMatrix rows)) (energyMatrix rows) := by
  rw [native_post]
  apply post_commutes <;> intro i j <;> exact penalty_comm (check_comm _ _ _ _ (css i j))

theorem native_imaginary_time (rows : J → Seed I) (css : ∀ i j, Orth (rows i) (rows j))
    {β : ℝ} (hb : 0≤β) :
    ‖NormedSpace.exp ℂ ((β:ℂ) • energyMatrix rows) * G *
      NormedSpace.exp ℂ (((-2*β : ℝ):ℂ) • energyMatrix rows)‖ ≤ 1 :=
  inverse_time_of_deficit gate_unit (by rw [gate_herm,gate_sq]) (native_double_energy rows css)
    (native_commutes rows css) hb

end
end MemoryProofs.PhysicalCNOT

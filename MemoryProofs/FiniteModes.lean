import MemoryProofs.FockHamiltonian
namespace MemoryProofs.FiniteModes
open Finset ContinuousLinearMap MemoryProofs.OccupationSpace MemoryProofs.FockHamiltonian
open scoped BigOperators
noncomputable section
variable {J E : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
abbrev Config (J : Type*) := J → ℕ

def inc (j : J) : Config J ↪ Config J where
  toFun n := fun i => n i+if i=j then 1 else 0
  inj' := by
    intro a b h; funext i
    have k := congrFun h i; exact Nat.add_right_cancel k

def energy (ω : J → ℝ) (n : Config J) := ∑ i, ω i*(n i:ℝ)
theorem energy_up (ω : J → ℝ) (n : Config J) (j : J) : energy ω (inc j n)=energy ω n+ω j := by
  unfold energy
  simp only [inc,Function.Embedding.coeFn_mk,Nat.cast_add,mul_add,sum_add_distrib]
  congr 1; simp [apply_ite,mul_ite]

/-- The extra loop represents the bounded chip Hamiltonian. The other labels
are physical creation and annihilation edges with their square-root factors. -/
def lattice (ω : J → ℝ) (pos : ∀ j, 0<ω j) : Ladders (Config J) (Option J) where
  energy := energy ω
  positive n := sum_nonneg (fun j _ => mul_nonneg (pos j).le (Nat.cast_nonneg _))
  inc
    | none => Function.Embedding.refl _
    | some j => inc j
  up := by intro j n; cases j with
                  | none => exact le_rfl
                  | some j => rw [energy_up]; linarith [pos j]
  coeff
    | none,_ => 1
    | some j,n => Real.sqrt ((n j:ℝ)+1)
  nonneg j n := by cases j <;> simp [Real.sqrt_nonneg]
  c := 1+∑ j, (ω j)⁻¹
  cpos := by have nn := sum_nonneg (s := univ) (fun j _ => (inv_pos.mpr (pos j)).le); linarith
  growth := by
    intro j n
    let c := 1+∑ i, (ω i)⁻¹
    have c1 : 1≤c := by dsimp [c]; have nn := sum_nonneg (s := univ) (fun i _ => (inv_pos.mpr (pos i)).le); linarith
    have enn : 0≤energy ω n := sum_nonneg (fun i _ => mul_nonneg (pos i).le (Nat.cast_nonneg _))
    have sq : 1≤c^2 := by nlinarith
    cases j with
    | none =>
      change (1:ℝ)^2≤c^2*(1+energy ω n)
      nlinarith [mul_nonneg (sq_nonneg c) enn]
    | some j =>
      change (Real.sqrt ((n j:ℝ)+1))^2≤c^2*(1+energy ω n)
      rw [Real.sq_sqrt (by positivity)]
      have sub : ω j*(n j:ℝ)≤energy ω n := single_le_sum (fun i _ => mul_nonneg (pos i).le (Nat.cast_nonneg _)) (mem_univ j)
      have rate : (ω j)⁻¹≤c := by
        have a := single_le_sum (s := univ) (fun i _ => (inv_pos.mpr (pos i)).le) (mem_univ j)
        dsimp [c]; linarith
      have b : (n j:ℝ)≤energy ω n*(ω j)⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ (pos j),mul_comm]; exact sub
      have c2 : c≤c^2 := by rw [pow_two]; exact le_mul_of_one_le_right (by linarith) c1
      calc (n j:ℝ)+1 ≤ energy ω n*c^2 + c^2 := add_le_add (b.trans (mul_le_mul_of_nonneg_left (rate.trans c2) enn)) sq
           _ = _ := by ring

def letters (spin : E →L[ℂ] E) (A : J → E →L[ℂ] E) : Option J → E →L[ℂ] E
  | none => (2:ℂ)⁻¹ • spin
  | some j => A j

def hamiltonian (ω : J → ℝ) (pos : ∀ j, 0<ω j) (spin : E →L[ℂ] E) (A : J → E →L[ℂ] E) :=
  (lattice ω pos).H (letters spin A)

theorem selfAdjoint (ω : J → ℝ) (pos : ∀ j, 0<ω j) (spin : E →L[ℂ] E) (A : J → E →L[ℂ] E) :
    IsSelfAdjoint (hamiltonian ω pos spin A) := (lattice ω pos).selfAdjoint _

theorem domain (ω : J → ℝ) (pos : ∀ j, 0<ω j) (spin : E →L[ℂ] E) (A : J → E →L[ℂ] E)
    (ψ : Fock (Config J) E) :
    ψ∈(hamiltonian ω pos spin A).domain ↔ Memℓp (fun n => (energy ω n:ℂ) • ψ n) 2 := (lattice ω pos).domain _ _

/-- In a Hermitian spin background, the zero-displacement letter contributes
exactly the chip Hamiltonian. Each lowering edge has its standard Fock weight;
its adjoint contributes only when the destination is occupied. -/
theorem physical_action (ω : J → ℝ) (pos : ∀ j, 0<ω j) (spin : E →L[ℂ] E) (herm : star spin=spin)
    (A : J → E →L[ℂ] E) (ψ : (hamiltonian ω pos spin A).domain) (n : Config J) :
    hamiltonian ω pos spin A ψ n=(energy ω n:ℂ) • ψ.val n+spin (ψ.val n)+
      ∑ j, (((Real.sqrt ((n j:ℝ)+1):ℝ):ℂ) • A j (ψ.val (inc j n))+
        (lattice ω pos).incoming (letters spin A) ψ.val (.some j) n) := by
  let P := lattice ω pos
  let T := letters spin A
  have eq := P.action T ψ n
  rw [Fintype.sum_option] at eq
  have inc₀ : P.inc none n=n := rfl
  have id := P.incoming_at T ψ.val none n
  have onsite : P.incoming T ψ.val none n=(2:ℂ)⁻¹ • spin (ψ.val n) := by
    rw [inc₀] at id
    rw [id]; change (1:ℂ) • (star ((2:ℂ)⁻¹ • spin)) (ψ.val n)=_
    simp [star_smul,herm]
  have pair : (1:ℂ) • T none (ψ.val (P.inc none n))+P.incoming T ψ.val none n=spin (ψ.val n) := by
    rw [onsite,inc₀,one_smul]; change (2:ℂ)⁻¹ • spin (ψ.val n)+(2:ℂ)⁻¹ • spin (ψ.val n)=_
    rw [← add_smul]; norm_num
  change P.H T ψ n=_
  rw [eq]
  change (energy ω n:ℂ) • ψ.val n+
    (( (1:ℂ) • T none (ψ.val (P.inc none n))+P.incoming T ψ.val none n)+_) = _
  rw [pair,← add_assoc]; rfl

theorem creation_at (ω : J → ℝ) (pos : ∀ j, 0<ω j) (spin : E →L[ℂ] E) (A : J → E →L[ℂ] E)
    (ψ : Fock (Config J) E) (j : J) (n : Config J) :
    (lattice ω pos).incoming (letters spin A) ψ (.some j) (inc j n)=
      ((Real.sqrt ((n j:ℝ)+1):ℝ):ℂ) • star (A j) (ψ n) := (lattice ω pos).incoming_at _ _ (.some j) n

theorem creation_vacuum (ω : J → ℝ) (pos : ∀ j, 0<ω j) (spin : E →L[ℂ] E) (A : J → E →L[ℂ] E)
    (ψ : Fock (Config J) E) (j : J) (n : Config J) (zero : n j=0) :
    (lattice ω pos).incoming (letters spin A) ψ (.some j) n=0 := by
  classical
  have h : n∉Set.range (inc j) := by
    rintro ⟨v,hv⟩; have eq := congrFun hv j; simp [inc,zero] at eq
  change (if d : n∈Set.range (inc j) then _ else 0)=0
  rw [dif_neg h]

end
end MemoryProofs.FiniteModes

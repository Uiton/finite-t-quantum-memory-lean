import MemoryProofs.OccupationSpace
import MemoryProofs.ReservoirDomain

namespace MemoryProofs.FockHamiltonian
open Finset ContinuousLinearMap MemoryProofs.OccupationSpace MemoryProofs.ReservoirDomain
open scoped BigOperators Topology InnerProductSpace
noncomputable section
variable {Ω J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A finite set of raising edges in a countable occupation basis. The energy
and the ladder coefficients live on the original untruncated occupations. -/
structure Ladders (Ω J : Type*) where
  energy : Ω → ℝ
  positive : ∀ n, 0≤energy n
  inc : J → Ω ↪ Ω
  up : ∀ j n, energy n≤energy (inc j n)
  coeff : J → Ω → ℝ
  nonneg : ∀ j n, 0≤coeff j n
  c : ℝ
  cpos : 0≤c
  growth : ∀ j n, (coeff j n)^2≤c^2*(1+energy n)

namespace Ladders
variable (P : Ladders Ω J) {r : ℝ} (hr : 1≤r)
include hr in
theorem denom (n : Ω) : 0<P.energy n+r^2 := by nlinarith [P.positive n]

def free : Weight Ω where
  val n := (P.energy n+r^2)⁻¹
  bound := (r^2)⁻¹
  nonneg := by positivity
  size n := by
    rw [abs_of_pos (inv_pos.mpr (P.denom hr n))]
    exact inv_anti₀ (by positivity) (by linarith [P.positive n])

def nextFree (j : J) : Weight Ω where
  val n := (P.free hr).val (P.inc j n)
  bound := (P.free hr).bound
  nonneg := (P.free hr).nonneg
  size n := (P.free hr).size (P.inc j n)

include hr in
theorem weight_bound (j : J) (n : Ω) (y : ℝ) (hy : P.energy n≤y) :
    P.coeff j n/(y+r^2)≤P.c/r := by
  have yp : 0≤y := (P.positive n).trans hy
  have rp : 0<r := by linarith
  have dp : 0<y+r^2 := by positivity
  have hq : (P.coeff j n)^2≤P.c^2*(y+r^2) :=
    (P.growth j n).trans (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _))
  apply (div_le_div_iff₀ dp (by linarith : 0<r)).mpr
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (mul_nonneg P.cpos dp.le)
  rw [mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_right hq (sq_nonneg r)).trans
    (by rw [mul_assoc,pow_two (y+r^2)]; gcongr; linarith)

def weight (raised : Bool) (j : J) : Weight Ω where
  val n := P.coeff j n/(P.energy (if raised then P.inc j n else n)+r^2)
  bound := P.c/r
  nonneg := div_nonneg P.cpos (by linarith)
  size n := by
    rw [abs_of_nonneg (div_nonneg (P.nonneg j n) (P.denom hr _).le)]
    apply P.weight_bound hr; cases raised <;> simp [P.up]

variable (A : J → E →L[ℂ] E)
def down (j : J) := diagonal E (P.weight hr true j)*shift (P.inc j) (A j)
def creation (j : J) := star (shift (P.inc j) (A j))*diagonal E (P.weight hr false j)

omit [CompleteSpace E] in
private theorem intertwine (j : J) : shift (P.inc j) (A j)*diagonal E (P.free hr)=
    diagonal E (P.nextFree hr j)*shift (P.inc j) (A j) := by
  apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
  simp only [ContinuousLinearMap.mul_apply,diag_apply,shift_apply,map_smul,nextFree]

theorem edge_adjoint (j : J) : star (diagonal E (P.free hr)*P.down hr A j)=
    diagonal E (P.free hr)*P.creation hr A j := by
  have flip := congrArg star (P.intertwine hr A j)
  simp only [star_mul,diag_star] at flip
  have same : diagonal E (P.weight hr true j)*diagonal E (P.free hr)=
      diagonal E (P.nextFree hr j)*diagonal E (P.weight hr false j) := by
    apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
    simp only [ContinuousLinearMap.mul_apply,diag_apply,smul_smul]
    congr 1; simp [free,nextFree,weight,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  unfold down creation; rw [star_mul,star_mul,diag_star,diag_star,mul_assoc,same,← mul_assoc,← flip]
  simp only [mul_assoc]

variable [Fintype J]
def relative : Op Ω E := ∑ j, (P.down hr A j+P.creation hr A j)

theorem relative_bound : ‖P.relative hr A‖≤2*(∑ j, ‖A j‖)*P.c/r := by
  unfold relative; apply (norm_sum_le univ (fun j => P.down hr A j+P.creation hr A j)).trans
  calc _ ≤ ∑ j, ((P.c/r)*‖A j‖+‖A j‖*(P.c/r)) := by
            apply sum_le_sum; intro j _
            apply (norm_add_le (P.down hr A j) (P.creation hr A j)).trans; apply add_le_add
            · apply (norm_mul_le (diagonal E (P.weight hr true j)) (shift (P.inc j) (A j))).trans
              exact mul_le_mul (diag_norm (E := E) _) (shift_norm _ _) (norm_nonneg (shift (P.inc j) (A j))) (P.weight hr true j).nonneg
            · apply (norm_mul_le (star (shift (P.inc j) (A j))) (diagonal E (P.weight hr false j))).trans
              exact mul_le_mul (by rw [ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]; exact shift_norm _ _)
                (diag_norm (E := E) _) (norm_nonneg (diagonal E (P.weight hr false j))) (norm_nonneg (A j))
       _ = _ := by rw [sum_add_distrib,← mul_sum,← sum_mul]; ring

theorem paired : star (diagonal E (P.free hr)*P.relative hr A)=diagonal E (P.free hr)*P.relative hr A := by
  unfold relative; rw [mul_sum,star_sum]; apply sum_congr rfl; intro j _
  have a := P.edge_adjoint hr A j
  have b := congrArg star a; rw [star_star] at b
  rw [mul_add,star_add,a,← b,add_comm]

def reg := 2+2*(∑ j, ‖A j‖)*P.c
omit [CompleteSpace E] in
theorem reg_ge : 1≤P.reg A := by unfold reg; nlinarith [mul_nonneg (sum_nonneg (s := univ) fun j _ => norm_nonneg (A j)) P.cpos]
theorem reg_small : ‖P.relative (P.reg_ge A) A‖<1 := by
  apply (P.relative_bound (P.reg_ge A) A).trans_lt
  rw [div_lt_one (by linarith [P.reg_ge A] : 0<P.reg A)]; unfold reg; linarith

def R := diagonal E (P.free (P.reg_ge A))
omit [CompleteSpace E] in
theorem injective_R : Function.Injective (P.R A) := diag_injective _ (fun n => (inv_pos.mpr (P.denom (P.reg_ge A) n)).ne')
omit [CompleteSpace E] in
theorem dense_R : DenseRange (P.R A) := diag_dense _ (fun n => (inv_pos.mpr (P.denom (P.reg_ge A) n)).ne')

def H := graph (P.R A) (P.relative (P.reg_ge A) A) (P.injective_R A) ((P.reg A)^2)

/-- A genuine self-adjoint interacting operator on the free energy domain. -/
theorem selfAdjoint : IsSelfAdjoint (P.H A) := by
  apply graph_selfAdjoint _ _ _ (P.dense_R A) _ _ (P.reg_small A)
  intro x y
  let r := P.R A
  let k := P.relative (P.reg_ge A) A
  have sr : star r=r := diag_star _
  have eq : star k*r=r*k := by simpa [r,k,star_mul,diag_star,R] using P.paired (P.reg_ge A) A
  have adj (F : Op Ω E) (u v : Fock Ω E) : ⟪u,F v⟫_ℂ=⟪star F u,v⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left F v u).symm
  change ⟪x+k x,r y⟫_ℂ=⟪r x,y+k y⟫_ℂ
  rw [inner_add_left,inner_add_right,adj r x y,sr,adj r (k x) y,sr,adj k (r x) y]
  exact congrArg (fun T : Op Ω E => ⟪r x,y⟫_ℂ + ⟪T x,y⟫_ℂ) eq.symm

/-- Adjoint of a creation edge at a destination outside its image vanishes. -/
def incoming (ψ : Fock Ω E) (j : J) (n : Ω) : E := by
  classical
  exact if h : n∈Set.range (P.inc j) then
    (P.coeff j (Classical.choose h):ℂ) • star (A j) (ψ (Classical.choose h)) else 0

omit [Fintype J] in
theorem incoming_at (ψ : Fock Ω E) (j : J) (n : Ω) : P.incoming A ψ j (P.inc j n)=(P.coeff j n:ℂ) • star (A j) (ψ n) := by
  classical
  have h : P.inc j n∈Set.range (P.inc j) := ⟨n,rfl⟩
  simp [incoming,h,(P.inc j).injective (Classical.choose_spec h)]

/-- Coordinate action on every vector of the free domain. The upward and
lowering coefficients are those of the original ladder, with no regularizer. -/
theorem action (ψ : (P.H A).domain) (n : Ω) :
    P.H A ψ n=(P.energy n:ℂ) • (ψ.val n)+∑ j, ((P.coeff j n:ℂ) • A j (ψ.val (P.inc j n))+P.incoming A ψ.val j n) := by
  classical
  let e := LinearEquiv.ofInjective (P.R A).toLinearMap (P.injective_R A)
  obtain ⟨x,rfl⟩ := e.surjective ψ
  let r := P.reg A
  let η := P.R A x
  change graph (P.R A) _ (P.injective_R A) (r^2) (e x) n = (P.energy n:ℂ) • η n+_
  rw [graph_action]
  have p (k : Ω) : (P.energy k:ℂ)+(r^2:ℝ)≠0 := by exact_mod_cast (P.denom (P.reg_ge A) k).ne'
  have eta (k : Ω) : η k=(((P.energy k+r^2)⁻¹:ℝ):ℂ) • x k := rfl
  have drift : x n-((r^2:ℝ):ℂ) • η n=(P.energy n:ℂ) • η n := by
    rw [eta,smul_smul,smul_smul]
    have z : 1-((r^2:ℝ):ℂ)*(((P.energy n+r^2)⁻¹:ℝ):ℂ)=(P.energy n:ℂ)*(((P.energy n+r^2)⁻¹:ℝ):ℂ) := by
      have hn : (P.energy n:ℂ)+(r:ℂ)^2≠0 := by simpa using p n
      push_cast; field_simp [hn]
    calc _ = (1-((r^2:ℝ):ℂ)*(((P.energy n+r^2)⁻¹:ℝ):ℂ)) • x n := by rw [sub_smul,one_smul]
         _ = _ := by rw [z]
  have d (j : J) (k : Ω) : P.down (P.reg_ge A) A j x k=(P.coeff j k:ℂ) • A j (η (P.inc j k)) := by
    change ((P.coeff j k/(P.energy (P.inc j k)+r^2):ℝ):ℂ) • A j (x (P.inc j k))=_
    rw [eta,map_smul,smul_smul]; push_cast; rfl
  have c (j : J) : P.creation (P.reg_ge A) A j x n=P.incoming A η j n := by
    unfold creation; rw [ContinuousLinearMap.mul_apply]
    by_cases h : n∈Set.range (P.inc j)
    · obtain ⟨k,rfl⟩ := h
      rw [adj_at,diag_apply,incoming_at,eta,map_smul,map_smul,smul_smul]
      change ((P.coeff j k/(P.energy k+r^2):ℝ):ℂ) • _=_; push_cast; rfl
    · rw [adj_outside _ _ _ n h]; simp [incoming,h]
  have sumEval (v : J → Fock Ω E) : (∑ j, v j) n=∑ j, v j n := by rw [lp.coeFn_sum,Finset.sum_apply]
  change x n+P.relative (P.reg_ge A) A x n-((r^2:ℝ):ℂ) • η n=_
  rw [add_sub_right_comm,drift]; congr 1
  unfold relative; rw [ContinuousLinearMap.sum_apply,sumEval]; apply sum_congr rfl; intro j _
  exact congrArg₂ (·+·) (d j n) (c j)

/-- Recognize D(H) by square-summability of the free energy times the state. -/
theorem domain (ψ : Fock Ω E) : ψ∈(P.H A).domain ↔ Memℓp (fun n => (P.energy n:ℂ) • ψ n) 2 := by
  let a := (P.reg A)^2
  have pos n : (P.energy n:ℂ)+(a:ℂ)≠0 := by exact_mod_cast (P.denom (P.reg_ge A) n).ne'
  constructor
  · rintro ⟨x,rfl⟩
    have m := lp.memℓp (x-(a:ℂ) • P.R A x)
    convert m using 1; funext n
    change (P.energy n:ℂ) • ((P.R A) x n)=x n-(a:ℂ) • ((P.R A) x n)
    change (P.energy n:ℂ) • (((P.energy n+a)⁻¹:ℝ):ℂ) • x n=x n-(a:ℂ) • (((P.energy n+a)⁻¹:ℝ):ℂ) • x n
    rw [smul_smul,smul_smul]
    have eq : (P.energy n:ℂ)*(((P.energy n+a)⁻¹:ℝ):ℂ)=1-(a:ℂ)*(((P.energy n+a)⁻¹:ℝ):ℂ) := by push_cast; field_simp [pos n]
    rw [eq,sub_smul,one_smul]
  · intro hm
    let v : Fock Ω E := ⟨_,hm⟩
    refine ⟨v+(a:ℂ) • ψ,?_⟩
    apply lp.ext; funext n
    change (((P.energy n+a)⁻¹:ℝ):ℂ) • ((P.energy n:ℂ) • ψ n+(a:ℂ) • ψ n)=ψ n
    rw [← add_smul,smul_smul]; push_cast; rw [inv_mul_cancel₀ (pos n),one_smul]

end Ladders
end
end MemoryProofs.FockHamiltonian

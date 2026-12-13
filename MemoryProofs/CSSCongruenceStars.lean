import MemoryProofs.CSSCubeStars
import MemoryProofs.CSSStalkAction

namespace MemoryProofs.CSSCongruenceStars
open Finset Polynomial MulAction MemoryProofs.CSSCubeStars
open scoped Pointwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {D V G H F R : Type*} [Group G] [MulAction G V] [Group H] [Field F] [Fintype R]

/-- A finite orbit list, with finite stabilizers in the ambient group.
The three polynomials are the nonscalar coordinates of a cleared
quaternion representative in a basis starting with 1. -/
structure Charts (D V G R F : Type*) [Group G] [MulAction G V] [Field F] where
  vertex : R → D → V
  cover : ∀ v : D → V, ∃ r, ∃ a : G, a • vertex r=v
  finite : ∀ r, Finite (stabilizer G (vertex r))
  coeff : G → Fin 3 → F[X]
  scalar : ∀ g, (∀ k, coeff g k=0) → g=1

namespace Charts
variable (C : Charts D V G R F)

/-- One cutoff works for every modulus and every conjugate of every
vertex stabilizer. It does not involve a size of the deeper cover. -/
def cutoff : ℕ := by
  classical
  letI (r : R) : Fintype (stabilizer G (C.vertex r)) := @Fintype.ofFinite _ (C.finite r)
  exact univ.sup fun r => univ.sup fun g : stabilizer G (C.vertex r) =>
    univ.sup fun k => (C.coeff g k).natDegree

variable (π : G →* H) (p : F[X])
  (red : ∀ g : G, π g=1 → ∀ k, p ∣ C.coeff g k)
  (large : C.cutoff < p.natDegree)

include red large in
theorem stabilizer_trivial (r : R) (g : G) (hg : g • C.vertex r=C.vertex r)
    (hgπ : π g=1) : g=1 := by
  classical
  letI (s : R) : Fintype (stabilizer G (C.vertex s)) := @Fintype.ofFinite _ (C.finite s)
  apply C.scalar
  intro k
  by_contra nz
  apply (not_le_of_gt large)
  apply (natDegree_le_of_dvd (red g hgπ k) nz).trans
  unfold cutoff
  apply le_sup_of_le (mem_univ r)
  apply le_sup_of_le (mem_univ (⟨g,hg⟩ : stabilizer G (C.vertex r)))
  apply le_sup_of_le (mem_univ k)
  exact le_rfl

include red large in
theorem kernel_free (v : D → V) (g h : π.ker) (eq : g • v=h • v) : g=h := by
  obtain ⟨r,a,rfl⟩ := C.cover v
  change (g:G) • (a • C.vertex r)=(h:G) • (a • C.vertex r) at eq
  have fixed : (a⁻¹*((g:G)⁻¹*(h:G))*a) • C.vertex r=C.vertex r := by
    rw [mul_smul,mul_smul,mul_smul,← eq,inv_smul_smul,inv_smul_smul]
  have idπ : π (a⁻¹*((g:G)⁻¹*(h:G))*a)=1 := by
    simp [MonoidHom.mem_ker.mp g.property,MonoidHom.mem_ker.mp h.property]
  have e := C.stabilizer_trivial π p red large r _ fixed idπ
  rw [mul_assoc,inv_mul_eq_one,eq_comm,mul_eq_right,inv_mul_eq_one] at e
  exact Subtype.ext e

end Charts


variable [Fintype D] {I J L : Type*}

open scoped Classical in
def axes (x : Face D V) : Finset D := univ.filter fun k => Wide (x k)

theorem rank_step {x t : Face D V} (e : Step x t) :
    (axes t).card=(axes x).card+1 := by
  classical
  obtain ⟨_,r,a,b,other⟩ := e
  have eq : axes t=insert r (axes x) := by
    ext k
    by_cases h : k=r
    · subst k; simp [axes,b]
    · simp [axes,h,other _ h]
  rw [eq,card_insert_of_not_mem (by simp [axes,a])]

/-- A rank-complete transversal on the chosen congruence level.
Legality is inherited by subfaces with nonempty factors. -/
structure SectionData (D V G I J L : Type*) [Fintype D] [Group G] [MulAction G V]
    (x : I → Face D V) (y : J → Face D V) (z : L → Face D V) where
  legal : Face D V → Prop
  closed : ∀ a b, legal b → a ≤ b → (∀ i, (a i).Nonempty) → legal a
  stable : ∀ (g : G) b, legal b → legal (g • b)
  col : D → V → Bool
  pres : ∀ (g : G) i v, col i (g • v)=col i v
  proper : ∀ a, legal a → ∀ i, Set.InjOn (col i) (a i)
  live : ∀ i k, (x i k).Nonempty
  middle : ∀ j, legal (y j)
  top : ∀ l, legal (z l)
  n : ℕ
  rank : ∀ i, (axes (x i)).card=n
  sep : ∀ j k (g h : G), g • y j=h • y k → j=k
  reps : ∀ a, legal a → (axes a).card=n+1 → ∃ j, ∃ h : G, h • y j=a

variable {x : I → Face D V} {y : J → Face D V} {z : L → Face D V}

def Charts.domain (C : Charts D V G R F) (π : G →* H) (p : F[X])
    (red : ∀ g : G, π g=1 → ∀ k, p ∣ C.coeff g k)
    (large : C.cutoff < p.natDegree) (A : SectionData D V π.ker I J L x y z) :
    Domain π.ker x y z where
  col := A.col
  pres := A.pres
  free := C.kernel_free π p red large
  live := A.live
  middle j := A.proper _ (A.middle j)
  top l := A.proper _ (A.top l)
  sep := A.sep
  cover i l g t lo hi := A.reps t
    (A.closed _ _ (A.stable g _ (A.top l)) hi.1 (fun k => (A.live i k).mono (lo.1 k)))
    ((rank_step lo).trans (congrArg (· + 1) (A.rank i)))


open Matrix MemoryProofs.CSSQuotientChecks MemoryProofs.CSSCongruenceLift
open scoped Kronecker

variable {K : Type*} [Field K] {T : J → Type*} [∀ j, Fintype (T j)]
  {U W U' W' : Type*} [Fintype U] [Fintype W] [Fintype U'] [Fintype W']
  [DecidableEq U] [DecidableEq W] [DecidableEq U'] [DecidableEq W']

/-- Match the two actual incidence blocks to one local tensor chart,
allowing an independent change of basis at each intermediate stalk. -/
def Factors {B M : Type*} [Fintype M] [DecidableEq M] [Fintype B]
    (s : Matrix B Unit K) (t : Matrix Unit B K)
    (P : Matrix M Unit K) (Q : Matrix Unit M K) : Prop :=
  ∃ (e : Matrix B M K) (f : Matrix M B K), f*e=1 ∧ s=e*P ∧ t=Q*f

def Route {B : Type*} [Fintype B] (s : Matrix B Unit K) (t : Matrix Unit B K)
    (A : Matrix U' U K) (B' : Matrix W' W K)
    (P : Matrix (U × W) Unit K) (Q : Matrix Unit (U' × W') K) : Prop :=
  Factors s t ((A ⊗ₖ (1 : Matrix W W K))*P) (Q*((1 : Matrix U' U' K) ⊗ₖ B')) ∨
  Factors s t (((1 : Matrix U U K) ⊗ₖ B')*P) (Q*(A ⊗ₖ (1 : Matrix W' W' K)))

theorem Factors.cancel {B M : Type*} [Fintype M] [DecidableEq M] [Fintype B]
    {s : Matrix B Unit K} {t : Matrix Unit B K}
    {P : Matrix M Unit K} {Q : Matrix Unit M K} (h : Factors s t P Q) : t*s=Q*P := by
  obtain ⟨e,f,hf,rfl,rfl⟩ := h
  rw [Matrix.mul_assoc,← Matrix.mul_assoc f,hf,Matrix.one_mul]

theorem Route.value {B : Type*} [Fintype B] {s : Matrix B Unit K} {t : Matrix Unit B K}
    {A : Matrix U' U K} {B' : Matrix W' W K}
    {P : Matrix (U × W) Unit K} {Q : Matrix Unit (U' × W') K}
    (h : Route s t A B' P Q) : t*s=Q*(A ⊗ₖ B')*P := by
  rcases h with h|h <;> rw [h.cancel,← Matrix.mul_assoc,Matrix.mul_assoc Q,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

variable [CharP K 2] [Fintype J] {S Q : Type*} [Fintype S] [DecidableEq S]
  [Algebra (ZMod 2) K] [Group Q] [DecidableEq Q] [Fintype Q]

/-- The first congruence level removes vertex stabilizers. The second
map can be any finite quotient of that kernel. -/
theorem Charts.rows (C : Charts D V G R F) (π : G →* H) (p : F[X])
    (red : ∀ g : G, π g=1 → ∀ k, Ideal.Quotient.mk (Ideal.span {p}) (C.coeff g k)=0)
    (large : C.cutoff < p.natDegree) (A : SectionData D V π.ker I J L x y z)
    (a : Matrix (Sigma T) I K) (b : Matrix L (Sigma T) K)
    (lower : ∀ j i, a j i ≠ 0 → Inc π.ker (x i) (y j.1))
    (upper : ∀ l j, b l j ≠ 0 → Inc π.ker (y j.1) (z l))
    (chart : ∀ l i, ∃ m n u v : ℕ, ∃ (E : Matrix (Fin u) (Fin m) K) (B : Matrix (Fin v) (Fin n) K)
      (s : Matrix (Fin m × Fin n) Unit K) (t : Matrix Unit (Fin u × Fin v) K),
      ∀ j, CSSCubeStars.Path π.ker (x i) (y j) (z l) →
        Route (fun r _ => a ⟨j,r⟩ i) (fun _ r => b l ⟨j,r⟩) E B s t)
    (ρ : π.ker →* Q) (basis : Basis S (ZMod 2) K) :
    let X := (binary basis (liftTable a (fun j i => ρ (shift π.ker (x i) (y j.1)))))ᵀ
    let Z := binary basis (liftTable b (fun l j => ρ (shift π.ker (y j.1) (z l))))
    ∀ c d, ∑ i, X c i * Z d i=0 := by
  have h := C.domain π p (fun g hg k => Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (red g hg k))) large A
  apply h.binary_rows a b lower upper _ ρ basis
  intro l i j k hj hk
  obtain ⟨_,_,_,_,E,B,s,t,he⟩ := chart l i
  have eq := (he j hj).value.trans (he k hk).value.symm
  exact congrFun (congrFun eq ()) ()


open CSSStalkAction CSSProjectiveStalk
open scoped Classical
omit [Algebra (ZMod 2) K] [CharP K 2] in

/-- The two projective endpoint encoders give the same square in
either order. Each intermediate register has its own two local basis
changes, on the edge and on the still unevaluated polynomial. -/
theorem projective_square [Fintype F] [CharP F 2]
    (φ : F →+* K) (h : ℕ)
    (g₁ g₂ g₃ g₄ f₁ f₂ f₃ f₄ : Matrix (Fin 2) (Fin 2) F)
    (a₁ : g₁*f₁=1) (a₂ : g₂*f₂=1) (a₃ : g₃*f₃=1) (a₄ : g₄*f₄=1) :
    let q := Fintype.card F
    let u := low q h
    let v := high q h
    let E := encoder φ h u
    let B := encoder φ 0 v
    let e := action φ h u g₁ ⊗ₖ chart φ 0 v g₂
    let f := action φ h u f₁ ⊗ₖ chart φ 0 v f₂
    let e' := chart φ h u g₃ ⊗ₖ action φ 0 v g₄
    let f' := chart φ h u f₃ ⊗ₖ action φ 0 v f₄
    ∀ (P : Matrix (Fin (u+1) × Fin (v+1)) Unit K) (Q : Matrix Unit (Option F × Option F) K),
    Q*((1 : Matrix (Option F) (Option F) K) ⊗ₖ B)*f*(e*((E ⊗ₖ (1 : Matrix (Fin (v+1)) (Fin (v+1)) K))*P)) =
      Q*(E ⊗ₖ (1 : Matrix (Option F) (Option F) K))*f'*(e'*(((1 : Matrix (Fin (u+1)) (Fin (u+1)) K) ⊗ₖ B)*P)) := by
  intro q u v E B e f e' f' P Q
  obtain ⟨lo,hi,_⟩ := degrees q h Fintype.card_pos
  have l : f*e=1 := by
    unfold f e
    rw [← mul_kronecker_mul,inverse_action φ h u f₁ g₁ a₁,
      (chart_inverse φ 0 v hi g₂ f₂ a₂).1,one_kronecker_one]
  have r : f'*e'=1 := by
    unfold f' e'
    rw [← mul_kronecker_mul,(chart_inverse φ h u lo g₃ f₃ a₃).1,
      inverse_action φ 0 v f₄ g₄ a₄,one_kronecker_one]
  exact (Route.value (A:=E) (B':=B) (P:=P) (Q:=Q) (.inl ⟨e,f,l,rfl,rfl⟩)).trans
    (Route.value (A:=E) (B':=B) (P:=P) (Q:=Q) (.inr ⟨e',f',r,rfl,rfl⟩)).symm

end
end MemoryProofs.CSSCongruenceStars

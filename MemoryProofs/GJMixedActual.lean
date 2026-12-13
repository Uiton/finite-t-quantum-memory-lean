import MemoryProofs.GJComplement

namespace MemoryProofs.GJMixedActual
open GJComplement GJVerticalMatrix
open Matrix NumberField MulAction
open GJBase GJLocal GJActual GJTree GJDescent GJFaces GJFaceGeometry GJRows GJTransport
open GJStalkBlocks GJCoefficients GJStalk GJThree GJQuaternion
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I] {d : I → ℕ}
  (A : Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ} (mode : I → Bool)

local notation "P" => GJActual.places A ev

abbrev LocalIndex (h : I → ℕ) (q : Table A ev n) (i : I) :=
  basis (F:=fieldAt A i) (h i) (shape A ev q i) (mode i)

abbrev StalkIndex (h : I → ℕ) (q : Table A ev n) := ∀ i, LocalIndex A ev mode h q i

def mapAt (h : I → ℕ) (p q : Table A ev n) (g : (GJActual.group A).Gamma n) :
    Matrix (StalkIndex A ev mode h q) (StalkIndex A ev mode h p) (Coeff d) :=
  GJTensor.tensor (fun i => mixed (P i) (reduceAt A ev i) (residueEmbedding A i)
    (h i) (changeFrame (frame A ev p i).val (loc (group A) (P i) n g) (frame A ev q i).val)
    (shape A ev p i) (shape A ev q i) (mode i))

theorem mapAt_comp (h : I → ℕ) (p q r : Table A ev n)
    (g j : (GJActual.group A).Gamma n)
    (hg : ∀ i, Fits (P i) (changeFrame (frame A ev p i).val (loc (group A) (P i) n g)
      (frame A ev q i).val) (shape A ev p i) (shape A ev q i))
    (hj : ∀ i, Fits (P i) (changeFrame (frame A ev q i).val (loc (group A) (P i) n j)
      (frame A ev r i).val) (shape A ev q i) (shape A ev r i)) :
    mapAt A ev mode h q r j * mapAt A ev mode h p q g = mapAt A ev mode h p r (j*g) := by
  unfold mapAt
  rw [GJTensor.tensor_mul]
  apply congrArg GJTensor.tensor
  funext i
  rw [mixed_comp (P i) (reduceAt A ev i) (residueEmbedding A i) (h i)
    (kill A ev i) _ _ _ _ _ (hg i) (hj i) (mode i)]
  unfold changeFrame
  rw [map_mul]
  group

def quotientMap (h : I → ℕ) (p q : Table A ev n) (hp : Below A ev p q) :
    Matrix (StalkIndex A ev mode h q) (StalkIndex A ev mode h p) (Coeff d) :=
  mapAt A ev mode h p q (shift A ev q hp.choose)

omit [DecidableEq I] in
theorem quotientMap_mask (hn : 1 ≤ n) (h : I → ℕ) (p q : Table A ev n)
    (hp : Below A ev p q) (m : Mask I) (e : p=lower A ev m q) :
    quotientMap A ev mode h p q hp=mapAt A ev mode h p q (shift A ev q m) := by
  unfold quotientMap
  rw [shift_same A ev hn q _ m (hp.choose_spec.symm.trans e)]

theorem quotientMap_comp (hn : 1 ≤ n) (h : I → ℕ) (p q r : Table A ev n)
    (a : Below A ev p q) (b : Below A ev q r) (c : Below A ev p r) :
    quotientMap A ev mode h q r b * quotientMap A ev mode h p q a =
      quotientMap A ev mode h p r c := by
  obtain ⟨m,eq⟩ := b
  subst q
  obtain ⟨l,ep⟩ := a
  subst p
  rw [quotientMap_mask A ev mode hn h _ _ _ m rfl,quotientMap_mask A ev mode hn h _ _ _ l rfl,
    mapAt_comp A ev mode h _ _ _ _ _ (fits A ev _ l) (fits A ev _ m),shift_comp A ev hn,
    quotientMap_mask A ev mode hn h _ _ c (combine m l) (compose A ev m l r)]

section Differential

open GJHorizontal GJHorizontalFiber
local notation "Q" => Table A ev n
variable (hn : 1 ≤ n) (h : I → ℕ)

def coboundary : Matrix (Σ q : Q, StalkIndex A ev mode h q) (Σ q : Q, StalkIndex A ev mode h q) (Coeff d) :=
  fun q p => if e : Step A ev p.1 q.1 then
    quotientMap A ev mode h p.1 q.1 (step_below A ev e) q.2 p.2 else 0

omit [DecidableEq I] in
theorem coboundary_support (q p : Σ q : Q, StalkIndex A ev mode h q)
    (ne : coboundary A ev mode h q p ≠ 0) : Step A ev p.1 q.1 := by
  by_contra! e
  apply ne
  exact dif_neg e

theorem coboundary_square (hn : 1 ≤ n) [Fintype Q] :
    coboundary A ev (n:=n) mode h * coboundary A ev mode h=0 := by
  ext r p
  rw [Matrix.mul_apply,Matrix.zero_apply,Fintype.sum_sigma]
  let val (q : Q) := ∑ t : StalkIndex A ev mode h q,
    coboundary A ev mode h r ⟨q,t⟩ * coboundary A ev mode h ⟨q,t⟩ p
  change ∑ q, val q=0
  have zero (q : Q) (e : ¬ (Step A ev p.1 q ∧ Step A ev q r.1)) : val q=0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_contra! nz
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
    exact e ⟨coboundary_support A ev mode h _ _ b,coboundary_support A ev mode h _ _ a⟩
  have path (q : Q) (e : Step A ev p.1 q) (f : Step A ev q r.1)
      (c : Below A ev p.1 r.1) : val q=quotientMap A ev mode h p.1 r.1 c r.2 p.2 := by
    unfold val coboundary
    simp only [dif_pos e,dif_pos f]
    exact congrFun (congrFun
      (quotientMap_comp A ev mode hn h p.1 q r.1 (step_below A ev e) (step_below A ev f) c)
      r.2) p.2
  by_cases yes : ∃ q : Q, Step A ev p.1 q ∧ Step A ev q r.1
  · obtain ⟨q,a,b⟩ := yes
    obtain ⟨s,ne,cs,ds,all⟩ := diamond A ev a b
    let c := below_trans A ev (step_below A ev a) (step_below A ev b)
    rw [← Finset.sum_subset (Finset.subset_univ ({s,q} : Finset Q)),Finset.sum_pair ne]
    · rw [path s cs ds c,path q a b c,← two_mul,show (2:Coeff d)=0 from CharP.cast_eq_zero _ 2,zero_mul]
    · intro t _ ht
      exact zero t (fun e => ht (by simpa [or_comm] using all t e.1 e.2))
  · exact Finset.sum_eq_zero (fun q _ => zero q (fun e => yes ⟨q,e⟩))

def boundary : Matrix (Σ q : Q, StalkIndex A ev mode h q) (Σ q : Q, StalkIndex A ev mode h q) (Coeff d) :=
  (coboundary A ev mode h)ᵀ

theorem boundary_square (hn : 1 ≤ n) [Fintype Q] :
    boundary A ev (n:=n) mode h * boundary A ev mode h=0 := by
  simp only [boundary,← Matrix.transpose_mul,coboundary_square A ev mode h hn,Matrix.transpose_zero]

omit [DecidableEq I] in
theorem boundary_support (q p : Σ q : Q, StalkIndex A ev mode h q)
    (ne : boundary A ev mode h q p≠0) : Step A ev q.1 p.1 :=
  coboundary_support A ev mode h p q ne

end Differential
end
end MemoryProofs.GJMixedActual

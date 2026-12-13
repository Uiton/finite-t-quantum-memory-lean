import MemoryProofs.GJMixedFrames
import MemoryProofs.GJAnchorTensor

namespace MemoryProofs.GJMixedTensor
open Matrix NumberField
open GJFaces GJFaceGeometry GJBase GJStalkBlocks GJStalk GJAnchorFrames
open GJAnchoredFaces GJAnchoredFibers GJCoefficients
open GJMixedActual GJMixedFrames GJComplement
open GJAnchorTensor (FactorStep topology_step upperFT)
open GJMixedBlocks (pulledBlock restriction_at_anchor identity)
open GJRows GJActual GJTensor GJDescent
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

universe u w
variable {K : Type u} {I : Type w} [Field K] [NumberField K] [Fintype I] [DecidableEq I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (a : Table A ev n) (hn : 1 ≤ n) (mode : I → Bool) (tw : I → ℕ)

local notation "P" => GJActual.places A ev

abbrev At (i : I) :=
  Σ f : Factor A ev a i, (fun s => basis (F:=fieldAt A i) (tw i) s (mode i)) (factorShape A ev i f.val)

def chart : Fiber A ev (StalkIndex A ev mode tw) a ≃ (∀ i, At A ev a mode tw i) := by
  let e := upperProduct A ev hn a
  let T (i : I) (f : Factor A ev a i) :=
    (fun s => basis (F:=fieldAt A i) (tw i) s (mode i)) (factorShape A ev i f.val)
  let S := fun q : Upper A ev a => StalkIndex A ev mode tw q.val
  let D := fun g : (∀ i, Factor A ev a i) => ∀ i, T i (g i)
  have tr (s : Upper A ev a) : S s ≃ D (e s) :=
    Equiv.piCongrRight (fun i => Equiv.cast (congrArg ((fun s => basis (F:=fieldAt A i) (tw i) s (mode i)))
      (part_shape A ev a hn s i).symm))
  change (Σ q : Upper A ev a, S q) ≃ _
  refine (Equiv.sigmaCongr e tr).trans ?_
  exact
    { toFun := fun x i => ⟨x.1 i,x.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1,fun i => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [DecidableEq I] in
theorem chart_apply (p : Fiber A ev (StalkIndex A ev mode tw) a) (i : I) :
    chart A ev a hn mode tw p i=⟨part A ev a hn p.1 i,
      cast (congrArg ((fun s => basis (F:=fieldAt A i) (tw i) s (mode i))) (part_shape A ev a hn p.1 i).symm) (p.2 i)⟩ :=
  rfl

omit [DecidableEq I] in
private theorem factor_finite (i : I) : Finite (Factor A ev a i) := by
  cases e : shape A ev a i with
  | none =>
    exact Finite.of_injective (fun _ : Factor A ev a i => ()) (fun f g _ =>
      Subtype.ext ((fixed_edge A ev a i e f).trans (fixed_edge A ev a i e g).symm))
  | some b =>
    let e' := pinnedChart A ev a i b e
    exact Finite.of_injective e' e'.injective

instance atFinite (i : I) : Fintype (At A ev a mode tw i) := by
  letI : Finite (Factor A ev a i) := factor_finite A ev a i
  exact Fintype.ofFinite _

def axisDiff (i : I) : Matrix (At A ev a mode tw i) (At A ev a mode tw i) (Coeff d) :=
  fun x y => if FactorStep A ev a x.1 y.1 then
    (mixed (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
      ((normalized A ev a i x.1).val⁻¹*(normalized A ev a i y.1).val)
      (factorShape A ev i x.1.val) (factorShape A ev i y.1.val) (mode i))ᵀ x.2 y.2 else 0

def atomBlock {i : I} (f g : Factor A ev a i) :
    Matrix ((fun s => basis (F:=fieldAt A i) (tw i) s (mode i)) (factorShape A ev i f.val))
      ((fun s => basis (F:=fieldAt A i) (tw i) s (mode i)) (factorShape A ev i g.val)) (Coeff d) :=
  (mixed (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
      ((normalized A ev a i f).val⁻¹*(normalized A ev a i g).val)
      (factorShape A ev i f.val) (factorShape A ev i g.val) (mode i))ᵀ

def atomEntry {i : I} (f g : At A ev a mode tw i) : Coeff d :=
  atomBlock A ev a mode tw f.1 g.1 f.2 g.2

omit [DecidableEq I] in
theorem atomEntry_same {i : I} (f g : At A ev a mode tw i) (h : f.1=g.1) :
    atomEntry A ev a mode tw f g = (1 : Matrix (At A ev a mode tw i) (At A ev a mode tw i) (Coeff d)) f g := by
  rcases f with ⟨f,x⟩
  rcases g with ⟨g,y⟩
  change f=g at h
  subst g
  unfold atomEntry atomBlock
  simp only [inv_mul_cancel,identity,Matrix.transpose_one]
  simp [Matrix.one_apply,Sigma.mk.inj_iff]

omit [DecidableEq I] in
theorem axis_value {i : I} (f g : At A ev a mode tw i) :
    axisDiff A ev a mode tw i f g=if FactorStep A ev a f.1 g.1 then atomEntry A ev a mode tw f g else 0 := rfl

omit [DecidableEq I] in
theorem entry_cast {i : I} (f g : Factor A ev a i) (s t : Option Bool)
    (hs : factorShape A ev i f.val=s) (ht : factorShape A ev i g.val=t)
    (x : (fun s => basis (F:=fieldAt A i) (tw i) s (mode i)) s)
    (y : (fun s => basis (F:=fieldAt A i) (tw i) s (mode i)) t) :
    (mixed (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
      ((normalized A ev a i f).val⁻¹*(normalized A ev a i g).val) s t (mode i))ᵀ x y =
      atomEntry A ev a mode tw
        ⟨f,cast (congrArg ((fun s => basis (F:=fieldAt A i) (tw i) s (mode i))) hs.symm) x⟩
        ⟨g,cast (congrArg ((fun s => basis (F:=fieldAt A i) (tw i) s (mode i))) ht.symm) y⟩ := by
  subst s
  subst t
  rfl

omit [DecidableEq I] in
theorem normalized_entry (p q : Fiber A ev (StalkIndex A ev mode tw) a) :
    normalBlock A ev a hn mode tw p.1 q.1 p.2 q.2 =
      ∏ i, atomEntry A ev a mode tw (chart A ev a hn mode tw p i) (chart A ev a hn mode tw q i) := by
  apply Finset.prod_congr rfl
  intro i _
  rw [chart_apply,chart_apply]
  exact entry_cast A ev a mode tw _ _ _ _ (part_shape A ev a hn p.1 i)
    (part_shape A ev a hn q.1 i) (p.2 i) (q.2 i)

def axesSum : Matrix (∀ i, At A ev a mode tw i) (∀ i, At A ev a mode tw i) (Coeff d) :=
  ∑ i, oneAxis (axisDiff A ev a mode tw) i

theorem sum_normalized (p q : Fiber A ev (StalkIndex A ev mode tw) a) :
    axesSum A ev a mode tw (chart A ev a hn mode tw p) (chart A ev a hn mode tw q) =
      if Step A ev p.1.val q.1.val then normalBlock A ev a hn mode tw p.1 q.1 p.2 q.2 else 0 := by
  let x := chart A ev a hn mode tw p
  let y := chart A ev a hn mode tw q
  have xp (i : I) : (x i).1=part A ev a hn p.1 i := congrArg Sigma.fst (chart_apply A ev a hn mode tw p i)
  have yq (i : I) : (y i).1=part A ev a hn q.1 i := congrArg Sigma.fst (chart_apply A ev a hn mode tw q i)
  have support (j : I) (ne : oneAxis (axisDiff A ev a mode tw) j x y≠0) :
      FactorStep A ev a (x j).1 (y j).1 ∧ ∀ i, i≠j → x i=y i := by
    have nonzero := Finset.prod_ne_zero_iff.mp ne
    have zj := nonzero j (Finset.mem_univ j)
    have hs : FactorStep A ev a (x j).1 (y j).1 := by
      change (if j=j then axisDiff A ev a mode tw j else 1) (x j) (y j)≠0 at zj
      rw [if_pos rfl,axis_value] at zj
      split at zj
      · assumption
      · exact (zj rfl).elim
    refine ⟨hs,fun i hi => ?_⟩
    have zz := nonzero i (Finset.mem_univ i)
    change (if i=j then axisDiff A ev a mode tw i else 1) (x i) (y i)≠0 at zz
    rw [if_neg hi] at zz
    by_contra hn
    exact zz (Matrix.one_apply_ne hn)
  have step : Step A ev p.1.val q.1.val ↔
      ∃ i, FactorStep A ev a (x i).1 (y i).1 ∧ ∀ j, j≠i → (x j).1=(y j).1 := by
    simpa only [xp,yq] using topology_step A ev a hn p.1 q.1
  unfold axesSum
  rw [Matrix.sum_apply]
  by_cases e : Step A ev p.1.val q.1.val
  · rw [if_pos e,normalized_entry]
    obtain ⟨i,hi,others⟩ := step.mp e
    rw [Finset.sum_eq_single i]
    · apply Finset.prod_congr rfl
      intro j _
      change (if j=i then axisDiff A ev a mode tw j else 1) (x j) (y j)=_
      by_cases h : j=i
      · subst j
        rw [if_pos rfl,axis_value,if_pos hi]
      · rw [if_neg h,atomEntry_same A ev a mode tw _ _ (others j h)]
    · intro j _ hj
      by_contra nz
      have h := (support j nz).1
      rw [others j hj] at h
      exact h.1 h.2
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [if_neg e]
    apply Finset.sum_eq_zero
    intro j _
    by_contra nz
    obtain ⟨h,eq⟩ := support j nz
    exact e (step.mpr ⟨j,h,fun i hi => congrArg Sigma.fst (eq i hi)⟩)

include hn in
omit [DecidableEq I] in
theorem actual_entry 
    (p q : Fiber A ev (StalkIndex A ev mode tw) a) :
    anchored A ev (StalkIndex A ev mode tw) a (GJMixedActual.boundary A ev mode tw) p q =
      if Step A ev p.1.val q.1.val then (pulledBlock A ev mode tw a p.1 q.1)ᵀ p.2 q.2 else 0 := by
  change GJMixedActual.coboundary A ev mode tw ⟨q.1.val,q.2⟩ ⟨p.1.val,p.2⟩=_
  unfold GJMixedActual.coboundary
  by_cases h : Step A ev p.1.val q.1.val
  · simp only [dif_pos h,if_pos h,Matrix.transpose_apply]
    rw [restriction_at_anchor A ev mode tw hn a p.1 q.1 (step_below A ev h)]
  · rw [dif_neg h,if_neg h]

section FiberConjugation

variable [Fintype (Table A ev n)]

attribute [local instance] GJAnchorTensor.upperFT

local instance tensorFiberFT : Fintype (Fiber A ev (StalkIndex A ev mode tw) a) :=
  inferInstanceAs (Fintype (Σ q : Upper A ev a, StalkIndex A ev mode tw q.val))

def matrixOf (inv : Bool) : Matrix (Fiber A ev (StalkIndex A ev mode tw) a)
    (Fiber A ev (StalkIndex A ev mode tw) a) (Coeff d) :=
  blockDiagonal' (fun q : Upper A ev a => transportFrame A ev a hn mode tw q inv)

theorem matrix_inverse :
    matrixOf A ev a hn mode tw true * matrixOf A ev a hn mode tw false=1 ∧
      matrixOf A ev a hn mode tw false * matrixOf A ev a hn mode tw true=1 := by
  unfold matrixOf
  rw [← blockDiagonal'_mul,← blockDiagonal'_mul]
  have h (inv : Bool) :
      (fun q : Upper A ev a => transportFrame A ev a hn mode tw q inv *
        transportFrame A ev a hn mode tw q (!inv))=1 := by
    funext q
    cases inv
    · exact (transport_inverse A ev a hn mode tw q).1
    · exact (transport_inverse A ev a hn mode tw q).2
  change blockDiagonal' (fun q => _) = _ ∧ blockDiagonal' (fun q => _) = _
  rw [show (fun q : Upper A ev a => transportFrame A ev a hn mode tw q true *
      transportFrame A ev a hn mode tw q false)=1 from h true,
    show (fun q : Upper A ev a => transportFrame A ev a hn mode tw q false *
      transportFrame A ev a hn mode tw q true)=1 from h false,blockDiagonal'_one]
  constructor <;> ext i j <;> simp [Matrix.one_apply]

theorem mul_left (D : Matrix (Fiber A ev (StalkIndex A ev mode tw) a)
      (Fiber A ev (StalkIndex A ev mode tw) a) (Coeff d))
    (p q : Fiber A ev (StalkIndex A ev mode tw) a) (inv : Bool) :
    (matrixOf A ev a hn mode tw inv * D) p q =
      ∑ j : StalkIndex A ev mode tw p.1.val, transportFrame A ev a hn mode tw p.1 inv p.2 j * D ⟨p.1,j⟩ q := by
  -- The finite sum can be taken in the quotient's dependent sum.
  rw [Matrix.mul_apply]
  change (∑ x : Σ t : Upper A ev a, StalkIndex A ev mode tw t.val,
    blockDiagonal' (fun t => transportFrame A ev a hn mode tw t inv) ⟨p.1,p.2⟩ x * D x q)=_
  rw [Fintype.sum_sigma,Finset.sum_eq_single p.1]
  · apply Finset.sum_congr rfl
    intro x _
    rw [blockDiagonal'_apply_eq]
  · intro t _ ne
    apply Finset.sum_eq_zero
    intro x _
    rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm ne),zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem mul_right (D : Matrix (Fiber A ev (StalkIndex A ev mode tw) a)
      (Fiber A ev (StalkIndex A ev mode tw) a) (Coeff d))
    (p q : Fiber A ev (StalkIndex A ev mode tw) a) (inv : Bool) :
    (D * matrixOf A ev a hn mode tw inv) p q =
      ∑ j : StalkIndex A ev mode tw q.1.val, D p ⟨q.1,j⟩ * transportFrame A ev a hn mode tw q.1 inv j q.2 := by
  rw [Matrix.mul_apply]
  change (∑ x : Σ t : Upper A ev a, StalkIndex A ev mode tw t.val,
    D p x * blockDiagonal' (fun t => transportFrame A ev a hn mode tw t inv) x ⟨q.1,q.2⟩)=_
  rw [Fintype.sum_sigma,Finset.sum_eq_single q.1]
  · apply Finset.sum_congr rfl
    intro x _
    rw [blockDiagonal'_apply_eq]
  · intro t _ ne
    apply Finset.sum_eq_zero
    intro x _
    rw [blockDiagonal'_apply_ne _ _ _ ne,mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The block diagonal inverse-transpose transport works for the
entire anchored boundary, including pairs outside the incidence. -/
theorem conjugation :
    let D := anchored A ev (StalkIndex A ev mode tw) a (GJMixedActual.boundary A ev mode tw)
    let N := (axesSum A ev a mode tw).submatrix (chart A ev a hn mode tw) (chart A ev a hn mode tw)
    matrixOf A ev a hn mode tw true * D = N * matrixOf A ev a hn mode tw true := by
  intro D N
  ext p q
  rw [mul_left A ev a hn mode tw,mul_right A ev a hn mode tw]
  by_cases h : Step A ev p.1.val q.1.val
  · have l (j : StalkIndex A ev mode tw p.1.val) : D ⟨p.1,j⟩ q =
        (pulledBlock A ev mode tw a p.1 q.1)ᵀ j q.2 := by
      simp only [D,actual_entry A ev a hn mode tw,if_pos h]
    have r (j : StalkIndex A ev mode tw q.1.val) : N p ⟨q.1,j⟩ =
        normalBlock A ev a hn mode tw p.1 q.1 p.2 j := by
      exact (sum_normalized A ev a hn mode tw p ⟨q.1,j⟩).trans (if_pos h)
    simp only [l,r,← Matrix.mul_apply]
    exact congrFun (congrFun (conjugates_block A ev a hn mode tw p.1 q.1 (step_below A ev h)) p.2) q.2
  · have l (j : StalkIndex A ev mode tw p.1.val) : D ⟨p.1,j⟩ q=0 := by
      simp only [D,actual_entry A ev a hn mode tw,if_neg h]
    have r (j : StalkIndex A ev mode tw q.1.val) : N p ⟨q.1,j⟩=0 :=
      (sum_normalized A ev a hn mode tw p ⟨q.1,j⟩).trans (if_neg h)
    simp only [l,r,Matrix.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero]

theorem conjugation_eq :
    let D := anchored A ev (StalkIndex A ev mode tw) a (GJMixedActual.boundary A ev mode tw)
    let N := (axesSum A ev a mode tw).submatrix (chart A ev a hn mode tw) (chart A ev a hn mode tw)
    matrixOf A ev a hn mode tw true * D * matrixOf A ev a hn mode tw false = N := by
  dsimp only
  rw [conjugation A ev a hn mode tw,Matrix.mul_assoc,(matrix_inverse A ev a hn mode tw).1,Matrix.mul_one]

end FiberConjugation

end
end MemoryProofs.GJMixedTensor

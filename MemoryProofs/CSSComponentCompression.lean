import MemoryProofs.CSSSyndromePath
import MemoryProofs.BranchExpansion

namespace MemoryProofs.CSSComponentCompression
open Matrix Finset Barrier CSSSyndromePath
open scoped Classical Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {P Z X J K' : Type*} [Fintype P]
variable (H : Bits P →+ Bits Z) (K : Bits P →+ Bits X)
local notation "S" => State H K

private theorem bits_cancel {B : Type*} (v : Bits B) : v+v=0 := by
  funext i
  change v i+v i=0
  rw [← two_mul,show (2:ZMod 2)=0 from CharP.cast_eq_zero _ 2,zero_mul]

theorem step_reverse {wz wx : ℕ} {s t : S} (h : Step H K wz wx s t) :
    Step H K wz wx t s := by
  obtain ⟨z,x,wz',wx',hz,hx⟩ := h
  refine ⟨z,x,wz',wx',?_,?_⟩
  · rw [hz,add_assoc,bits_cancel,add_zero]
  · rw [hx,add_assoc,bits_cancel,add_zero]

theorem step_append {wz wx vz vx : ℕ} {s t u : S}
    (h : Step H K wz wx s t) (g : Step H K vz vx t u) :
    Step H K (wz+vz) (wx+vx) s u := by
  obtain ⟨a,b,wa,wb,ha,hb⟩ := h
  obtain ⟨c,d,wc,wd,hc,hd⟩ := g
  refine ⟨a+c,b+d,(CSSLocalSyndrome.weight_add a c).trans (Nat.add_le_add wa wc),
    (CSSLocalSyndrome.weight_add b d).trans (Nat.add_le_add wb wd),?_,?_⟩
  · rw [hc,ha,map_add,add_assoc]
  · rw [hd,hb,map_add,add_assoc]

theorem step_same (wz wx : ℕ) (s : S) : Step H K wz wx s s := by
  refine ⟨0,0,by simp [weight],by simp [weight],by simp,by simp⟩

theorem step_mono {wz wx vz vx : ℕ} {s t : S}
    (h : Step H K wz wx s t) (bz : wz≤vz) (bx : wx≤vx) : Step H K vz vx s t := by
  obtain ⟨a,b,wa,wb,ha,hb⟩ := h
  exact ⟨a,b,wa.trans bz,wb.trans bx,ha,hb⟩

theorem step_swap {wz wx : ℕ} {s t : S}
    (h : Step H K wz wx s t) : Step K H wx wz s.swap t.swap := by
  obtain ⟨a,b,wa,wb,ha,hb⟩ := h
  exact ⟨b,a,wb,wa,hb,ha⟩

/-- The matrix may act within a degenerate syndrome with arbitrary
logical multiplicity. Each nonzero entry only certifies a syndrome edge. -/
def LocalEntries (label : J → S) (wz wx : ℕ) (A : Matrix J J ℂ) : Prop :=
  ∀ i j, A i j≠0 → Step H K wz wx (label j) (label i)

theorem LocalEntries.mul [Fintype J] {label : J → S} {wz wx vz vx : ℕ}
    {A B : Matrix J J ℂ}
    (h : LocalEntries H K label wz wx A) (g : LocalEntries H K label vz vx B) :
    LocalEntries H K label (vz+wz) (vx+wx) (A*B) := by
  intro i j nz
  by_contra no
  apply nz
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_contra prod
  exact no (step_append H K (g k j (fun z => prod (by rw [z,mul_zero])))
    (h i k (fun z => prod (by rw [z,zero_mul]))))

theorem LocalEntries.add {label : J → S} {wz wx : ℕ} {A B : Matrix J J ℂ}
    (h : LocalEntries H K label wz wx A) (g : LocalEntries H K label wz wx B) :
    LocalEntries H K label wz wx (A+B) := by
  intro i j nz
  by_contra no
  have a : A i j=0 := by by_contra hne; exact no (h i j hne)
  have b : B i j=0 := by by_contra hne; exact no (g i j hne)
  exact nz (by simp [a,b])

theorem LocalEntries.sum {F : Type*} (s : Finset F) {label : J → S} {wz wx : ℕ}
    (A : F → Matrix J J ℂ) (h : ∀ a ∈ s, LocalEntries H K label wz wx (A a)) :
    LocalEntries H K label wz wx (∑ a ∈ s, A a) := by
  intro i j nz
  by_contra no
  apply nz
  rw [Matrix.sum_apply]
  exact sum_eq_zero (fun a ha => by by_contra e; exact no (h a ha i j e))

theorem LocalEntries.smul {label : J → S} {wz wx : ℕ} {A : Matrix J J ℂ}
    (h : LocalEntries H K label wz wx A) (c : ℂ) :
    LocalEntries H K label wz wx (c • A) := by
  intro i j nz
  apply h i j
  intro zero
  exact nz (by simp [zero])

theorem LocalEntries.diagonal [DecidableEq J] {label : J → S} (wz wx : ℕ) (v : J → ℂ) :
    LocalEntries H K label wz wx (Matrix.diagonal v) := by
  intro i j nz
  have eq : i=j := by by_contra h; exact nz (Matrix.diagonal_apply_ne _ h)
  subst i
  exact step_same H K wz wx _

theorem LocalEntries.tensor {label : J → S} {wz wx : ℕ} {A : Matrix J J ℂ}
    (h : LocalEntries H K label wz wx A) (B : Matrix K' K' ℂ) :
    LocalEntries H K (label ∘ Prod.fst : J × K' → S) wz wx (A ⊗ₖ B) := by
  intro i j nz
  apply h i.1 j.1
  intro zero
  exact nz (by rw [Matrix.kronecker_apply,zero,zero_mul])

def selector (p : J → Prop) : Matrix J J ℂ := Matrix.diagonal (fun i => if p i then 1 else 0)

def compress [Fintype J] (p : J → Prop) (A : Matrix J J ℂ) : Matrix J J ℂ :=
  selector p * A * selector p

theorem select_entry [Fintype J] (p q : J → Prop) (A : Matrix J J ℂ) (i j : J) :
    (selector p*A*selector q) i j=if p i ∧ q j then A i j else 0 := by
  by_cases a : p i <;> by_cases b : q j <;>
    simp [selector,Matrix.mul_diagonal,Matrix.diagonal_mul,a,b]

theorem selector_square [Fintype J] (p : J → Prop) :
    selector p * selector p=selector p := by
  unfold selector
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : p i <;> simp [h]

theorem selector_compl [Fintype J] (p : J → Prop) :
    selector p + selector (fun i => ¬ p i) = (1:Matrix J J ℂ) := by
  ext i j
  by_cases eq : i=j
  · subst j
    by_cases h : p i <;> simp [selector,h]
  · simp [selector,Matrix.diagonal_apply_ne,Matrix.one_apply_ne,eq]

section Band
variable [Fintype Z] [Fintype X]

def low (label : J → S) (E : ℝ) (i : J) : Prop := Below H K E (label i)

def component (label : J → S) (wz wx : ℕ) (E : ℝ) (i : J) : Prop :=
  low H K label E i ∧ Reaches H K wz wx (Below H K E) 0 (label i)

variable (label : J → State H K) (wz wx : ℕ) (E : ℝ)

theorem component_step {i j : J} (move : Step H K wz wx (label j) (label i))
    (src : component H K label wz wx E j) (dst : low H K label E i) :
    component H K label wz wx E i := by
  refine ⟨dst,?_⟩
  exact Relation.ReflTransGen.tail src.2 ⟨move,dst⟩

theorem disconnected_entry {A : Matrix J J ℂ}
    (h : LocalEntries H K label wz wx A) {i j : J}
    (src : component H K label wz wx E j) (dst : low H K label E i)
    (other : ¬ component H K label wz wx E i) : A i j=0 := by
  by_contra ne
  exact other (component_step H K label wz wx E (h i j ne) src dst)

theorem compressed_commute [Fintype J] {A : Matrix J J ℂ}
    (h : LocalEntries H K label wz wx A) :
    Commute (compress (low H K label E) A) (selector (component H K label wz wx E)) := by
  change compress (low H K label E) A * selector (component H K label wz wx E) =
    selector (component H K label wz wx E) * compress (low H K label E) A
  ext i j
  simp only [selector,Matrix.mul_diagonal,Matrix.diagonal_mul]
  have entry : compress (low H K label E) A i j =
      if low H K label E i ∧ low H K label E j then A i j else 0 :=
    select_entry (low H K label E) (low H K label E) A i j
  rw [entry]
  by_cases ci : component H K label wz wx E i <;> by_cases cj : component H K label wz wx E j
  · simp [ci,cj]
  · by_cases a : low H K label E j
    · have z : A i j=0 := by
        by_contra nz
        exact cj (component_step H K label wz wx E (step_reverse H K (h i j nz)) ci a)
      simp [ci,cj,z]
    · simp [ci,cj,a]
  · by_cases a : low H K label E i
    · have z := disconnected_entry H K label wz wx E h cj a ci
      simp [ci,cj,z]
    · simp [ci,cj,a]
  · simp [ci,cj]

/-- A nonzero entry leaving the component has to land above the cutoff. -/
theorem exit_through_high [Fintype J] {A : Matrix J J ℂ}
    (h : LocalEntries H K label wz wx A) :
    selector (fun i => ¬ component H K label wz wx E i)*A*selector (component H K label wz wx E)=
      selector (fun i => ¬ low H K label E i)*A*selector (component H K label wz wx E) := by
  ext i j
  rw [select_entry,select_entry]
  by_cases src : component H K label wz wx E j
  · by_cases dst : low H K label E i
    · by_cases c : component H K label wz wx E i
      · simp [src,dst,c]
      · simp [src,dst,c,disconnected_entry H K label wz wx E h src dst c]
    · have nc : ¬ component H K label wz wx E i := fun h => dst h.1
      simp [src,dst,nc]
  · simp [src]

/-- A list of compressed factors remains block diagonal. -/
theorem compressed_product [Fintype J] (As : List (Matrix J J ℂ))
    (locals : ∀ A ∈ As, LocalEntries H K label wz wx A) :
    Commute ((As.map (compress (low H K label E))).prod)
      (selector (component H K label wz wx E)) := by
  induction As with
  | nil => simp
  | cons A As ih =>
    change Commute (compress (low H K label E) A*(As.map (compress (low H K label E))).prod)
      (selector (component H K label wz wx E))
    exact (compressed_commute H K label wz wx E (locals A (by simp))).mul_left
      (ih (fun B h => locals B (by simp [h])))

theorem compressed_power [Fintype J] {A : Matrix J J ℂ}
    (h : LocalEntries H K label wz wx A) (n : ℕ) :
    Commute ((compress (low H K label E) A)^n) (selector (component H K label wz wx E)) :=
  (compressed_commute H K label wz wx E h).pow_left n

theorem compressed_exp [Fintype J] [DecidableEq J] {A : Matrix J J ℂ}
    (h : LocalEntries H K label wz wx A) (z : ℂ) :
    Commute (BranchExpansion.heat (compress (low H K label E) A) z)
      (selector (component H K label wz wx E)) :=
  ((compressed_commute H K label wz wx E h).smul_left z).exp_left ℂ

end Band
end
end MemoryProofs.CSSComponentCompression

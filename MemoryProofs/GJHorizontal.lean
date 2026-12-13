import MemoryProofs.GJFaceFlags

namespace MemoryProofs.GJHorizontal
open GJBase GJFaces GJFaceGeometry GJFaceFlags GJVertexStalk GJCoefficients
open Matrix NumberField
open scoped BigOperators Classical Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 140000

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] {d : I → ℕ}
  (A : Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}

local notation "Q" => Table A ev n
variable (F : Type*) [Field F] [CharP F 2]

def tableFintype (hn : 1 ≤ n) : Fintype Q :=
  letI := (GJFaces.reps A ev n hn).1
  Fintype.ofFinite _

def boundary : Matrix Q Q F :=
  fun p q => if Step A ev p q then 1 else 0

theorem boundary_square [Fintype Q] :
    boundary A ev F (n:=n) * boundary A ev F=0 := by
  ext p q
  rw [Matrix.mul_apply,Matrix.zero_apply]
  have vanish (t : Q) (h : ¬ (Step A ev p t ∧ Step A ev t q)) :
      boundary A ev F p t * boundary A ev F t q=0 := by
    by_cases hp : Step A ev p t <;> by_cases hq : Step A ev t q <;>
      simp_all [boundary]
  by_cases path : ∃ t : Q, Step A ev p t ∧ Step A ev t q
  · obtain ⟨t,hp,hq⟩ := path
    obtain ⟨s,ne,sp,sq,only⟩ := diamond A ev hp hq
    rw [← Finset.sum_subset (Finset.subset_univ ({s,t} : Finset Q)),Finset.sum_pair ne]
    · simp only [boundary,if_pos sp,if_pos sq,if_pos hp,if_pos hq,mul_one]
      rw [one_add_one_eq_two]
      exact (CharP.cast_eq_zero F 2 : (2:F)=0)
    · intro j _ hj
      exact vanish j (fun h => hj (by simpa [or_comm] using only j h.1 h.2))
  · exact Finset.sum_eq_zero (fun t _ => vanish t (fun h => path ⟨t,h⟩))

/-- A coordinate of a flag stores the upper stalk coordinate and a lower
face. The lower face need only be incident to the chosen upper orbit. -/
def Legal {S : Q → Type*} (f : Q × Sigma S) : Prop :=
  Below A ev f.1 f.2.1

abbrev Flag (S : Q → Type*) := {f : Q × Sigma S // Legal A ev (n:=n) f}

variable {S : Q → Type*}

def horizontal {S : Q → Type*} :
    Matrix (Flag A ev (n:=n) S) (Flag A ev (n:=n) S) F :=
  fun x y => if Step A ev y.val.1 x.val.1 ∧ x.val.2=y.val.2 then 1 else 0

def vertical {S : Q → Type*} (D : Matrix (Sigma S) (Sigma S) F) :
    Matrix (Flag A ev (n:=n) S) (Flag A ev (n:=n) S) F :=
  fun x y => if x.val.1=y.val.1 then D x.val.2 y.val.2 else 0

omit [CharP F 2] in
theorem horizontal_entry {S : Q → Type*} (x y : Flag A ev (n:=n) S) :
    horizontal A ev F x y = if Step A ev y.val.1 x.val.1 ∧ x.val.2=y.val.2 then 1 else 0 := rfl

omit [CharP F 2] in
theorem horizontal_preserves_upper {S : Q → Type*} (x y : Flag A ev (n:=n) S)
    (h : horizontal A ev F x y≠0) :
    x.val.2=y.val.2 ∧ rank A ev x.val.1=rank A ev y.val.1+1 := by
  rw [horizontal_entry] at h
  split at h
  · rename_i e
    exact ⟨e.2,rank_step A ev e.1⟩
  · exact (h rfl).elim

omit [CharP F 2] in
theorem vertical_support {S : Q → Type*} (D : Matrix (Sigma S) (Sigma S) F)
    (good : ∀ i j, D i j ≠ 0 → Step A ev i.1 j.1)
    (x y : Flag A ev (n:=n) S) (h : vertical A ev F D x y≠0) :
    x.val.1=y.val.1 ∧ rank A ev y.val.2.1=rank A ev x.val.2.1+1 := by
  unfold vertical at h
  split at h
  · rename_i eq
    exact ⟨eq,rank_step A ev (good _ _ h)⟩
  · exact (h rfl).elim

theorem flag_equations {S : Q → Type*} [Fintype Q] [∀ q, Fintype (S q)]
    (D : Matrix (Sigma S) (Sigma S) F)
    (d2 : D*D=0) (good : ∀ i j, D i j ≠ 0 → Step A ev i.1 j.1) :
    horizontal A ev F (S:=S) * horizontal A ev F=0 ∧
    vertical A ev F D * vertical A ev F D=0 ∧
    horizontal A ev F * vertical A ev F D=vertical A ev F D * horizontal A ev F := by
  let R : Q × Sigma S → Prop := Legal A ev (n:=n)
  let B := (boundary A ev F (n:=n))ᵀ
  have a2 : B * B=0 := by
    simp only [B,← Matrix.transpose_mul,boundary_square,Matrix.transpose_zero]
  have H : horizontal A ev F (S:=S) =
      CSSFlagGeometry.restrictTo R (B ⊗ₖ (1 : Matrix (Sigma S) (Sigma S) F)) := by
    ext x y
    rw [horizontal_entry]
    change _=(if Step A ev y.val.1 x.val.1 then 1 else 0) *
      (1 : Matrix (Sigma S) (Sigma S) F) x.val.2 y.val.2
    by_cases s : Step A ev y.val.1 x.val.1 <;> by_cases e : x.val.2=y.val.2 <;>
      simp [s,e,Matrix.one_apply]
  have V : vertical A ev F D =
      CSSFlagGeometry.restrictTo R ((1 : Matrix Q Q F) ⊗ₖ D) := by
    ext x y
    change (if x.val.1=y.val.1 then D x.val.2 y.val.2 else 0) =
      (1 : Matrix Q Q F) x.val.1 y.val.1 * D x.val.2 y.val.2
    by_cases e : x.val.1=y.val.1 <;> simp [e,Matrix.one_apply]
  rw [H,V]
  refine CSSFlagGeometry.flag_differentials R B D a2 d2 ?_ ?_
  · intro i j k h eq
    have s : Step A ev j i := by
      by_contra ne
      apply eq
      exact if_neg ne
    exact below_trans A ev (step_below A ev s) h
  · intro i j k h eq
    exact below_trans A ev h (step_below A ev (good _ _ eq))

end
end MemoryProofs.GJHorizontal

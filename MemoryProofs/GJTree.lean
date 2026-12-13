import MemoryProofs.GJQuaternion

namespace MemoryProofs.GJTree
open Matrix MemoryProofs.GJThree MemoryProofs.GJQuaternion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K L : Type*} [Field K] [Field L] {a b : K}

abbrev Vec (L : Type*) := Fin 2 → L

def move (g : (Mat L)ˣ) (v : Set (Vec L)) := (g.val.mulVec '' v)

theorem move_mul (g h : (Mat L)ˣ) (v : Set (Vec L)) :
    move (g*h) v=move g (move h v) := by
  simp [move,Set.image_image,Matrix.mulVec_mulVec]

@[simp] theorem move_one (v : Set (Vec L)) : move 1 v=v := by
  simp [move]

def standard (R : Subring L) := {v : Vec L | ∀ i, v i ∈ R}

theorem preserves (g : (Mat L)ˣ) (R : Subring L) :
    move g (standard R) ⊆ standard R ↔ ∀ i j, g.val i j ∈ R := by
  constructor
  · intro h i j
    let v : Vec L := Pi.single j 1
    have hv : v ∈ standard R := by
      intro k
      by_cases e : k=j <;> simp [v,Pi.single_apply,e,R.one_mem,R.zero_mem]
    have e := (show ∀ k, (g.val *ᵥ v) k ∈ R from h ⟨v,hv,rfl⟩) i
    simpa [v,Matrix.mulVec,dotProduct,Pi.single_apply] using e
  · rintro h _ ⟨v,hv,rfl⟩ i
    unfold Matrix.mulVec dotProduct
    apply R.sum_mem
    exact fun j _ => R.mul_mem (h i j) (hv j)

theorem fixes (g : (Mat L)ˣ) (R : Subring L) :
    move g (standard R)=standard R ↔
      (∀ i j, g.val i j ∈ R) ∧ (∀ i j, g.inv i j ∈ R) := by
  rw [← preserves,show g.inv=(g⁻¹).val from rfl,← preserves]
  have e : move g⁻¹ (move g (standard R)) = standard R := by rw [← move_mul,inv_mul_cancel,move_one]
  constructor
  · intro h
    exact ⟨h.le,by rw [h] at e; exact e.le⟩
  · rintro ⟨h,k⟩
    apply Set.Subset.antisymm h
    have u := Set.image_mono (f:=g.val.mulVec) k
    change move g (move g⁻¹ (standard R)) ⊆ _ at u
    rwa [← move_mul,mul_inv_cancel,move_one] at u

/-- The two normalized lattice orbits use the standard lattice and
its image by the matrix exchanging the endpoints of the base edge. -/
structure Place (a b : K) (L : Type*) [Field L] where
  split : Split a b L
  R : Subring L
  π : L
  nz : π ≠ 0
  nonunit : π⁻¹ ∉ R
  mem : π ∈ R

namespace Place
variable (P : Place a b L)

def swap : (Mat L)ˣ where
  val := !![0,1;P.π,0]
  inv := !![0,P.π⁻¹;1,0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_fin_two,one_apply,P.nz]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_fin_two,one_apply,P.nz]

def origin (c : Bool) : (Mat L)ˣ := if c then P.swap else 1

theorem exchange (g : (Mat L)ˣ) :
    (P.swap⁻¹*g*P.swap).val =
    !![g.val 1 1,P.π⁻¹*g.val 1 0;P.π*g.val 0 1,g.val 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct] <;>
    (first | ring1 | field_simp [P.nz])

def Vertex := {v : Bool × Set (Vec L) // ∃ g : (Mat L)ˣ, g.val.det=1 ∧
    v.2=move (g*P.origin v.1) (standard P.R)}

def parity (v : P.Vertex) := v.val.1

def frame (v : P.Vertex) := v.property.choose * P.origin (P.parity v)

theorem lattice (v : P.Vertex) : v.val.2=move (P.frame v) (standard P.R) :=
  v.property.choose_spec.2

def act (u : (Mat L)ˣ) (hu : u.val.det=1) (v : P.Vertex) : P.Vertex :=
  ⟨(v.val.1,move u v.val.2),u*v.property.choose,
    by rw [Units.val_mul,det_mul,hu,v.property.choose_spec.1,one_mul],
    by
      change move u v.val.2=_
      conv_lhs => rw [P.lattice v,← move_mul]
      rw [mul_assoc]; rfl⟩

theorem stabilizer (u : (Mat L)ˣ) (hu : u.val.det=1) (v : P.Vertex) :
    P.act u hu v=v ↔
    let k := (P.frame v)⁻¹*u*P.frame v
    (∀ i j, k.val i j ∈ P.R) ∧ (∀ i j, k.inv i j ∈ P.R) := by
  dsimp only
  rw [← fixes]
  have e : P.act u hu v=v ↔ move u v.val.2=v.val.2 := by
    exact ⟨fun eq => congrArg (fun w : P.Vertex => w.val.2) eq,
      fun eq => Subtype.ext (Prod.ext rfl eq)⟩
  rw [e,P.lattice v,move_mul,move_mul]
  constructor
  · intro h
    rw [h,← move_mul,inv_mul_cancel,move_one]
  · intro h
    have a := congrArg (move (P.frame v)) h
    rwa [← move_mul,mul_inv_cancel,move_one] at a

end Place

variable {L₃ O : Type*} [Field L₃] [CommRing O]
variable (A : Arithmetic a b L₃ O)

def localMatrix (P : Place a b L) : A.group →* (Mat L)ˣ :=
  (Units.map P.split.matrix.toMonoidHom).comp A.group.subtype

theorem special (P : Place a b L) (g : A.group) : (localMatrix A P g).val.det=1 := by
  change (P.split.matrix g.val.val).det=1
  rw [P.split.determinant,show nrd g.val.val=1 from g.property.1,map_one]

instance action (P : Place a b L) : MulAction A.group P.Vertex where
  smul g v := P.act (localMatrix A P g) (special A P g) v
  one_smul v := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change move (localMatrix A P 1) v.val.2 = v.val.2
    rw [map_one,move_one]
  mul_smul g h v := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change move (localMatrix A P (g*h)) v.val.2 =
      move (localMatrix A P g) (move (localMatrix A P h) v.val.2)
    rw [map_mul,move_mul]

theorem preserves_parity (P : Place a b L) (g : A.group) (v : P.Vertex) :
    P.parity (g • v)=P.parity v := rfl

variable {D : Type*} {E : D → Type*} [∀ i, Field (E i)]
  (P : ∀ i, Place a b (E i))

abbrev Vertices := ∀ i, (P i).Vertex

/-- Membership in a product-vertex stabilizer amounts to integral
entries of the conjugated local matrices and their inverses at S. -/
theorem stabilizer_test (v : Vertices P) (g : A.group) :
    g ∈ MulAction.stabilizer A.group v ↔ ∀ i,
      let k := ((P i).frame (v i))⁻¹*localMatrix A (P i) g*(P i).frame (v i)
      (∀ j l, k.val j l ∈ (P i).R) ∧ (∀ j l, k.inv j l ∈ (P i).R) := by
  rw [MulAction.mem_stabilizer_iff,funext_iff]
  exact forall_congr' fun i => (P i).stabilizer _ (special A (P i) g) _

end
end MemoryProofs.GJTree

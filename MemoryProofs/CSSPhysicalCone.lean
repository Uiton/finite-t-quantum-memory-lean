import MemoryProofs.CSSDegreeHomology
import MemoryProofs.CSSCylinderResidual

namespace MemoryProofs.CSSPhysicalCone
open Matrix CSSMatrixDegree CSSDegreeHomology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {F A B : Type*} [Field F] [CharP F 2] [Fintype A] [Fintype B]
  (da : Matrix A A F) (db : Matrix B B F) (f : Matrix B A F) (g : Matrix A B F)
  (h : Matrix A A F) (k : Matrix B B F)

private theorem twice {V : Type*} [AddCommGroup V] [Module F V] (x : V) :
    x+x=0 := by rw [← two_smul F,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_smul]

def boundary : Matrix (B ⊕ A) (B ⊕ A) F := fromBlocks db f 0 da

def raw : Matrix (B ⊕ A) (B ⊕ A) F := fromBlocks k 0 g h

def defect : Matrix (B ⊕ A) (B ⊕ A) F := fromBlocks 0 (f*h+k*f) 0 0

def homotopy : Matrix (B ⊕ A) (B ⊕ A) F :=
  raw g h k * (boundary da db f * raw g h k + raw g h k * boundary da db f)

theorem square (aa : da*da=0) (bb : db*db=0) (fc : db*f=f*da) :
    boundary da db f * boundary da db f=0 := by
  unfold boundary
  rw [fromBlocks_multiply]
  simp [fromBlocks_add,aa,bb,fc,twice (F:=F)]

variable [DecidableEq A] [DecidableEq B]

theorem raw_contraction (gc : da*g=g*db)
    (ha : da*h+h*da=1+g*f) (hb : db*k+k*db=1+f*g) :
    boundary da db f * raw g h k + raw g h k * boundary da db f = 1+defect f h k := by
  unfold boundary raw defect
  rw [fromBlocks_multiply,fromBlocks_multiply,← fromBlocks_one (α:=F) (l:=B) (m:=A)]
  simp only [fromBlocks_add,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,gc,twice (F:=F)]
  have ba : db*k+f*g+k*db=1 := by
    calc
      _ = (db*k+k*db)+f*g := by abel
      _ = 1 := by rw [hb,add_assoc,twice (F:=F),add_zero]
  have ab : da*h+(g*f+h*da)=1 := by
    calc
      _ = (da*h+h*da)+g*f := by abel
      _ = 1 := by rw [ha,add_assoc,twice (F:=F),add_zero]
  rw [ba,ab]

omit [CharP F 2] [DecidableEq A] [DecidableEq B] in
theorem defect_square : defect f h k*defect f h k=0 := by
  unfold defect
  rw [fromBlocks_multiply]
  simp

theorem contracts (aa : da*da=0) (bb : db*db=0) (fc : db*f=f*da)
    (gc : da*g=g*db) (ha : da*h+h*da=1+g*f) (hb : db*k+k*db=1+f*g) :
    boundary da db f * homotopy da db f g h k + homotopy da db f g h k * boundary da db f=1 := by
  let q := boundary da db f
  let u := raw g h k
  let e := q*u+u*q
  have sq : q*q=0 := square da db f aa bb fc
  have E : e=1+defect f h k := raw_contraction da db f g h k gc ha hb
  have comm : e*q=q*e := by
    change (q*u+u*q)*q=q*(q*u+u*q)
    rw [add_mul,mul_add,← mul_assoc q q u,mul_assoc u q q,sq,zero_mul,mul_zero,zero_add,add_zero,mul_assoc]
  have inv : e*e=1 := by
    rw [E,add_mul,one_mul,mul_add,mul_one,defect_square,add_zero,add_assoc,twice (F:=F),add_zero]
  change q*(u*e)+(u*e)*q=1
  rw [← mul_assoc q u e,mul_assoc u e q,comm,← mul_assoc u q e,← add_mul]
  exact inv

def grade (ra : A → ℤ) (rb : B → ℤ) : B ⊕ A → ℤ :=
  Sum.elim rb (fun a => ra a+1)

omit [CharP F 2] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem boundary_degree {ra : A → ℤ} {rb : B → ℤ}
    (aa : HasDegree da ra ra (-1)) (bb : HasDegree db rb rb (-1)) (ff : HasDegree f rb ra 0) :
    HasDegree (boundary da db f) (grade ra rb) (grade ra rb) (-1) := by
  intro x y nz
  cases x <;> cases y
  · exact bb _ _ nz
  · have eq := ff _ _ nz
    simp [grade,eq]
  · exact (nz rfl).elim
  · have eq := aa _ _ nz
    simp only [grade,Sum.elim_inr]
    omega

omit [CharP F 2] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem raw_degree {ra : A → ℤ} {rb : B → ℤ}
    (gg : HasDegree g ra rb 0) (hh : HasDegree h ra ra 1) (kk : HasDegree k rb rb 1) :
    HasDegree (raw g h k) (grade ra rb) (grade ra rb) 1 := by
  intro x y nz
  cases x <;> cases y
  · exact kk _ _ nz
  · exact (nz rfl).elim
  · have eq := gg _ _ nz
    simp [grade,eq]
  · have eq := hh _ _ nz
    simp [grade,eq]

omit [CharP F 2] [DecidableEq A] [DecidableEq B] in
theorem homotopy_degree {ra : A → ℤ} {rb : B → ℤ}
    (aa : HasDegree da ra ra (-1)) (bb : HasDegree db rb rb (-1)) (ff : HasDegree f rb ra 0)
    (gg : HasDegree g ra rb 0) (hh : HasDegree h ra ra 1) (kk : HasDegree k rb rb 1) :
    HasDegree (homotopy da db f g h k) (grade ra rb) (grade ra rb) 1 := by
  have P := boundary_degree da db f aa bb ff
  have H := raw_degree g h k gg hh kk
  exact H.mul ((P.mul H).add (H.mul P))

section Residual
omit [DecidableEq A] [DecidableEq B]
variable {X : Type*} [Fintype X] (r : X → ℤ) (q H : Matrix X X F)

/-- Coboundary and cochain homotopy are the transposed graded blocks. -/
def delta (j : ℤ) : Matrix (Layer r (j+1)) (Layer r j) F := slice qᵀ r r (j+1) j

def filling (j : ℤ) : Matrix (Layer r j) (Layer r (j+1)) F := slice Hᵀ r r j (j+1)

omit [CharP F 2] in
theorem delta_square (dq : HasDegree q r r (-1)) (sq : q*q=0) (j : ℤ) :
    delta r q (j+1)*delta r q j=0 := by
  have dq' : HasDegree qᵀ r r 1 := dq.transpose
  unfold delta
  rw [← slice_mul qᵀ qᵀ r (j+1+1) (j+1) j dq' rfl,← Matrix.transpose_mul,sq]
  rfl

omit [CharP F 2] in
theorem split_identity [DecidableEq X] (dq : HasDegree q r r (-1)) (dH : HasDegree H r r 1)
    (con : q*H+H*q=1) (j : ℤ) :
    slice qᵀ r r j (j-1)*slice Hᵀ r r (j-1) j + filling r H j*delta r q j=1 := by
  have dq' : HasDegree qᵀ r r 1 := dq.transpose
  have dh' : HasDegree Hᵀ r r (-1) := dH.transpose
  unfold delta filling
  rw [← slice_mul qᵀ Hᵀ r j (j-1) j dh' rfl,
    ← slice_mul Hᵀ qᵀ r j (j+1) j dq' rfl]
  change (qᵀ * Hᵀ + Hᵀ * qᵀ).submatrix _ _ = _
  rw [← Matrix.transpose_mul,← Matrix.transpose_mul,← Matrix.transpose_add,add_comm (H*q),con,
    Matrix.transpose_one,Matrix.submatrix_one _ Subtype.val_injective]

end Residual
end
end MemoryProofs.CSSPhysicalCone

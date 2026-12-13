import MemoryProofs.GJMixedBlocks
import MemoryProofs.GJAnchorFrames

namespace MemoryProofs.GJMixedFrames
open Matrix NumberField GJFaces GJFaceGeometry GJBase GJAnchorFrames GJAnchoredFaces
open GJMixedBlocks GJMixedActual GJComplement GJCoefficients GJRows GJTensor

open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I] {d : I → ℕ}
  (A : GJBase.Data I d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (a : Table A ev n) (hn : 1 ≤ n) (mode : I → Bool) (tw : I → ℕ)

local notation "P" => GJActual.places A ev

def factorChange (q : Upper A ev a) (i : I) (inv : Bool) :
    Matrix (LocalIndex A ev mode tw q.val i) (LocalIndex A ev mode tw q.val i) (Coeff d) :=
  (mixed (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
    (if inv then (change A ev a hn q i)⁻¹ else change A ev a hn q i)
    (shape A ev q.val i) (shape A ev q.val i) (mode i))ᵀ

def transportFrame (q : Upper A ev a) (inv : Bool) :
    Matrix (StalkIndex A ev mode tw q.val) (StalkIndex A ev mode tw q.val) (Coeff d) :=
  tensor (fun i => factorChange A ev a hn mode tw q i inv)

theorem transport_inverse (q : Upper A ev a) :
    transportFrame A ev a hn mode tw q false * transportFrame A ev a hn mode tw q true=1 ∧
      transportFrame A ev a hn mode tw q true * transportFrame A ev a hn mode tw q false=1 := by
  have H (i : I) := invertible (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
    (kill A ev i) _ _ (change_fits A ev a hn q i) (mode i)
  have z (i : I) : factorChange A ev a hn mode tw q i false * factorChange A ev a hn mode tw q i true=1 ∧
      factorChange A ev a hn mode tw q i true * factorChange A ev a hn mode tw q i false=1 := by
    constructor <;> simp only [factorChange,Bool.false_eq_true,if_false,if_true,
      ← transpose_mul,(H i).1,(H i).2,transpose_one]
  unfold transportFrame
  have z1 : (fun i => factorChange A ev a hn mode tw q i false * factorChange A ev a hn mode tw q i true)
      = (fun i => 1) := funext fun i => (z i).1
  have z2 : (fun i => factorChange A ev a hn mode tw q i true * factorChange A ev a hn mode tw q i false)
      = (fun i => 1) := funext fun i => (z i).2
  rw [tensor_mul,tensor_mul,z1,z2,tensor_one]
  exact ⟨rfl,rfl⟩

def normalBlock (p q : Upper A ev a) :
    Matrix (StalkIndex A ev mode tw p.val) (StalkIndex A ev mode tw q.val) (Coeff d) :=
  tensor (fun i => (mixed (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i)
    (normDisp A ev a hn p q i) (shape A ev p.val i) (shape A ev q.val i) (mode i))ᵀ)

theorem conjugates_block (p q : Upper A ev a) (inc : Below A ev p.val q.val) :
    transportFrame A ev a hn mode tw p true * (pulledBlock A ev mode tw a p q)ᵀ =
      normalBlock A ev a hn mode tw p q * transportFrame A ev a hn mode tw q true := by
  unfold transportFrame normalBlock pulledBlock
  rw [tensor_transpose,tensor_mul,tensor_mul]
  apply congrArg tensor
  funext i
  exact transpose_change (P i) (reduceAt A ev i) (residueEmbedding A i) (tw i) (kill A ev i)
      (old_fits A ev a hn p q inc i) (norm_fits A ev a hn p q inc i)
      (change_fits A ev a hn p i) (change_fits A ev a hn q i) (displacement_eq A ev a hn p q i) (mode i)

end
end MemoryProofs.GJMixedFrames


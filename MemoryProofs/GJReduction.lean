import MemoryProofs.GJAdele
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

namespace MemoryProofs.GJReduction
open MemoryProofs.GJAdele NumberField Quaternion MeasureTheory
open scoped Quaternion Pointwise NumberField
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000
variable {K : Type*} [Field K] [NumberField K]

/-- Hamilton quaternions are anisotropic at every real embedding. -/
theorem anisotropic [IsTotallyReal K] (x : ℍ[K]) (h : normSq x=0) : x=0 := by
  let v := Classical.arbitrary (InfinitePlace K)
  let σ := (InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal v)).embedding
  have e := congrArg σ h
  rw [normSq_def'] at e
  simp only [map_add,map_pow,map_zero] at e
  ext <;> apply σ.injective <;> simp only [zero_re,zero_imI,zero_imJ,zero_imK,map_zero] <;>
    nlinarith [sq_nonneg (σ x.re),sq_nonneg (σ x.imI),sq_nonneg (σ x.imJ),sq_nonneg (σ x.imK)]

abbrev Space (K : Type*) [Field K] [NumberField K] := Fin 4 → Ad K

def scalar (K : Type*) [Field K] [NumberField K] : ℍ[K] →+* ℍ[Ad K] where
  toFun q := ⟨algebraMap K _ q.re,algebraMap K _ q.imI,algebraMap K _ q.imJ,algebraMap K _ q.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

abbrev pack := Quaternion.equivTuple (Ad K)
abbrev unpack := (Quaternion.equivTuple (Ad K)).symm

theorem pack_scalar (x : ℍ[K]) :
    pack (scalar K x)=embed (a:=(-1:K)) (b:=(-1:K)) x := by
  funext i
  fin_cases i <;> rfl

theorem scalar_norm (x : ℍ[K]) : normSq (scalar K x)=algebraMap K _ (normSq x) := by
  simp [normSq_def',scalar]

def left (x : ℍ[K]) (v : Space K) := pack (scalar K x*unpack v)
def right (v w : Space K) := pack (unpack v*unpack w)
def norms (v : Space K) : Space K := pack (↑(normSq (unpack v)) : ℍ[Ad K])
def oneSet (K : Type*) [Field K] [NumberField K] := {v : Space K | normSq (unpack v)=1}

theorem left_comp (x y : ℍ[K]) (v : Space K) :
    left (x*y) v=left x (left y v) := by
  unfold left unpack pack
  rw [Equiv.symm_apply_apply,map_mul (scalar K),mul_assoc]

theorem norm_left (x : ℍ[K]) (v : Space K) :
    normSq (unpack (left x v))=algebraMap K _ (normSq x)*normSq (unpack v) := by
  unfold left pack unpack
  rw [Equiv.symm_apply_apply,map_mul Quaternion.normSq,scalar_norm]

theorem continuous_left (x : ℍ[K]) : Continuous (left x) := by
  apply continuous_pi
  intro i
  have c₀ : Continuous (fun v : Space K => (unpack v).re) := continuous_apply (0 : Fin 4)
  have c₁ : Continuous (fun v : Space K => (unpack v).imI) := continuous_apply (1 : Fin 4)
  have c₂ : Continuous (fun v : Space K => (unpack v).imJ) := continuous_apply (2 : Fin 4)
  have c₃ : Continuous (fun v : Space K => (unpack v).imK) := continuous_apply (3 : Fin 4)
  fin_cases i
  · change Continuous (fun v : Space K => (scalar K x*unpack v).re)
    simp only [mul_re]; fun_prop
  · change Continuous (fun v : Space K => (scalar K x*unpack v).imI)
    simp only [mul_imI]; fun_prop
  · change Continuous (fun v : Space K => (scalar K x*unpack v).imJ)
    simp only [mul_imJ]; fun_prop
  · change Continuous (fun v : Space K => (scalar K x*unpack v).imK)
    simp only [mul_imK]; fun_prop

theorem continuous_norm : Continuous (fun v : Space K => normSq (unpack v)) := by
  simp [normSq_def',unpack,Quaternion.equivTuple]
  fun_prop

theorem continuous_norms : Continuous (norms (K:=K)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [norms,pack] <;> first | exact continuous_norm | exact continuous_const

theorem lift_diag (x : diagonal K) : ∃ y : ℍ[K], pack (scalar K y)=x.val := by
  choose c hc using fun i => x.property i (Set.mem_univ i)
  exact ⟨(Quaternion.equivTuple K).symm c,by
    rw [pack_scalar]
    exact funext fun i => by fin_cases i <;> exact hc _⟩

end
end MemoryProofs.GJReduction

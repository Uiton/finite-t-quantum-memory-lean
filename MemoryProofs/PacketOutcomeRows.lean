import MemoryProofs.PacketMeshCones
import MemoryProofs.CSSResonantCoordinates

namespace MemoryProofs.PacketOutcomeRows
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketSupport
open MemoryProofs.PacketThermalReturn MemoryProofs.ResonantPackets
open MemoryProofs.PacketProductCones MemoryProofs.PacketQubitStream
open MemoryProofs.CSSResonantCoordinates
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {K : Type*} [Fintype K] [DecidableEq K]
local notation "Joint" => (I ⊕ J → Bool)
local notation "Chip" => (I → Bool)

def loaded (e : J → Bool → ℝ) (β : ℝ) (ρ : Mat Chip) : Mat Joint :=
  splitOperator.symm (withPacket ρ (siteSum e) β)

theorem native_thermal_trace (e : J → Bool → ℝ) (β : ℝ) (ρ : Mat Chip) (O : Mat Joint) :
    Thermal.expect (loaded e β ρ) O=Thermal.expect ρ (compress e β O) := by
  let F := splitOperator (I := I) (J := J)
  have tr (A : Mat Joint) : A.trace=(F A).trace :=
    Fintype.sum_equiv (CSSJointBasis.split I J) _ _ (fun _ => by
      simp [F,splitOperator,Matrix.reindexAlgEquiv_apply,Matrix.reindex_apply,Matrix.submatrix_apply])
  unfold Thermal.expect
  rw [tr,map_mul]
  change (F (F.symm (withPacket ρ (siteSum e) β))*F O).trace.re=_
  rw [AlgEquiv.apply_symm_apply]
  exact thermal_trace (siteSum e) β ρ (F O)

def effect {Q : Type*} [DecidableEq Q] (test : K → Q → Bool) (j : K) (b : Bool) : Mat Q :=
  Diagonal.realDiag fun i => if test j i=b then 1 else 0

private theorem product_effect {Q : Type*} [Fintype Q] [DecidableEq Q] (test : K → Q → Bool) (xs : List K) (y : K → Bool) :
    (xs.map fun j => effect test j (y j)).prod=
      Diagonal.realDiag (fun i => if ∀ j ∈ xs, test j i=y j then 1 else 0) := by
  classical
  induction xs with
  | nil =>
    change (1:Mat Q)=_
    ext i j
    simp [Diagonal.realDiag,Matrix.diagonal_apply,Matrix.one_apply]
  | cons j xs ih =>
    rw [List.map_cons,List.prod_cons,ih]
    simp only [effect,Diagonal.realDiag,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    simp only [List.forall_mem_cons]
    by_cases h : test j i=y j <;> by_cases hh : ∀ l ∈ xs, test l i=y l <;> simp [h,hh]

/-- Pull the outcome projectors in their check eigenbasis and perform
the product-bath trace in physical coordinates. -/
theorem row_in_basis {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e : J → Bool → ℝ) (β : ℝ) (ρ P : Mat Chip)
    (hρ : ρ.trace=1) (supported : P*ρ=ρ)
    (F : Mat Q →ₐ[ℂ] Mat Joint) (σ : Mat Q)
    (thermal : ∀ O, Thermal.expect ρ (compress e β (F O))=Thermal.expect σ O)
    (W : Mat Q) (unit : Wᴴ*W=1) (test : K → Q → Bool) (patch : K → Finset (I ⊕ J))
    (localEffect : ∀ j b, F (pull W (effect test j b)) ∈ algebra Bool (patch j))
    (dis : ∀ j k, j≠k → ∀ i : J, Sum.inr i ∈ patch j → Sum.inr i ∉ patch k)
    (q : K → Bool → ℝ)
    (scalar : ∀ j b, compress e β (F (pull W (effect test j b)))*P=(q j b:ℂ) • P)
    (y : K → Bool) :
    (∑ i : Q, if (fun j => test j i)=y then (push W σ i i).re else 0) =
      ∏ j, q j (y j) := by
  classical
  let xs := (univ : Finset K).toList
  let A j := F (pull W (effect test j (y j)))
  let Pull := conjugate Wᴴ (by simpa only [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp unit)
  have all (i : Q) : (∀ j ∈ xs, test j i=y j) ↔ (fun j => test j i)=y := by
    constructor
    · intro h
      exact funext (fun j => h j (by simp [xs]))
    · intro h j _
      exact congrFun h j
  have product : (xs.map A).prod = F (pull W
        (Diagonal.realDiag (fun i : Q => if (fun j => test j i)=y then 1 else 0))) := by
    have pullEq (O : Mat Q) : pull W O=Pull O := by
      change Wᴴ*O*W=Wᴴ*O*(Wᴴ)ᴴ
      rw [Matrix.conjTranspose_conjTranspose]
    simp only [A,pullEq]
    change (xs.map ((⇑(F.comp Pull)) ∘ fun j => effect test j (y j))).prod = _
    rw [← List.map_map,← map_list_prod,product_effect]
    simp only [all,AlgHom.comp_apply]
  have separate : xs.Pairwise (fun j k => ∀ i : J, Sum.inr i ∈ patch j → Sum.inr i ∉ patch k) :=
    (nodup_toList (univ : Finset K)).imp (fun {a b} h => dis a b h)
  have h := sharp_word e β A patch xs (fun j => localEffect j (y j)) separate P ρ supported hρ
    (fun j => q j (y j)) (fun j => scalar j (y j))
  rw [product,thermal,← Thermal.transport] at h
  rw [show (xs.map (fun j => q j (y j))).prod=∏ j, q j (y j) by simp [xs]] at h
  convert h using 1
  unfold Thermal.expect
  simp only [Diagonal.realDiag,Matrix.mul_diagonal,Matrix.trace,Matrix.diag,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- The specialization to the native computational basis. -/
theorem physical_row (e : J → Bool → ℝ) (β : ℝ) (ρ P : Mat Chip)
    (hρ : ρ.trace=1) (supported : P*ρ=ρ)
    (W : Mat Joint) (unit : Wᴴ*W=1) (test : K → Joint → Bool) (patch : K → Finset (I ⊕ J))
    (localEffect : ∀ j b, pull W (effect test j b) ∈ algebra Bool (patch j))
    (dis : ∀ j k, j≠k → ∀ i : J, Sum.inr i ∈ patch j → Sum.inr i ∉ patch k)
    (q : K → Bool → ℝ)
    (scalar : ∀ j b, compress e β (pull W (effect test j b))*P=(q j b:ℂ) • P)
    (y : K → Bool) :
    (∑ i : Joint, if (fun j => test j i)=y then (push W (loaded e β ρ) i i).re else 0) =
      ∏ j, q j (y j) :=
  row_in_basis e β ρ P hρ supported (AlgHom.id ℂ _) (loaded e β ρ)
    (fun O => (native_thermal_trace e β ρ O).symm) W unit test patch localEffect dis q scalar y

section Colors
variable {G : Type*} {Kc : G → Type*} [∀ g, Fintype (Kc g)] [∀ g, DecidableEq (Kc g)]

/-- Disjoint physical cones give within-color independence of the
outcomes in their common eigenbasis. -/
theorem within_color_in_basis {Q : Type*} [Fintype Q] [DecidableEq Q] (e : J → Bool → ℝ) (β : ℝ) (ρ P : Mat Chip)
    (hρ : ρ.trace=1) (supported : P*ρ=ρ)
    (F : Mat Q →ₐ[ℂ] Mat Joint) (σ : Mat Q)
    (thermal : ∀ O, Thermal.expect ρ (compress e β (F O))=Thermal.expect σ O)
    (W : Mat Q) (unit : Wᴴ*W=1)
    (test : (g : G) → Kc g → Q → Bool) (patch : (g : G) → Kc g → Finset (I ⊕ J))
    (localEffect : ∀ g j b, F (pull W (effect (test g) j b)) ∈ algebra Bool (patch g j))
    (dis : ∀ g j k, j≠k → ∀ i : J, Sum.inr i ∈ patch g j → Sum.inr i ∉ patch g k)
    (q : (g : G) → Kc g → Bool → ℝ)
    (scalar : ∀ g j b, compress e β (F (pull W (effect (test g) j b)))*P=(q g j b:ℂ) • P) :
    PacketConcentration.WithinColor (fun i => (push W σ i i).re) test := by
  apply ConeMeasurements.within_of_rows _ test q _ (fun g => row_in_basis e β ρ P hρ supported F σ thermal W unit
    (test g) (patch g) (localEffect g) (dis g) (q g) (scalar g))
  intro g j
  let D (b : Bool) := compress e β (F (pull W (effect (test g) j b)))
  have value (b : Bool) : Thermal.expect ρ (D b)=q g j b := by
    unfold Thermal.expect
    rw [Matrix.trace_mul_comm,← supported,← Matrix.mul_assoc,scalar g j b,
      Matrix.smul_mul,supported,Matrix.trace_smul,smul_eq_mul,hρ,mul_one,Complex.ofReal_re]
  have complete : effect (test g) j true+effect (test g) j false=1 := by
    ext x y
    by_cases same : x=y
    · subst y
      cases h : test g j x <;> simp [effect,Diagonal.realDiag,h]
    · simp [effect,Diagonal.realDiag,Matrix.diagonal_apply,Matrix.one_apply,same]
  have both : D true+D false=1 := by
    have p : pull W (effect (test g) j true+effect (test g) j false) =
        pull W (effect (test g) j true)+pull W (effect (test g) j false) := by
      simp only [pull,Matrix.mul_add,Matrix.add_mul]
    dsimp only [D]
    rw [← map_add,← map_add,← p,complete]
    change compress e β (F (Wᴴ*1*W))=1
    rw [Matrix.mul_one,unit,map_one,compress_one]
  rw [Fintype.sum_bool,← value true,← value false]
  calc
    _ = Thermal.expect ρ (D true+D false) := by
      simp only [Thermal.expect,Matrix.mul_add,Matrix.trace_add,Complex.add_re,add_comm]
    _ = _ := by simp [both,Thermal.expect,hρ]

/-- The native same-color tests factor on a sharp input. The marginal
normalizations follow from the complementary projectors and unitarity. -/
theorem physical_within_color (e : J → Bool → ℝ) (β : ℝ) (ρ P : Mat Chip)
    (hρ : ρ.trace=1) (supported : P*ρ=ρ) (W : Mat Joint) (unit : Wᴴ*W=1)
    (test : (g : G) → Kc g → Joint → Bool) (patch : (g : G) → Kc g → Finset (I ⊕ J))
    (localEffect : ∀ g j b, pull W (effect (test g) j b) ∈ algebra Bool (patch g j))
    (dis : ∀ g j k, j≠k → ∀ i : J, Sum.inr i ∈ patch g j → Sum.inr i ∉ patch g k)
    (q : (g : G) → Kc g → Bool → ℝ)
    (scalar : ∀ g j b, compress e β (pull W (effect (test g) j b))*P=(q g j b:ℂ) • P) :
    PacketConcentration.WithinColor (fun i => (push W (loaded e β ρ) i i).re) test :=
  within_color_in_basis e β ρ P hρ supported (AlgHom.id ℂ _) (loaded e β ρ)
    (fun O => (native_thermal_trace e β ρ O).symm) W unit test patch localEffect dis q scalar

end Colors
end
end MemoryProofs.PacketOutcomeRows

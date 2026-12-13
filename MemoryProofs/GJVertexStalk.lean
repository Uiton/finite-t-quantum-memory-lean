import MemoryProofs.GJTensor
import MemoryProofs.GJCoefficients
import MemoryProofs.CSSFlagGeometry

namespace MemoryProofs.GJVertexStalk
open Matrix NumberField
open GJBase GJLocal GJTree GJActual GJRows GJTransport GJDescent GJStalk GJChambers
open GJCoefficients
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 140000

variable {T I : Type*} [Field T] [NumberField T] [Fintype I] [DecidableEq I] {d : I → ℕ}
  (A : Data I d T) (ev : ∀ i, Even (d i))

local notation "P" => GJActual.places A ev

abbrev Lines (i : I) := Option (fieldAt A i)
abbrev Degree (h : I → ℕ) (c : I → Bool) (i : I) :=
  degree (Fintype.card (fieldAt A i)) (h i) (c i)

abbrev Message (h : I → ℕ) (c : I → Bool) (i : I) := Fin (Degree A h c i+1)

def factor (h : I → ℕ) (c : I → Bool) (i : I) :
    Matrix (Lines A i) (Message A h c i) (Coeff d) :=
  CSSProjectiveStalk.encoder (residueEmbedding A i) (twist (h i) (c i)) (Degree A h c i)

omit [DecidableEq I] in
theorem factor_injective (h : I → ℕ) (c : I → Bool) (i : I) :
    Function.Injective (factor A h c i).mulVec := by
  apply CSSProjectiveStalk.injective
  obtain ⟨l,r,_⟩ := CSSProjectiveStalk.degrees (Fintype.card (fieldAt A i)) (h i) Fintype.card_pos
  cases hc : c i
  · exact (show Degree A h c i < _ by simp only [Degree,hc,degree,if_false,Bool.false_eq_true]; exact l)
  · exact (show Degree A h c i < _ by simp only [Degree,hc,degree,if_true]; exact r)

def factorRow (h : I → ℕ) (v : Vertices P) (e : Frames A) (i : I) :
    Unit → Message A h (color A ev v) i → Coeff d :=
  restrict (P i) (reduceAt A ev i) (residueEmbedding A i) (h i) (color A ev v i)
    (chooseFrame P i (v i)).val (e i).val

def row (h : I → ℕ) (v : Vertices P) (e : Frames A) (j : ∀ i, Message A h (color A ev v) i) :
    Coeff d :=
  ∏ i, factorRow A ev h v e i () (j i)

def liftChamber {n : ℕ} (hn : 1 ≤ n) (v : Vertices P) (q : StarTable A ev n v) : Star A ev v :=
  (Equiv.ofBijective _ (quotient_star A ev hn v)).symm q

omit [DecidableEq I] in
theorem liftChamber_projection {n : ℕ} (hn : 1 ≤ n) (v : Vertices P)
    (q : StarTable A ev n v) :
    projection A ev n (liftChamber A ev hn v q)=q :=
  (Equiv.ofBijective _ (quotient_star A ev hn v)).apply_symm_apply q

def chamberFrame {n : ℕ} (hn : 1 ≤ n) (v : Vertices P) (q : StarTable A ev n v) : Frames A :=
  (liftChamber A ev hn v q).property.1.choose

omit [DecidableEq I] in
theorem chamberFrame_spec {n : ℕ} (hn : 1 ≤ n) (v : Vertices P) (q : StarTable A ev n v) :
    (liftChamber A ev hn v q).val=whole A ev (chamberFrame A ev hn v q) :=
  (liftChamber A ev hn v q).property.1.choose_spec

def starMatrix {n : ℕ} (hn : 1 ≤ n) (h : I → ℕ) (v : Vertices P) :
    Matrix (StarTable A ev n v) (∀ i, Message A h (color A ev v) i) (Coeff d) :=
  fun q j => row A ev h v (chamberFrame A ev hn v q) j

omit [DecidableEq I] in
/-- A single choice of chamber frames and a single chamber chart work
simultaneously in all directions. -/
theorem star_factorization {n : ℕ} (hn : 1 ≤ n) (h : I → ℕ) (v : Vertices P) :
    ∃ b : StarTable A ev n v ≃ (∀ i, Lines A i),
      ∃ w : StarTable A ev n v → Coeff d, (∀ q, w q≠0) ∧
        ∀ q j, starMatrix A ev hn h v q j =
          w q * GJTensor.tensor (factor A h (color A ev v)) (b q) j := by
  obtain ⟨b,hb⟩ := quotient_coordinates A ev hn v
  have W (q : StarTable A ev n v) (i : I) :
      ∃ w : Coeff d, w≠0 ∧ ∀ j, factorRow A ev h v (chamberFrame A ev hn v q) i () j =
        w * factor A h (color A ev v) i (b q i) j := by
    let s := liftChamber A ev hn v q
    let e := chamberFrame A ev hn v q
    have hs := chamberFrame_spec A ev hn v q
    have hx := congrFun s.property.2 i
    rw [hs] at hx
    have hv := congrFun (recover_corner P v) i
    have inc : endpoint (P i) (e i) (color A ev v i)=
        endpoint (P i) (chooseFrame P i (v i)) (color A ev v i) := hx.trans hv.symm
    have ⟨nz,eq⟩ := GJStar.restriction_row (P i) (reduceAt A ev i)
      (residueEmbedding A i) (h i) (chooseFrame P i (v i)) (e i) (color A ev v i) inc
    have coord := hb s e hs i
    rw [show projection A ev n s=q from liftChamber_projection A ev hn v q] at coord
    rw [← coord] at eq
    exact ⟨_,nz,eq⟩
  choose w wn we using W
  refine ⟨b,fun q => ∏ i, w q i,fun q => Finset.prod_ne_zero_iff.mpr (fun i _ => wn q i),?_⟩
  intro q j
  change (∏ i, factorRow A ev h v (chamberFrame A ev hn v q) i () (j i))=_
  simp only [we,GJTensor.tensor,Finset.prod_mul_distrib]

def starFintype {n : ℕ} (hn : 1 ≤ n) (v : Vertices P) : Fintype (StarTable A ev n v) :=
  Fintype.ofEquiv _ (Classical.choose (quotient_coordinates A ev hn v)).symm

theorem star_injective {n : ℕ} (hn : 1 ≤ n) (h : I → ℕ) (v : Vertices P) :
    Function.Injective (starMatrix A ev hn h v).mulVec := by
  letI := starFintype A ev hn v
  obtain ⟨b,w,wn,we⟩ := star_factorization A ev hn h v
  have eq : starMatrix A ev hn h v=fun q j => w q*GJTensor.tensor (factor A h (color A ev v)) (b q) j :=
    Matrix.ext we
  rw [eq]
  exact GJTensor.weighted_pullback b w wn _ (GJTensor.tensor_injective _ (factor_injective A h _))

theorem coordinate_sizes {n : ℕ} (hn : 1 ≤ n) (h : I → ℕ) (v : Vertices P) :
    letI := starFintype A ev hn v
    Fintype.card (StarTable A ev n v)=(∏ i, (2^d i+1)) ∧
      Fintype.card (∀ i, Message A h (color A ev v) i)=(∏ i, (Degree A h (color A ev v) i+1)) := by
  letI := starFintype A ev hn v
  refine ⟨?_,?_⟩
  · rw [← Nat.card_eq_fintype_card, GJChambers.count A ev hn v]
  · simp only [Fintype.card_pi,Message,Fintype.card_fin]

theorem star_retraction {n : ℕ} (hn : 1 ≤ n) (h : I → ℕ) (v : Vertices P) :
    letI := starFintype A ev hn v
    let G := starMatrix A ev hn h v
    ∃ x : CSSFlagContraction.Data (Coeff d)
        ((∀ i, Message A h (color A ev v) i) ⊕ StarTable A ev n v)
        (CSSAnchorSplit.KernelIndex Gᵀ ⊕ Empty),
      x.d=fromBlocks 0 Gᵀ 0 0 ∧
      CSSFlagGeometry.Graded x (Sum.elim (fun _ => 1) (fun _ => 0)) ∧
      Module.finrank (Coeff d) (LinearMap.ker (Matrix.toLin' Gᵀ)) =
        (∏ i, (2^d i+1)) - ∏ i, (Degree A h (color A ev v) i+1) := by
  letI := starFintype A ev hn v
  let G := starMatrix A ev hn h v
  let inj := star_injective A ev hn h v
  refine ⟨CSSAnchorSplit.vertical G inj,CSSAnchorSplit.vertical_matrix G inj,
    CSSFlagGeometry.vertical_grading G inj,?_⟩
  rw [GJTensor.transpose_nullity G inj,(coordinate_sizes A ev hn h v).1,(coordinate_sizes A ev hn h v).2]

omit [DecidableEq I] in
theorem factor_nullity (h : I → ℕ) (c : I → Bool) (i : I) :
    Module.finrank (Coeff d) (LinearMap.ker (Matrix.toLin' (factor A h c i)ᵀ)) =
      2^d i - Degree A h c i := by
  rw [GJTensor.transpose_nullity _ (factor_injective A h c i)]
  simp only [Lines,Message,Fintype.card_option,Fintype.card_fin,residue_card]
  omega

section Descent

open GJQuaternion GJThree

variable {n : ℕ}

abbrev VertexIndex (h : I → ℕ) (c : I → Bool) := ∀ i, Message A h c i
abbrev UnitIndex (I : Type*) := I → Unit

def rows (h : I → ℕ) (c : I → Bool) (v e : Frames A) (δ : (group A).Gamma n) :
    Matrix (UnitIndex I) (VertexIndex A h c) (Coeff d) :=
  GJTensor.tensor fun i => GJDescent.row (group A) (P i) (reduceAt A ev i)
    (residueEmbedding A i) (h i) (c i) (v i) (e i) δ

def rebaseMatrix (h : I → ℕ) (c : I → Bool) (v w : Frames A) (u : (group A).Gamma n) :
    Matrix (VertexIndex A h c) (VertexIndex A h c) (Coeff d) :=
  GJTensor.tensor fun i => transport (P i) (reduceAt A ev i)
    (residueEmbedding A i) (h i) (c i) (v i).val (loc (group A) (P i) n u) (w i).val

def edgeScalar (h : I → ℕ) (e t : Frames A) (r : (group A).Gamma n) (i : I) : Coeff d :=
  weight (P i) (reduceAt A ev i) (residueEmbedding A i) (h i)
    (changeFrame (e i).val (loc (group A) (P i) n r) (t i).val)

/-- A representative change is common to the four vertex factors.
The edge weights on the resulting tensor row multiply. -/
theorem rebase_tensor (h : I → ℕ) (c : I → Bool) (v e w t : Frames A)
    (δ u r : (group A).Gamma n)
    (inc : δ • corner P e c=corner P v c)
    (hv : u • corner P v c=corner P w c)
    (he : ∀ b : I → Bool, r • corner P e b=corner P t b) :
    let δ' := u*δ*r⁻¹
    let z := ∏ i, edgeScalar A ev h e t r i
    δ' • corner P t c=corner P w c ∧ z≠0 ∧
      rows A ev h c w t δ' * rebaseMatrix A ev h c v w u = z • rows A ev h c v e δ := by
  intro δ' z
  have L (i : I) := GJDescent.rebase (group A) (P i) (reduceAt A ev i)
    (residueEmbedding A i) (kill A ev i) (h i) (c i) (v i) (e i) (w i) (t i) δ u r
    (congrFun inc i) (congrFun hv i) (fun b => congrFun (he (fun _ => b)) i)
  refine ⟨funext (fun i => (L i).1), Finset.prod_ne_zero_iff.mpr (fun i _ => (L i).2.1),?_⟩
  unfold rows rebaseMatrix
  rw [GJTensor.tensor_mul]
  have eq : _ = fun i => edgeScalar A ev h e t r i •
      GJDescent.row (group A) (P i) (reduceAt A ev i)
        (residueEmbedding A i) (h i) (c i) (v i) (e i) δ :=
    funext fun i => (L i).2.2
  rw [eq]
  ext a b
  simp only [GJTensor.tensor,Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,z]

end Descent

abbrev FactorKernel (h : I → ℕ) (c : I → Bool) (i : I) :=
  CSSAnchorSplit.KernelIndex (factor A h c i)ᵀ

theorem dual_product {n : ℕ} (hn : 1 ≤ n) (h : I → ℕ) (v : Vertices P) :
    let c := color A ev v
    ∃ b : StarTable A ev n v ≃ (∀ i, Lines A i),
      ∃ w : StarTable A ev n v → Coeff d, (∀ q, w q≠0) ∧
        ∃ E : Matrix (StarTable A ev n v) (∀ i, FactorKernel A h c i) (Coeff d),
          Function.Injective E.mulVec ∧
          Fintype.card (∀ i, FactorKernel A h c i)=∏ i, (2^d i-Degree A h c i) ∧
          ∀ m, GJTensor.FiberKernel (factor A h c)
            (fun x => w (b.symm x) * m (b.symm x)) ↔ ∃ z, E *ᵥ z=m := by
  intro c
  letI := starFintype A ev hn v
  obtain ⟨b,w,wn,_⟩ := star_factorization A ev hn h v
  have F (i : I) : ∃ (J : Matrix (Lines A i) (FactorKernel A h c i) (Coeff d))
      (R : Matrix (FactorKernel A h c i) (Lines A i) (Coeff d))
      (S : Matrix (Lines A i) (Message A h c i) (Coeff d)),
        R*J=1 ∧ (factor A h c i)ᵀ*J=0 ∧ J*R=1-S*(factor A h c i)ᵀ := by
    obtain ⟨S,hS⟩ := CSSAnchorSplit.dual_section (factor A h c i) (factor_injective A h c i)
    obtain ⟨J,R,hR,hJ,sp⟩ := CSSAnchorSplit.kernel_coordinates _ _ hS
    exact ⟨J,R,S,hR,hJ,sp⟩
  choose J R S inv zero split using F
  let E : Matrix (StarTable A ev n v) (∀ i, FactorKernel A h c i) (Coeff d) :=
    fun q t => (w q)⁻¹ * GJTensor.tensor J (b q) t
  refine ⟨b,w,wn,E,?_,?_,?_⟩
  · apply GJTensor.weighted_pullback b (fun q => (w q)⁻¹) (fun q => inv_ne_zero (wn q))
    exact GJTensor.tensor_injective _ (fun i => GJTensor.injective_of_left_inverse (J i) (R i) (inv i))
  · simp only [Fintype.card_pi,FactorKernel,Fintype.card_fin,factor_nullity]
  · intro m
    have eq (z : (∀ i, FactorKernel A h c i) → Coeff d) (x : ∀ i, Lines A i) :
        w (b.symm x) * (E *ᵥ z) (b.symm x) = (GJTensor.tensor J *ᵥ z) x := by
      simp only [Matrix.mulVec,dotProduct,E,b.apply_symm_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc,← mul_assoc (w _) (w _)⁻¹, mul_inv_cancel₀ (wn _),one_mul]
    rw [GJTensor.fiber_eq_range _ J R S zero split]
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z,funext fun q => mul_left_cancel₀ (wn q) ?_⟩
      have hQ := (eq z (b q)).trans (congrFun hz (b q))
      simpa only [b.symm_apply_apply] using hQ
    · rintro ⟨z,hz⟩
      exact ⟨z,funext fun x => (eq z x).symm.trans (congrArg (fun m => w (b.symm x) * m (b.symm x)) hz)⟩

end
end MemoryProofs.GJVertexStalk

import MemoryProofs.DecodedMovingPath
import MemoryProofs.DecodedThermalLimit

namespace MemoryProofs.DecodedSpinRepresentation
open Matrix Finset MemoryProofs.Thermal MemoryProofs.OperationalLimit
open MemoryProofs.CarrierSwap MemoryProofs.ReducedChannel MemoryProofs.GaussianEndpoint
open MemoryProofs.DecodedMovingPath MemoryProofs.DecodedHold
open scoped BigOperators Kronecker Matrix.L2OpNorm ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 768

section Spin
variable {P L S : Type*} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
  [Fintype S] [DecidableEq S]

def inputOp (U : Matrix P (L × S) ℂ) (r i : L) : Mat P :=
  U*(SpinInstruments.unit i r ⊗ₖ (1:Mat S))*Uᴴ

/-- Exchanging the external message with the decoded logical factor uses
only spin Kraus operators, independent of both reservoir cutoffs. -/
def input (U : Matrix P (L × S) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1) :
    ReservoirChannels.Input L L P where
  op := inputOp U
  gram i j := by
    have one (r : L) : (inputOp U r j)ᴴ*inputOp U r i =
        if i=j then inputOp U r r else 0 := by
      unfold inputOp
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        CarrierSwap.adj_tensor,SpinInstruments.unit_adj,Matrix.conjTranspose_one,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U,left,Matrix.one_mul,
        ← Matrix.mul_assoc (SpinInstruments.unit r j ⊗ₖ (1:Mat S)),
        ← Matrix.mul_kronecker_mul,Matrix.one_mul,SpinInstruments.unit_mul]
      by_cases eq : i=j <;> simp [eq,eq_comm]
    have total : (∑ r, inputOp U r r)=1 := by
      simp only [inputOp,← Matrix.sum_mul,← Matrix.mul_sum]
      have tensor : (∑ r : L, SpinInstruments.unit r r ⊗ₖ (1:Mat S))=1 := by
        ext ⟨l,s⟩ ⟨m,t⟩
        have h := congrFun (congrFun (SpinInstruments.unit_sum (S := L)) l) m
        simp only [Matrix.sum_apply,Matrix.kronecker_apply,← sum_mul]
        rw [← Matrix.sum_apply,h]
        exact congrFun (congrFun ((Matrix.one_kronecker_one : (1:Mat L) ⊗ₖ (1:Mat S) = (1:Mat (L × S)))) (l,s)) (m,t)
      rw [tensor,Matrix.mul_one,right]
    simp_rw [one]
    by_cases eq : i=j <;> simp [eq,total]

def readout (U : Matrix P (L × S) ℂ) : Channel P L := reduced Uᴴ

omit [DecidableEq L] [DecidableEq S] in
theorem readout_cptp (U : Matrix P (L × S) ℂ) (right : U*Uᴴ=1) :
    CP (readout U) ∧ TP (readout U) :=
  ⟨ReducedLimits.cp _, ReducedLimits.tp _ (by rw [Matrix.conjTranspose_conjTranspose,right])⟩

end Spin

section Product
variable {P L S E : Type*} [Fintype P] [Fintype S] [Fintype E]

/-- The postcomposition with a spin readout is the reduced map of the
two amplitudes contracted over the physical spin index. -/
private theorem post_amplitudes (D : Matrix (L × S) P ℂ) (V : Matrix (P × E) L ℂ) :
    DecodedThermalLimit.post (reduced D) (reduced V) =
      reduced (fun (x : L × (E × S)) i => ∑ p, D (x.1,x.2.2) p*V (p,x.2.1) i) := by
  ext i j a b
  let f (p : P × P) (s : E × S) :=
    (V (p.1,s.1) i*conj (V (p.2,s.1) j))*(D (a,s.2) p.1*conj (D (b,s.2) p.2))
  calc
    _ = ∑ p : P × P, ∑ s : E × S, f p s := by
      simp only [DecodedThermalLimit.post,reduced,cross,Fintype.sum_prod_type,f,
        Finset.sum_mul,Finset.mul_sum]
      iterate 2
        apply sum_congr rfl
        intro x _
      exact sum_comm
    _ = ∑ s : E × S, ∑ p : P × P, f p s := sum_comm
    _ = _ := by
      simp only [reduced,cross,Fintype.sum_prod_type,f,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
      iterate 2
        apply sum_congr rfl
        intro x _
      conv_rhs => rw [sum_comm]
      iterate 2
        apply sum_congr rfl
        intro x _
      ring

end Product

section Coordinates
variable {P L S T B : Type*} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]

private theorem output_entry (E : Mat (L × B)) (χ : L × B → ℂ) (a r i : L) (b : B) :
    DecodedProtocol.output E χ (a,r,b) i =
      (E *ᵥ (fun x => if x.1=i then χ (r,x.2) else 0)) (a,b) := by
  have h (x : L × (L × B)) :
      ((swap (L := L) (B := B))*prep L χ) x i=if x.2.1=i then χ (x.1,x.2.2) else 0 := by
    rw [swap_left]
    rfl
  unfold DecodedProtocol.output
  simp only [Matrix.mul_assoc]
  rw [swap_left,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [h,CarrierSwap.flip,lift,Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',mem_univ,if_true,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel,sum_const_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',mem_univ,if_true]

omit [DecidableEq L] [DecidableEq S] [DecidableEq T] [DecidableEq P] [Fintype L] [Fintype S] [Fintype T] in
private theorem carrier_entry (U : Matrix P (L × (S × T)) ℂ)
    (W : Mat (P × B)) (a : L) (s : S × T) (b : B) (z : P × B) :
    carrier (jointFrame U) W (a,s,b,z)=∑ p, conj (U p (a,s))*W (p,b) z := by
  simp only [carrier,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    jointFrame,map_mul,Matrix.one_apply,Complex.star_def,apply_ite,map_one,map_zero,
    ite_mul,mul_ite,one_mul,zero_mul,mul_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,
    mem_univ,if_true,mul_one]

omit [DecidableEq P] in
private theorem coded_input (U : Matrix P (L × (S × T)) ℂ) (left : Uᴴ*U=1) (r i : L) :
    Uᴴ*inputOp U r i*U = SpinInstruments.unit i r ⊗ₖ (1:Mat (S × T)) := by
  unfold inputOp
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,left,Matrix.one_mul,Matrix.mul_one]

private theorem logical_input (χ : L × Gauge S T (B × (P × B)) → ℂ) (r i : L) :
    siteTensor (SpinInstruments.unit i r ⊗ₖ (1:Mat (S × T))) (1:Mat (B × (P × B))) *ᵥ χ =
      fun x => if x.1=i then χ (r,x.2) else 0 := by
  funext ⟨a,s,b⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,siteTensor_apply,Matrix.kronecker_apply,
    Matrix.one_apply,SpinInstruments.unit,ite_mul,mul_ite,mul_one,one_mul,zero_mul,mul_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',mem_univ,if_true]
  by_cases h : a=i <;> simp [h]

/-- The two swap representation agrees with spin-only replacement followed
by spin-only readout at each finite reservoir dimension. -/
theorem finite_representation (U : Matrix P (L × (S × T)) ℂ) (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (V W : Mat (P × B)) :
    let Ujoint := jointFrame (B := B) U
    let lJ := jointFrame_left (B := B) U left
    let rJ := jointFrame_right (B := B) U right
    let frame := actionFrame (A := P × B) Ujoint lJ rJ
    let amp : Matrix (P × (L × B × (P × B))) L ℂ :=
      fun x i => (V*TensorDynamics.system B (inputOp U x.2.1 i)*W) (x.1,x.2.2.1) x.2.2.2
    DecodedThermalLimit.post (readout U) (reduced amp) =
      reduced (DecodedProtocol.output (frame V) (carrier Ujoint W)) := by
  dsimp only
  let Ujoint := jointFrame (B := B) U
  let lJ := jointFrame_left (B := B) U left
  let rJ := jointFrame_right (B := B) U right
  let frame := actionFrame (A := P × B) Ujoint lJ rJ
  let χ := carrier Ujoint W
  have acted (r i : L) :
      (fun x : L × Gauge S T (B × (P × B)) => if x.1=i then χ (r,x.2) else 0) =
        frame (TensorDynamics.system B (inputOp U r i)) *ᵥ χ := by
    change _ = actionFrame Ujoint lJ rJ (inputOp U r i ⊗ₖ (1:Mat B)) *ᵥ χ
    rw [actionFrame_tensor,coded_input U left,Matrix.one_kronecker_one,logical_input]
  have output (a r i : L) (s : S × T) (b : B) (z : P × B) :
      DecodedProtocol.output (frame V) χ (a,r,s,b,z) i =
        ∑ p, conj (U p (a,s))*(V*TensorDynamics.system B (inputOp U r i)*W) (p,b) z := by
    rw [output_entry,acted,Matrix.mulVec_mulVec,← map_mul]
    rw [show frame (V*TensorDynamics.system B (inputOp U r i)) *ᵥ χ =
          carrier Ujoint (V*TensorDynamics.system B (inputOp U r i)*W)
        from actionFrame_carrier Ujoint lJ rJ _ W]
    exact carrier_entry U _ a s b z
  unfold readout
  rw [post_amplitudes]
  ext i j a c
  unfold reduced cross
  let perm : ((L × B × (P × B)) × (S × T)) ≃ L × ((S × T) × (B × (P × B))) :=
    (Equiv.prodAssoc L (B × (P × B)) (S × T)).trans
      (Equiv.prodCongr (Equiv.refl L) (Equiv.prodComm (B × (P × B)) (S × T)))
  refine Fintype.sum_equiv perm _ _ ?_
  rintro ⟨⟨r,b,z⟩,s⟩
  change (∑ p, Uᴴ (a,s) p*(V*TensorDynamics.system B (inputOp U r i)*W) (p,b) z)*
      conj (∑ p, Uᴴ (c,s) p*(V*TensorDynamics.system B (inputOp U r j)*W) (p,b) z) =
    DecodedProtocol.output (frame V) χ (a,r,s,b,z) i*
      conj (DecodedProtocol.output (frame V) χ (c,r,s,b,z) j)
  rw [output,output]
  rfl

end Coordinates
end
end MemoryProofs.DecodedSpinRepresentation

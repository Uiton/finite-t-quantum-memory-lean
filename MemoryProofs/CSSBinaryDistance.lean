import MemoryProofs.CSSPairedEnergy

namespace MemoryProofs.CSSBinaryDistance
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSDecodedPauli MemoryProofs.CSSConePauli
open MemoryProofs.CSSDecoderOrbit MemoryProofs.ModeTensor
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {I X Z : Type*} [Fintype I] [DecidableEq I]

def mask (a : Axis) (v : Bits I) := check (Function.Embedding.refl I) v a

theorem empty_mask (a : Axis) : mask a (0 : Bits I)=1 := by
  unfold mask check
  rw [← ModeTensor.one]
  apply congrArg ModeTensor.tensor
  funext i
  simp [factor,patch]

theorem merge (a : Axis) (u v : Bits I) : mask a u * mask a v=mask a (u+v) := by
  unfold mask check
  rw [ModeTensor.mul]
  apply congrArg ModeTensor.tensor
  funext i
  have f (r : Bits I) : factor (Function.Embedding.refl I) r a i =
      if r i ≠ 0 then spin a else 1 := by
    simp [factor,patch]
  rw [f,f,f,Pi.add_apply]
  have bit (x : ZMod 2) : x=0 ∨ x=1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases bit (u i) with h|h <;> rcases bit (v i) with g|g <;>
    simp [h,g,show (1:ZMod 2)+1=0 by decide,spin_square]

theorem singleton (a : Axis) (i : I) : mask a (Pi.single i 1)=raw (i,a) := by
  unfold mask check raw localOp
  apply congrArg ModeTensor.tensor
  funext j
  by_cases h : i=j
  · subst j; simp [factor,patch]
  · simp [factor,patch,h,Ne.symm h,Pi.single_apply]

theorem y_factor (i : I) :
    raw (i,.Y)=Complex.I • (raw (i,.X)*raw (i,.Z)) := by
  have mul (A B : Mat Bool) : localOp i A*localOp i B=localOp i (A*B) := by
    unfold localOp
    rw [ModeTensor.mul]
    apply congrArg ModeTensor.tensor
    funext j
    by_cases h : i=j <;> simp [h]
  simp only [raw,mul]
  ext u v
  have peel (B : Mat Bool) :
      localOp i B u v = B (u i) (v i) * ∏ j ∈ univ.erase i, (1 : Mat Bool) (u j) (v j) := by
    unfold localOp ModeTensor.tensor
    rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
    simp only [ite_true]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1.symm]
  simp only [spin,Matrix.smul_apply,smul_eq_mul,peel,mul_assoc]

private theorem swap_z (i : I) (x : Bits I) :
    ∃ z : ℂ, raw (i,.Z)*mask .X x=z • (mask .X x*raw (i,.Z)) := by
  have eq := check_pauli_sign (fun _ : Unit => x) (fun _ : Unit => (0 : Bits I))
    (i,.Z) (.inl ())
  let c := LogisticLocal.checkBit (rowMap (fun _ : Unit => x))
    (rowMap (fun _ : Unit => (0 : Bits I)))
    (shift (fun _ : Unit => x) (fun _ : Unit => 0) (i,.Z)) (.inl ())
  change mask .X x*raw (i,.Z) = PhysicalCNOT.sign c • (raw (i,.Z)*mask .X x) at eq
  refine ⟨PhysicalCNOT.sign c,?_⟩
  rw [eq,smul_smul,← PhysicalCNOT.sign_add,show c+c=0 by generalize c=b; fin_cases b <;> decide,
    PhysicalCNOT.sign_zero,one_smul]

/-- Combining repeated letters keeps both binary masks and the entire
phase, including the contribution from each Y letter. -/
theorem normal_form (w : Word I) :
    ∃ z : ℂ, nativeWord w=z • (mask .X (bitsX w)*mask .Z (bitsZ w)) := by
  induction w with
  | nil => exact ⟨1,by simp [nativeWord,bitsX,bitsZ,empty_mask]⟩
  | cons p w ih =>
    obtain ⟨i,a⟩ := p
    obtain ⟨z,hz⟩ := ih
    obtain ⟨t,ht⟩ := swap_z i (bitsX w)
    have bx : bitsX ((i,a)::w)=Pi.single i (xbit a : ZMod 2)+bitsX w := by
      simp only [bitsX,List.map_cons,List.sum_cons]
    have bz : bitsZ ((i,a)::w)=Pi.single i (zbit a : ZMod 2)+bitsZ w := by
      simp only [bitsZ,List.map_cons,List.sum_cons]
    have nw : nativeWord ((i,a)::w)=raw (i,a)*nativeWord w := by
      simp only [nativeWord,List.map_cons,List.prod_cons]
    rw [nw,bx,bz,hz,Matrix.mul_smul]
    cases a
    · refine ⟨z,?_⟩
      simp only [xbit,zbit,Nat.cast_zero,Nat.cast_one,Pi.single_zero,zero_add,← merge,
        singleton,Matrix.mul_assoc]
    · refine ⟨z*(Complex.I*t),?_⟩
      simp only [xbit,zbit,Nat.cast_one,← merge,singleton,y_factor,Matrix.smul_mul,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (raw (i,.Z)) (mask .X (bitsX w)),ht,Matrix.smul_mul,Matrix.mul_smul]
      simp only [smul_smul,Matrix.mul_assoc]
    · refine ⟨z*t,?_⟩
      simp only [xbit,zbit,Nat.cast_zero,Nat.cast_one,Pi.single_zero,zero_add,← merge,
        singleton,← Matrix.mul_assoc,ht,Matrix.smul_mul,smul_smul]

private theorem masks_prod {T : Type*} (f : T → Bits I) (a : Axis) (l : List T) :
    (l.map (fun t => mask a (f t))).prod=mask a (l.map f).sum := by
  induction l with
  | nil => simp [empty_mask]
  | cons t l ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,merge]

/-- Over F₂ a finite row sum is the binary stabilizer span. -/
def Distance (checks : X → Bits I) (stabs : Z → Bits I) (d : ℕ) : Prop :=
  ∀ v, rowMap checks v=0 → weight v<d → ∃ rows : List Z, (rows.map stabs).sum=v

theorem discrepancy (rx : X → Bits I) (rz : Z → Bits I) (d : ℕ)
    (dx : Distance rz rx d) (dz : Distance rx rz d)
    (w : Word I) (hx : wx w<d) (hz : wz w<d) (zero : wordShift rx rz w=0) :
    ∃ (z : ℂ) (cs : List (X ⊕ Z)), nativeWord w=z • (cs.map (chipCheck rx rz)).prod := by
  rw [bits_shift] at zero
  have x : rowMap rz (bitsX w)=0 := congrArg (fun p => p.2.val) zero
  have z : rowMap rx (bitsZ w)=0 := congrArg (fun p => p.1.val) zero
  obtain ⟨xs,ex⟩ := dx _ x (lt_of_le_of_lt (bits_weight w).1 hx)
  obtain ⟨zs,ez⟩ := dz _ z (lt_of_le_of_lt (bits_weight w).2 hz)
  obtain ⟨c,h⟩ := normal_form w
  refine ⟨c,xs.map Sum.inl ++ zs.map Sum.inr,?_⟩
  rw [List.map_append,List.map_map,List.map_map,List.prod_append,h,← ex,← ez,← masks_prod rx .X xs,← masks_prod rz .Z zs]
  rfl

open MemoryProofs.CSSPairedEnergy

def doubleRows (r : X → Bits I) (a : X × Bool) := bankRow a.2 (r a.1)
def slice (u : Bits (Bool × I)) (b : Bool) : Bits I := fun i => u (b,i)

omit [DecidableEq I] in
theorem double_apply (r : X → Bits I) (v : Bits (Bool × I)) (a : X) (b : Bool) :
    rowMap (doubleRows r) v (a,b)=rowMap r (slice v b) a := by
  rw [rowMap_apply,Fintype.sum_prod_type]
  cases b <;> simp [doubleRows,bankRow,slice,Fintype.sum_bool]

omit [DecidableEq I] in
theorem double_weight (u : Bits (Bool × I)) :
    weight u=weight (slice u false)+weight (slice u true) := by
  simp only [weight,Finset.card_filter,Fintype.sum_prod_type,slice,Fintype.sum_bool]
  exact add_comm _ _

omit [DecidableEq I] in
theorem check_weight [Fintype X] (r : X → Bits I) (v : Bits (Bool × I)) :
    weight (rowMap (doubleRows r) v)=weight (rowMap r (slice v false))+weight (rowMap r (slice v true)) := by
  simp only [weight,Finset.card_filter,Fintype.sum_prod_type,Fintype.sum_bool,
    double_apply,Finset.sum_add_distrib]
  exact add_comm _ _

omit [DecidableEq I] in
/-- The two-bank soundness constant is the original one. -/
theorem paired_sound [Fintype X] (r : X → Bits I) (κ : ℝ) (pos : 0 < κ)
    (sound : Sound (rowMap r) κ) : Sound (rowMap (doubleRows r)) κ := by
  intro v
  obtain ⟨x,hx,ax⟩ := BinarySection.attained (rowMap r) (slice v false)
  obtain ⟨y,hy,ay⟩ := BinarySection.attained (rowMap r) (slice v true)
  let z : Bits (Bool × I) := fun i => if i.1 then y i.2 else x i.2
  have eq : rowMap (doubleRows r) z=rowMap (doubleRows r) v := by
    funext ⟨a,b⟩
    rw [double_apply,double_apply]
    cases b
    · exact congrFun hx a
    · exact congrFun hy a
  have cost : kernelDist (rowMap (doubleRows r)) v ≤ weight z := by
    rw [min_syndrome_weight]
    exact Nat.sInf_le ⟨z,eq,rfl⟩
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cost) pos.le).trans
  rw [check_weight,double_weight]
  change κ*((weight x+weight y:ℕ):ℝ) ≤ _
  rw [ax,ay,Nat.cast_add,Nat.cast_add,mul_add]
  exact add_le_add (sound _) (sound _)

omit [DecidableEq I] in
/-- No extra loss in the distance for identical banks. -/
theorem paired_distance (r : X → Bits I) (s : Z → Bits I) (d : ℕ) (dist : Distance r s d) :
    Distance (doubleRows r) (doubleRows s) d := by
  intro v zero short
  rw [double_weight] at short
  have each (b : Bool) : rowMap r (slice v b)=0 := by
    funext a
    rw [← double_apply,zero]
    rfl
  obtain ⟨xs,hx⟩ := dist _ (each false) (by omega)
  obtain ⟨ys,hy⟩ := dist _ (each true) (by omega)
  let tags (b : Bool) (l : List Z) := l.map (fun a => (a,b))
  have lift (b : Bool) (l : List Z) :
      ((tags b l).map (doubleRows s)).sum=bankRow b (l.map s).sum := by
    induction l with
    | nil => funext i; simp [tags,bankRow]
    | cons a l ih =>
      change doubleRows s (a,b)+((tags b l).map (doubleRows s)).sum=_
      rw [ih,List.map_cons,List.sum_cons]
      funext i
      by_cases h : i.1=b <;> simp [doubleRows,bankRow,h]
  refine ⟨tags false xs ++ tags true ys,?_⟩
  rw [List.map_append,List.sum_append,lift,lift,hx,hy]
  funext ⟨b,i⟩
  cases b <;> simp [bankRow,slice]

end
end MemoryProofs.CSSBinaryDistance

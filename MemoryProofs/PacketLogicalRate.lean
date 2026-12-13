import MemoryProofs.PacketOperatorClock

namespace MemoryProofs.PacketLogicalRate
open Matrix Finset MemoryProofs.Thermal MemoryProofs.ResonantPackets MemoryProofs.PrivatePacket
open MemoryProofs.PacketThermalReturn MemoryProofs.PacketOperatorClock MemoryProofs.PacketExchangeSupport
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {I J S : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

local notation "Bath" => J → Bool

private theorem lowering_source (label : I → S) (e : S → ℝ) (dest : S → S)
    (A : Mat I) (shift : ∀ y x, A y x ≠ 0 → label y=dest (label x)) (ω : ℝ) :
    lowering (e ∘ label) ω A = A*Diagonal.realDiag
      (fun x => if e (label x)-e (dest (label x))=ω then 1 else 0) := by
  ext y x
  by_cases h : A y x=0
  · simp [lowering,Diagonal.realDiag,Matrix.mul_diagonal,h]
  · simp only [lowering,Diagonal.realDiag,Matrix.mul_diagonal,Function.comp_apply,shift y x h]
    split <;> simp

omit [Fintype I] [DecidableEq I] in
private theorem lower_adj (e : I → ℝ) (ω : ℝ) (A : Mat I) (herm : Aᴴ=A) :
    (lowering e ω A)ᴴ=lowering e (-ω) A := by
  ext y x
  have test : e y-e x=ω ↔ e x-e y = -ω := by constructor <;> intro h <;> linarith
  have entry := congrFun (congrFun herm y) x
  simp only [Matrix.conjTranspose_apply] at entry
  simp only [lowering,Matrix.conjTranspose_apply,apply_ite,star_zero,test,entry]
  split <;> simp_all

omit [Fintype I] in
private theorem realDiag_herm (f : I → ℝ) : (Diagonal.realDiag f)ᴴ=Diagonal.realDiag f := by
  simp [Diagonal.realDiag,Matrix.diagonal_conjTranspose,Complex.star_def]

omit [Fintype I] [DecidableEq I] in
private theorem local_product (j : J) (R T : Mat Bool) :
    ModeTensor.localOp j R*ModeTensor.localOp j T=ModeTensor.localOp j (R*T) := by
  simp only [ModeTensor.localOp,ModeTensor.mul]
  apply congrArg ModeTensor.tensor
  funext k
  by_cases h : j=k <;> simp [h]

private def low (e : I → ℝ) (ω : ℝ) (x : I) : ℝ := if e x=ω then 1 else 0

private def occupation (b : Bool) : Mat Bool := Matrix.diagonal (fun x => if x=b then 1 else 0)

private theorem raising_ops :
    raisingᴴ*raising=occupation false ∧ raising*raisingᴴ=occupation true ∧
      raising*raising=0 ∧ raisingᴴ*raisingᴴ=0 := by
  constructor
  · ext a b
    cases a <;> cases b <;> simp [raising,occupation,Matrix.diagonal_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fintype.univ_bool]
  constructor
  · ext a b
    cases a <;> cases b <;> simp [raising,occupation,Matrix.diagonal_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fintype.univ_bool]
  constructor
  · ext a b
    cases a <;> cases b <;> simp [raising,Matrix.mul_apply,Fintype.univ_bool]
  · ext a b
    cases a <;> cases b <;> simp [raising,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.univ_bool]

private theorem flip_ops : PrivatePacket.flipᴴ*PrivatePacket.flip=1 := by
  ext a b
  cases a <;> cases b <;> simp [PrivatePacket.flip,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply,Fintype.univ_bool]

omit [Fintype I] [DecidableEq I] in
private theorem local_identity (j : J) : ModeTensor.localOp j (1:Mat Bool)=1 := by
  simpa only [ModeTensor.localOp,ite_self] using (ModeTensor.one (J := J) (K := Bool))

omit [Fintype I] [DecidableEq I] in
private theorem local_zero (j : J) : ModeTensor.localOp j (0:Mat Bool)=0 := by
  ext x y
  exact prod_eq_zero (mem_univ j) (by simp)

omit [Fintype I] [DecidableEq I] in
private theorem packet_occupation (ω : J → ℝ) (β : ℝ) (j : J) (b : Bool) :
    (∑ η : Bath, (probability (energy ω) β η:ℂ)*ModeTensor.localOp j (occupation b) η η) =
      (probability (spinEnergy (ω j)) β b:ℂ) := by
  simp only [ModeTensor.diag_local,occupation,Matrix.diagonal_apply_eq]
  have cast (x : Bool) : (if x=b then 1 else 0 : ℂ) =
      ((if x=b then 1 else 0 : ℝ):ℂ) := by split <;> simp
  simp_rw [cast,← Complex.ofReal_mul,← Complex.ofReal_sum,packet_gibbs_product]
  rw [packet_marginal ω β j (fun x => if x=b then (1:ℝ) else 0)]
  simp

omit [Fintype I] [DecidableEq I] in
private theorem compress_tensor (ω : J → ℝ) (β : ℝ) (D : Mat I) (R : Mat Bath) :
    thermalCompress (energy ω) β (D ⊗ₖ R) =
      (∑ η : Bath, (probability (energy ω) β η:ℂ)*R η η) • D := by
  ext x y
  simp only [thermalCompress,Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,sum_mul]
  apply sum_congr rfl
  intro η _
  ring

omit [Fintype I] [DecidableEq I] in
private theorem compress_identity (ω : J → ℝ) (β : ℝ) (D : Mat I) :
    thermalCompress (energy ω) β (D ⊗ₖ (1:Mat Bath))=D := by
  rw [compress_tensor]
  simp only [Matrix.one_apply_eq,mul_one,← Complex.ofReal_sum,probabilities_sum,
    Complex.ofReal_one,one_smul]

/-- The square of one resonant contact has a Gibbs average that is scalar
on each syndrome, even when the proposal acts by a unitary on its logical
multiplicity space. -/
theorem compress_contact_square (label : I → S) (e : S → ℝ) (dest : S → S)
    (A : Mat I) (herm : Aᴴ=A) (unitary : Aᴴ*A=1)
    (shift : ∀ y x, A y x ≠ 0 → label y=dest (label x))
    (ω : J → ℝ) (β : ℝ) (j : J) (gap : 0 ≤ ω j) :
    let C := contact (e ∘ label) ω j A
    thermalCompress (energy ω) β (C*C)=Diagonal.realDiag
      (fun x => if |e (dest (label x))-e (label x)|=ω j then
        logistic β (e (dest (label x))-e (label x)) else 0) := by
  let Δ (x : I) := e (label x)-e (dest (label x))
  let L (v : ℝ) := Diagonal.realDiag (low Δ v)
  let R := ModeTensor.localOp j raising
  let V := A ⊗ₖ (1:Mat Bath)
  have adjV : Vᴴ*V=1 := by
    simp only [V,CarrierSwap.adj_tensor,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      unitary,Matrix.one_mul,Matrix.one_kronecker_one]
  have ls (v : ℝ) : lowering (e ∘ label) v A=A*L v := lowering_source label e dest A shift v
  have proj (v : ℝ) : L v*L v=L v := by
    dsimp only [L,Diagonal.realDiag]
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext x
    by_cases eq : Δ x=v <;> simp [low,eq]
  let C := contact (e ∘ label) ω j A
  change thermalCompress (energy ω) β (C*C)=_
  have hC : Cᴴ=C := contact_hermitian _ _ _ _
  rw [show C*C=Cᴴ*C from by rw [hC]]
  have remove (T : Mat (I × Bath)) : (V*T)ᴴ*(V*T)=Tᴴ*T := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,adjV,Matrix.one_mul]
  rcases gap.eq_or_lt with zero|pos
  · have z : ω j=0 := zero.symm
    let F := ModeTensor.localOp j PrivatePacket.flip
    let c : ℂ := (Real.sqrt 2:ℂ)⁻¹
    have factor : C=V*(c • (L 0 ⊗ₖ F)) := by
      dsimp only [C]
      rw [zero_contact _ ω j A z herm,ls,Matrix.mul_smul,← Matrix.mul_kronecker_mul,Matrix.one_mul]
    have squareF : Fᴴ*F=1 := by dsimp only [F]; rw [ModeTensor.local_adjoint,local_product,flip_ops,local_identity]
    have c2 : star c*c=(1/2:ℂ) := by
      have h : ((Real.sqrt 2:ℝ)^2)=2 := Real.sq_sqrt (by norm_num)
      have sq : ((Real.sqrt 2:ℂ)^2)=2 := by exact_mod_cast h
      simp only [c,star_inv₀,Complex.star_def,Complex.conj_ofReal]
      rw [← mul_inv,← pow_two,sq,one_div]
    rw [factor,remove,Matrix.conjTranspose_smul,CarrierSwap.adj_tensor,realDiag_herm,
      Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_kronecker_mul,proj,squareF,smul_smul,c2]
    change compressLinear (energy ω) β ((1/2:ℂ) • (L 0 ⊗ₖ (1:Mat Bath)))=_
    rw [map_smul,compressLinear_apply,compress_identity]
    ext x y
    by_cases eq : x=y
    · subst y
      by_cases h : Δ x=0
      · have hz : e (dest (label x))-e (label x)=0 := by dsimp [Δ] at h; linarith
        norm_num [L,low,h,z,hz,logistic,Diagonal.realDiag,Matrix.smul_apply,smul_eq_mul]
      · have hz : e (dest (label x))-e (label x) ≠ 0 := by
          intro eq
          apply h
          dsimp [Δ]
          linarith
        simp [L,low,h,z,hz,Diagonal.realDiag,Matrix.smul_apply]
    · simp [L,Diagonal.realDiag,Matrix.diagonal_apply,Matrix.smul_apply,eq]
  · let D := L (ω j)
    let U := L (-(ω j))
    let T := D ⊗ₖ R + U ⊗ₖ Rᴴ
    have factor : C=V*T := by
      dsimp only [C]
      rw [positive_contact _ ω j A pos,lower_adj _ _ A herm,ls,ls]
      simp only [V,T,D,U,R,Matrix.mul_add,← Matrix.mul_kronecker_mul,Matrix.one_mul,ModeTensor.local_adjoint]
    have op₁ : Rᴴ*R=ModeTensor.localOp j (occupation false) := by
      dsimp only [R]; rw [ModeTensor.local_adjoint,local_product,raising_ops.1]
    have op₂ : R*Rᴴ=ModeTensor.localOp j (occupation true) := by
      dsimp only [R]; rw [ModeTensor.local_adjoint,local_product,raising_ops.2.1]
    have z₁ : R*R=0 := by dsimp only [R]; rw [local_product,raising_ops.2.2.1,local_zero]
    have z₂ : Rᴴ*Rᴴ=0 := by dsimp only [R]; rw [ModeTensor.local_adjoint,local_product,raising_ops.2.2.2,local_zero]
    rw [factor,remove]
    have squareT : Tᴴ*T=
        D ⊗ₖ ModeTensor.localOp j (occupation false)+U ⊗ₖ ModeTensor.localOp j (occupation true) := by
      simp only [T,Matrix.conjTranspose_add,CarrierSwap.adj_tensor,Matrix.conjTranspose_conjTranspose,
        show Dᴴ=D from realDiag_herm _,show Uᴴ=U from realDiag_herm _,Matrix.add_mul,Matrix.mul_add,
        ← Matrix.mul_kronecker_mul,z₁,z₂,Matrix.kronecker_zero,add_zero,zero_add,
        show D*D=D from proj _,show U*U=U from proj _,op₁,op₂]
    rw [squareT]
    change compressLinear (energy ω) β (_+_)=_
    rw [map_add,compressLinear_apply,compressLinear_apply,compress_tensor,compress_tensor,
      packet_occupation,packet_occupation,(gibbs_weights (ω j) β).1,(gibbs_weights (ω j) β).2]
    ext x y
    by_cases eq : x=y
    · subst y
      by_cases up : e (dest (label x))-e (label x)=ω j
      · have h : Δ x= -(ω j) := by dsimp [Δ]; linarith
        have ne : Δ x ≠ ω j := by rw [h]; linarith
        simp [D,U,L,low,h,ne,up,abs_of_pos pos,logistic,Diagonal.realDiag,
          show -(ω j) ≠ ω j by linarith,
          Matrix.add_apply,Matrix.smul_apply]
      · by_cases down : Δ x=ω j
        · have h : e (dest (label x))-e (label x)= -(ω j) := by dsimp [Δ] at down; linarith
          have ne : Δ x ≠ -(ω j) := by rw [down]; linarith
          simp [D,U,L,low,h,ne,down,abs_of_pos pos,logistic,Diagonal.realDiag,
            show ω j ≠ -(ω j) by linarith,
            Matrix.add_apply,Matrix.smul_apply]
        · have ne : Δ x ≠ -(ω j) := by intro eq; apply up; dsimp [Δ] at eq; linarith
          have ng : |e (dest (label x))-e (label x)| ≠ ω j := by
            intro h
            by_cases nn : 0 ≤ e (dest (label x))-e (label x)
            · rw [abs_of_nonneg nn] at h
              exact up h
            · rw [abs_of_neg (lt_of_not_ge nn)] at h
              exact down (by dsimp [Δ]; linarith)
          simp [D,U,L,low,ne,down,ng,Diagonal.realDiag,Matrix.add_apply,Matrix.smul_apply]
    · simp [D,U,L,Diagonal.realDiag,Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,eq]

section Quadratic
open MemoryProofs.PacketRemainder
variable {P : Type*} [Fintype P] [DecidableEq P]

private theorem mixed_zero (e : I → ℝ) (ω : J → ℝ) (β : ℝ) (A B : Mat I)
    {j k : J} (ne : j ≠ k) (v : I × Bath → ℝ) :
    thermalCompress (energy ω) β
      (contact e ω j A*Diagonal.realDiag v*contact e ω k B)=0 := by
  ext x y
  simp only [thermalCompress,Matrix.zero_apply]
  apply sum_eq_zero
  intro η _
  rw [Matrix.mul_apply]
  have term (z : I × Bath) :
      (contact e ω j A*Diagonal.realDiag v) (x,η) z*contact e ω k B z (y,η)=0 := by
    rw [Diagonal.realDiag,Matrix.mul_diagonal]
    by_cases h : contact e ω j A (x,η) z=0
    · simp [h]
    · have zero : contact e ω k B z (y,η)=0 := by
        by_contra nonzero
        exact (contact_private_flip e ω j A (x,η) z h).1
          (((contact_private_flip e ω k B z (y,η) nonzero).2 j ne).symm)
      simp [zero]
  rw [sum_eq_zero (fun z _ => term z),mul_zero]

private theorem compress_quadratic_sum (e : I → ℝ) (ω : J → ℝ) (β : ℝ) (A : J → Mat I)
    (v : I × Bath → ℝ) :
    let K := ∑ j, contact e ω j (A j)
    thermalCompress (energy ω) β (K*Diagonal.realDiag v*K) =
      ∑ j, thermalCompress (energy ω) β
        (contact e ω j (A j)*Diagonal.realDiag v*contact e ω j (A j)) := by
  dsimp only
  simp only [Matrix.sum_mul,Matrix.mul_sum,← compressLinear_apply,map_sum]
  apply sum_congr rfl
  intro j _
  apply Finset.sum_eq_single j
  · intro k _ ne
    exact mixed_zero e ω β (A k) (A j) ne v
  · simp

private theorem compress_diagonal_right (e : Bath → ℝ) (β : ℝ)
    (M : Mat (I × Bath)) (a : I → ℝ) :
    thermalCompress e β (M*Diagonal.realDiag (fun x : I × Bath => a x.1)) =
      thermalCompress e β M*Diagonal.realDiag a := by
  ext x y
  simp only [Diagonal.realDiag,Matrix.mul_diagonal,thermalCompress,Finset.sum_mul,mul_assoc]

private theorem compress_diagonal_left (e : Bath → ℝ) (β : ℝ)
    (M : Mat (I × Bath)) (a : I → ℝ) :
    thermalCompress e β (Diagonal.realDiag (fun x : I × Bath => a x.1)*M) =
      Diagonal.realDiag a*thermalCompress e β M := by
  ext x y
  simp only [Diagonal.realDiag,Matrix.diagonal_mul,thermalCompress,Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  ring

omit [Fintype I] [DecidableEq I] in
private theorem contact_nonzero (e : I → ℝ) (ω : J → ℝ) (j : J) (A : Mat I)
    (herm : Aᴴ=A) (x y : I × Bath) (h : contact e ω j A y x ≠ 0) : A y.1 x.1 ≠ 0 := by
  intro hz
  have hx : A x.1 y.1=0 := by
    have adj := congrFun (congrFun herm x.1) y.1
    simpa [Matrix.conjTranspose_apply,hz] using adj.symm
  apply h
  simp [contact,exchange,transfer,Matrix.conjTranspose_apply,Matrix.smul_apply,hz,hx]

private theorem contact_move (label : I → S) (dest : S → S) (e : S → ℝ) (ω : J → ℝ)
    (j : J) (A : Mat I) (herm : Aᴴ=A)
    (shift : ∀ y x, A y x ≠ 0 → label y=dest (label x)) (f : S → ℝ) :
    let C := contact (e ∘ label) ω j A
    Diagonal.realDiag (fun x : I × Bath => f (label x.1))*C =
      C*Diagonal.realDiag (fun x : I × Bath => f (dest (label x.1))) := by
  dsimp only
  ext y x
  simp only [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : contact (e ∘ label) ω j A y x=0
  · simp [h]
  · rw [shift _ _ (contact_nonzero _ _ _ _ herm _ _ h),mul_comm]

/-- The compressed quadratic coefficient equals the logistic generator
as a full matrix. Coherent logical superpositions can be present in
each input syndrome. -/
theorem operator_quadratic_clock (label : I → S) (e : S → ℝ)
    (ω : J → ℝ) (owner : J → P) (A : P → Mat I) (dest : P → S → S)
    (herm : ∀ p, (A p)ᴴ=A p) (unitary : ∀ p, (A p)ᴴ*A p=1)
    (shift : ∀ p y x, A p y x ≠ 0 → label y=dest p (label x))
    (gaps : ∀ j, 0 ≤ ω j)
    (present : ∀ p x, ∃! j, owner j=p ∧ |e (dest p x)-e x|=ω j)
    (β : ℝ) (f : S → ℝ) :
    let K := ∑ j, contact (e ∘ label) ω j (A (owner j))
    let F := Diagonal.realDiag (fun x : I × Bath => f (label x.1))
    thermalCompress (energy ω) β ((1/2:ℝ) • commutator (Complex.I • K)
      (commutator (Complex.I • K) F)) = Diagonal.realDiag
      (fun x => ∑ p, logistic β (e (dest p (label x))-e (label x))*
        (f (dest p (label x))-f (label x))) := by
  let C (j : J) := contact (e ∘ label) ω j (A (owner j))
  let K := ∑ j, C j
  let v (x : I × Bath) := f (label x.1)
  let F := Diagonal.realDiag v
  let D := Diagonal.realDiag (fun x : I => f (label x))
  let Z := compressLinear (S := I) (energy ω) β
  let rate (j : J) (x : I) :=
    if |e (dest (owner j) (label x))-e (label x)|=ω j then
      logistic β (e (dest (owner j) (label x))-e (label x)) else 0
  have sq (j : J) : Z (C j*C j)=Diagonal.realDiag (rate j) :=
    compress_contact_square label e (dest (owner j)) _ (herm _) (unitary _) (shift _) ω β j (gaps j)
  have move (j : J) : F*C j=C j*Diagonal.realDiag
      (fun x : I × Bath => f (dest (owner j) (label x.1))) :=
    contact_move label (dest (owner j)) e ω j _ (herm _) (shift _) f
  have same (j : J) : Z (C j*F*C j)=Diagonal.realDiag (rate j)*
      Diagonal.realDiag (fun x : I => f (dest (owner j) (label x))) := by
    rw [Matrix.mul_assoc,move,← Matrix.mul_assoc]
    let a (x : I) := f (dest (owner j) (label x))
    have h := compress_diagonal_right (energy ω) β (C j*C j) a
    change Z ((C j*C j)*Diagonal.realDiag (fun x : I × Bath => a x.1)) =
      Z (C j*C j)*Diagonal.realDiag a at h
    rw [sq j] at h
    exact h
  have all : Z (K*F*K)=∑ j, Z (C j*F*C j) :=
    compress_quadratic_sum (e ∘ label) ω β (fun j => A (owner j)) v
  have squares : Z (K*K)=∑ j, Diagonal.realDiag (rate j) := by
    have h := compress_quadratic_sum (e ∘ label) ω β (fun j => A (owner j)) (fun _ => 1)
    have one : Diagonal.realDiag (fun _ : I × Bath => 1)=1 := by simp [Diagonal.realDiag]
    simp only [one,Matrix.mul_one] at h
    change Z (K*K)=∑ j, Z (C j*C j) at h
    simpa only [sq] using h
  have right : Z (K*K*F)=Z (K*K)*D := compress_diagonal_right (energy ω) β (K*K) (fun x => f (label x))
  have left : Z (F*(K*K))=D*Z (K*K) := compress_diagonal_left (energy ω) β (K*K) (fun x => f (label x))
  change Z ((1/2:ℝ) • commutator (Complex.I • K) (commutator (Complex.I • K) F))=_
  rw [quadratic_formula,map_sub,map_smul,map_add,all,right,left,squares]
  simp_rw [same]
  simp only [Matrix.sum_mul,Matrix.mul_sum,D,Diagonal.realDiag,Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases eq : x=y
  · subst y
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
      Matrix.diagonal_apply_eq]
    have weighted : (∑ j, rate j x * (f (dest (owner j) (label x))-f (label x))) =
        ∑ p, logistic β (e (dest p (label x))-e (label x))*
          (f (dest p (label x))-f (label x)) := by
      let a (p : P) := logistic β (e (dest p (label x))-e (label x))*
        (f (dest p (label x))-f (label x))
      let q (p : P) := |e (dest p (label x))-e (label x)|
      calc
        _ = ∑ j, ∑ p, if owner j=p ∧ q p=ω j then a p else 0 := by
          apply sum_congr rfl
          intro j _
          simp only [ite_and,Finset.sum_ite_eq,mem_univ,if_true,rate,q,a]
          split <;> simp_all
        _ = ∑ p, a p := by
          rw [sum_comm]
          apply sum_congr rfl
          intro p _
          obtain ⟨j,hj,unique⟩ := present p (label x)
          rw [sum_eq_single j]
          · simp [q,hj.1,hj.2]
          · intro k _ ne
            exact if_neg (fun hk => ne (unique k hk))
          · simp
    rw [← weighted]
    push_cast
    simp only [mul_sub,Finset.sum_sub_distrib]
    have swap (j : J) : (f (label x):ℂ)*(rate j x:ℂ)=(rate j x:ℂ)*(f (label x):ℂ) :=
      mul_comm _ _
    have reorder : (∑ j, (f (label x):ℂ)*(rate j x:ℂ)) =
        ∑ j, (rate j x:ℂ)*(f (label x):ℂ) :=
      sum_congr rfl (fun j _ => swap j)
    rw [reorder]
    ring
  · simp [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,
      Matrix.diagonal_apply,eq]

end Quadratic
end
end MemoryProofs.PacketLogicalRate

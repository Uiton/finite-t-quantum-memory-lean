import MemoryProofs.PacketSupport
import MemoryProofs.PhysicalCNOT
import MemoryProofs.Sylvester

namespace MemoryProofs.PacketCheckReadout
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketSupport
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

section Orthogonal
variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

/-- A real function of orthogonal Hermitian projections is bounded in
operator norm by the supremum of its coefficients. -/
theorem weighted_projection_norm (P : R → Mat I) (c : R → ℝ)
    (herm : ∀ x, (P x)ᴴ=P x)
    (orth : ∀ x y, P x*P y=if x=y then P x else 0)
    {m : ℝ} (hm : 0 ≤ m) (hc : ∀ x, ‖c x‖ ≤ m) :
    ‖∑ x, (c x:ℂ) • P x‖ ≤ m := by
  let A := ∑ x, (c x:ℂ) • P x
  have hA : A.IsHermitian := by
    show Aᴴ=A
    simp [A,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,herm]
  have left (x : R) : P x*A=(c x:ℂ) • P x := by
    simp only [A,Matrix.mul_sum,Matrix.mul_smul,orth,smul_ite,smul_zero,Finset.sum_ite_eq,
      mem_univ,if_true]
  have evBound (i : I) : ‖hA.eigenvalues i‖ ≤ m := by
    let v : I → ℂ := hA.eigenvectorBasis i
    let ev := hA.eigenvalues i
    have eig : A *ᵥ v = (ev:ℂ) • v := by
      simpa only [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
    by_cases existsSome : ∃ j, P j *ᵥ v ≠ 0
    · obtain ⟨j,nz⟩ := existsSome
      have eq : (ev:ℂ) • (P j *ᵥ v) = (c j:ℂ) • (P j *ᵥ v) := by
        rw [← Matrix.mulVec_smul,eig.symm,Matrix.mulVec_mulVec,left,Matrix.smul_mulVec_assoc]
      have same : (ev:ℂ)=(c j:ℂ) := smul_left_injective ℂ nz eq
      change ‖ev‖ ≤ m
      rw [Complex.ofReal_injective same]
      exact hc j
    · have mapZero (j : R) : P j *ᵥ v=0 := not_ne_iff.mp (fun h => existsSome ⟨j,h⟩)
      have zero : A *ᵥ v=0 := by
        ext j
        simp only [A,Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
          Finset.sum_mul]
        rw [sum_comm]
        simp only [mul_assoc,← mul_sum]
        apply sum_eq_zero
        intro k _
        have h := congrFun (mapZero k) j
        change (∑ i, P k j i*v i)=0 at h
        rw [h,mul_zero]
      have nz : v≠0 := hA.eigenvectorBasis.orthonormal.ne_zero i
      have zev : (ev:ℂ)=0 := (smul_eq_zero.mp (eig.symm.trans zero)).resolve_right nz
      change ‖ev‖ ≤ m
      rw [show ev=0 from Complex.ofReal_eq_zero.mp zev,norm_zero]
      exact hm
  let U : Mat I := hA.eigenvectorUnitary
  have unit : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have co : Uᴴ*(Uᴴ)ᴴ=1 := by simpa only [Matrix.conjTranspose_conjTranspose] using unit
  have spec : A=U*Diagonal.realDiag hA.eigenvalues*Uᴴ := hA.spectral_theorem
  change ‖A‖ ≤ m
  rw [spec,Sylvester.right_norm co,Sylvester.left_norm unit]
  exact Diagonal.diag_norm_le _ hm (fun i => by simpa only [Complex.norm_real] using evBound i)

end Orthogonal

section Masks
variable {I X : Type*} [Fintype I] [DecidableEq I] [DecidableEq X]

/-- An ordered product is used even when the list contains redundant
checks. Locality follows from the individual factors. -/
def patternMask (P : X → Bool → Mat I) (s : Finset X) (b : s → Bool) : Mat I :=
  (s.attach.toList.map fun (x : s) => P x (b x)).prod

private theorem factors_commute {A : Type*} (P : A → Bool → Mat I)
    (comm : ∀ x y b c, Commute (P x b) (P y c)) (a : A) (b : Bool) (c : A → Bool)
    (xs : List A) : Commute (P a b) (xs.map fun x => P x (c x)).prod := by
  apply Commute.list_prod_right
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  exact comm _ _ _ _

private theorem factors_herm {A : Type*} (P : A → Bool → Mat I)
    (herm : ∀ x b, (P x b)ᴴ=P x b)
    (comm : ∀ x y b c, Commute (P x b) (P y c)) (c : A → Bool) (xs : List A) :
    ((xs.map fun x => P x (c x)).prod)ᴴ=(xs.map fun x => P x (c x)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,Matrix.conjTranspose_mul,ih,herm]
    exact (factors_commute P comm x (c x) c xs).eq.symm

private theorem factors_product {A : Type*} (P : A → Bool → Mat I)
    (orth : ∀ x b c, P x b*P x c=if b=c then P x b else 0)
    (comm : ∀ x y b c, Commute (P x b) (P y c)) (a b : A → Bool) (xs : List A) :
    (xs.map fun x => P x (a x)).prod*(xs.map fun x => P x (b x)).prod =
      if ∀ x ∈ xs, a x=b x then (xs.map fun x => P x (a x)).prod else 0 := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,List.forall_mem_cons]
    let U := (xs.map fun y => P y (a y)).prod
    let V := (xs.map fun y => P y (b y)).prod
    have reorder : (P x (a x)*U)*(P x (b x)*V)=(P x (a x)*P x (b x))*(U*V) := by
      rw [Matrix.mul_assoc (P x (a x)),← Matrix.mul_assoc U,
        (factors_commute P comm x (b x) a xs).eq.symm]
      simp only [Matrix.mul_assoc,U]
    rw [reorder,orth,ih]
    by_cases h : a x=b x <;> by_cases hs : ∀ y ∈ xs, a y=b y <;> simp [h,hs]

omit [DecidableEq X] in
theorem patternMask_herm (P : X → Bool → Mat I) (s : Finset X)
    (herm : ∀ x b, (P x b)ᴴ=P x b)
    (comm : ∀ x y b c, Commute (P x b) (P y c)) (a : s → Bool) :
    (patternMask P s a)ᴴ=patternMask P s a :=
  factors_herm (fun x : s => P x) (fun x => herm x) (fun x y => comm x y) a _

omit [DecidableEq X] in
theorem patternMask_orthogonal (P : X → Bool → Mat I) (s : Finset X)
    (orth : ∀ x b c, P x b*P x c=if b=c then P x b else 0)
    (comm : ∀ x y b c, Commute (P x b) (P y c)) (a b : s → Bool) :
    patternMask P s a*patternMask P s b = if a=b then patternMask P s a else 0 := by
  classical
  have all : (∀ x ∈ s.attach.toList, a x=b x) ↔ a=b := by
    constructor
    · intro h
      funext x
      exact h x (by simp)
    · rintro rfl
      simp
  unfold patternMask
  rw [factors_product (fun x : s => P x) (fun x => orth x) (fun x y => comm x y) a b]
  simp only [all]

variable {N : Type*} [Fintype N] [DecidableEq N]

private theorem factors_action {A : Type*} (P : A → Bool → Mat I) (E : Matrix I N ℂ)
    (obs : N → A → Bool) (agrees : ∀ x b, P x b*E=E*Diagonal.realDiag (fun j => if obs j x=b then 1 else 0))
    (b : A → Bool) (xs : List A) :
    (xs.map fun x => P x (b x)).prod * E =
      E * Diagonal.realDiag (fun j => if ∀ x ∈ xs, obs j x=b x then 1 else 0) := by
  classical
  induction xs with
  | nil =>
    simp only [List.map_nil,List.prod_nil,Matrix.one_mul,List.not_mem_nil,false_implies,implies_true,
      if_true,Diagonal.realDiag,Complex.ofReal_one,Matrix.diagonal_one,Matrix.mul_one]
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,Matrix.mul_assoc,ih,← Matrix.mul_assoc,agrees,Matrix.mul_assoc]
    congr 1
    rw [Diagonal.realDiag,Diagonal.realDiag,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext j
    simp only [List.forall_mem_cons]
    by_cases a : obs j x=b x <;> by_cases h : ∀ y ∈ xs, obs j y=b y <;> simp [a,h,Diagonal.realDiag]

omit [DecidableEq X] in
theorem patternMask_action (P : X → Bool → Mat I) (E : Matrix I N ℂ)
    (obs : N → X → Bool) (check : ∀ x b, P x b*E=E*Diagonal.realDiag (fun j => if obs j x=b then 1 else 0))
    (s : Finset X) (b : s → Bool) :
    patternMask P s b*E=E*Diagonal.realDiag (fun j => if (fun x : s => obs j x)=b then 1 else 0) := by
  unfold patternMask
  rw [factors_action (fun x : s => P x) E (fun j x => obs j x) (fun x => check x)]
  apply congrArg (fun M => E*M)
  apply congrArg Matrix.diagonal
  funext j
  have eq : (∀ x ∈ s.attach.toList, obs j x=b x) ↔ (fun x : s => obs j x)=b := by
    constructor
    · intro h
      funext x
      exact h x (by simp)
    · intro h x _
      exact congrFun h x
  simp only [eq,Diagonal.realDiag]

end Masks

section Readout
variable {Y K X N : Type*} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
  [DecidableEq X] [Fintype N] [DecidableEq N]

private def patternCoeff (obs : N → X → Bool) (s : Finset X) (a : N → ℝ) (b : s → Bool) : ℝ :=
  if h : ∃ n, (fun x : s => obs n x)=b then a h.choose else 0

/-- A check-supported function extends to the physical algebra using the
product projector of each bit pattern. Unrepresented patterns are given
coefficient zero. The resulting operator acts on the embedded sector by
the same function and obeys the original sup-norm bound. -/
theorem local_readout_of_projectors (P : X → Bool → Op Y K) (E : Matrix (Y → K) N ℂ)
    (obs : N → X → Bool) (patch : X → Finset Y)
    (localP : ∀ x b, P x b ∈ algebra K (patch x))
    (herm : ∀ x b, (P x b)ᴴ=P x b)
    (orth : ∀ x b c, P x b*P x c=if b=c then P x b else 0)
    (comm : ∀ x y b c, Commute (P x b) (P y c))
    (check : ∀ x b, P x b*E=E*Diagonal.realDiag (fun j => if obs j x=b then 1 else 0))
    (s : Finset X) (a : N → ℝ) (m : ℝ) (hm : 0 ≤ m) (bound : ∀ n, ‖a n‖ ≤ m)
    (localA : ∀ i j, (∀ x ∈ s, obs i x=obs j x) → a i=a j) :
    ∃ O : Op Y K, O ∈ algebra K (s.biUnion patch) ∧ ‖O‖ ≤ m ∧
      O*E=E*Diagonal.realDiag a := by
  classical
  let c := patternCoeff obs s a
  let O := ∑ b : s → Bool, (c b:ℂ) • patternMask P s b
  have coeffBound (p : s → Bool) : ‖c p‖ ≤ m := by
    unfold c patternCoeff
    split_ifs with h
    · exact bound _
    · simpa only [norm_zero] using hm
  have coeffValue (n : N) : c (fun x : s => obs n x)=a n := by
    have ex : ∃ i, (fun x : s => obs i x)=fun x : s => obs n x := ⟨n,rfl⟩
    dsimp only [c,patternCoeff]
    rw [dif_pos ex]
    exact localA _ _ (fun x hx => congrFun ex.choose_spec ⟨x,hx⟩)
  refine ⟨O, ?_, weighted_projection_norm _ c (patternMask_herm P s herm comm)
    (patternMask_orthogonal P s orth comm) hm coeffBound, ?_⟩
  · apply (algebra K (s.biUnion patch)).sum_mem
    intro b _
    apply (algebra K (s.biUnion patch)).smul_mem _ _
    unfold patternMask
    apply (algebra K (s.biUnion patch)).list_prod_mem
    intro Z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    have widen : patch (x:X) ⊆ s.biUnion patch :=
      fun i hi => mem_biUnion.mpr ⟨x,x.property,hi⟩
    exact (PacketSupport.mono (K := K) widen) (localP x (b x))
  · dsimp only [O]
    simp only [Matrix.sum_mul,Matrix.smul_mul,patternMask_action P E obs check,← Matrix.mul_smul,
      ← Matrix.mul_sum]
    congr 1
    ext i j
    by_cases eq : i=j
    · subst j
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Diagonal.realDiag,
        Matrix.diagonal_apply_eq,apply_ite,Complex.ofReal_one,Complex.ofReal_zero,
        mul_ite,mul_one,mul_zero,sum_ite_eq,sum_ite_eq',mem_univ,if_true,coeffValue]
    · simp [Matrix.sum_apply,Matrix.smul_apply,Diagonal.realDiag,Matrix.diagonal_apply,eq]

end Readout

section Signs
variable {I N : Type*} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]

def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The violated-check bit is the negative eigenvalue of the stabilizer. -/
def checkProjector (Z : Mat I) (b : Bool) : Mat I :=
  if b then PhysicalCNOT.penalty Z else 1-PhysicalCNOT.penalty Z

omit [Fintype I] in
theorem projector_herm (Z : Mat I) (herm : Zᴴ=Z) (b : Bool) :
    (checkProjector Z b)ᴴ=checkProjector Z b := by
  cases b <;> simp [checkProjector,Matrix.conjTranspose_sub,PhysicalCNOT.penalty_hermitian Z herm]

theorem projector_orth (Z : Mat I) (square : Z*Z=1) (a b : Bool) :
    checkProjector Z a*checkProjector Z b=if a=b then checkProjector Z a else 0 := by
  have idemp := PhysicalCNOT.penalty_projection Z square
  cases a <;> cases b <;> simp only [checkProjector,if_true,if_false,Bool.false_eq_true,
    Bool.true_eq_false,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,idemp]
  all_goals abel

theorem projectors_commute {Z W : Mat I} (comm : Commute Z W) (a b : Bool) :
    Commute (checkProjector Z a) (checkProjector W b) := by
  have h := PhysicalCNOT.penalty_comm comm
  cases a <;> cases b
  · exact ((Commute.one_left _).sub_left (Commute.one_right _)).sub_right
      ((Commute.one_left _).sub_left h)
  · exact (Commute.one_left _).sub_left h
  · exact (Commute.one_right _).sub_right h
  · exact h

theorem projector_action (Z : Mat I) (E : Matrix I N ℂ) (obs : N → Bool)
    (check : Z*E=E*Diagonal.realDiag (fun i => sign (obs i))) (b : Bool) :
    checkProjector Z b*E=E*Diagonal.realDiag (fun i => if obs i=b then 1 else 0) := by
  let D := Diagonal.realDiag (fun i => sign (obs i))
  have penalty : PhysicalCNOT.penalty Z*E=E*PhysicalCNOT.penalty D := by
    unfold PhysicalCNOT.penalty
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,check]
  have diag : checkProjector D b=Diagonal.realDiag (fun i => if obs i=b then 1 else 0) := by
    ext i j
    by_cases h : i=j
    · subst j
      cases b <;> cases x : obs i <;>
        norm_num [checkProjector,D,PhysicalCNOT.penalty,sign,x,Diagonal.realDiag,
          Matrix.one_apply,Matrix.smul_apply]
    · cases b <;> simp [checkProjector,D,PhysicalCNOT.penalty,Diagonal.realDiag,
        Matrix.one_apply,Matrix.diagonal_apply,Matrix.smul_apply,h]
  rw [← diag]
  cases b
  · change (1-PhysicalCNOT.penalty Z)*E=E*(1-PhysicalCNOT.penalty D)
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,penalty]
  · exact penalty

end Signs
end
end MemoryProofs.PacketCheckReadout

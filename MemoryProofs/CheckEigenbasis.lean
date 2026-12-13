import MemoryProofs.PacketContactNorm

namespace MemoryProofs.CheckEigenbasis
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketCheckReadout
open MemoryProofs.PacketContactNorm
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

private def bitCode {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i, if b i then 2^i.val else 0

private theorem bit_code_succ {n : ℕ} (b : Fin (n+1) → Bool) :
    bitCode b=(if b 0 then 1 else 0)+2*bitCode (fun i => b i.succ) := by
  unfold bitCode
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  cases h : b i.succ <;> simp [h,Fin.val_succ,pow_succ,Nat.mul_comm]

private theorem bit_code_injective (n : ℕ) : Function.Injective (bitCode (n := n)) := by
  induction n with
  | zero =>
    intro a b _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro a b eq
    rw [bit_code_succ,bit_code_succ] at eq
    have first : a 0=b 0 := by
      cases h : a 0 <;> cases k : b 0 <;> simp only [h,k,if_true,if_false,Bool.false_eq_true] at eq ⊢ <;> omega
    have rest : bitCode (fun i => a i.succ)=bitCode (fun i => b i.succ) := by rw [first] at eq; omega
    funext i
    exact Fin.cases first (congrFun (ih rest)) i

private theorem character_code {n : ℕ} (b : Fin n → Bool) :
    (∑ i, (2:ℝ)^i.val * sign (b i)) =
      (∑ i : Fin n, (2:ℝ)^i.val)-2*(bitCode b:ℝ) := by
  simp only [bitCode,Nat.cast_sum,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases h : b i <;> simp [h,sign]
  ring

private theorem character_injective (n : ℕ) :
    Function.Injective (fun b : Fin n → Bool => ∑ i, (2:ℝ)^i.val * sign (b i)) := by
  intro a b h
  dsimp only at h
  rw [character_code,character_code] at h
  apply bit_code_injective n
  exact_mod_cast (show (bitCode a:ℝ)=(bitCode b:ℝ) by linarith)

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
private theorem signed_sum_action {n : ℕ} (Z : Fin n → Mat S)
    (b : Fin n → Bool) (v : S → ℂ) (eig : ∀ i, Z i *ᵥ v=(sign (b i):ℂ) • v) :
    (∑ i, ((2:ℝ)^i.val:ℂ) • Z i) *ᵥ v =
      ((∑ i, (2:ℝ)^i.val * sign (b i):ℝ):ℂ) • v := by
  let A (i : Fin n) := ((2:ℝ)^i.val:ℂ) • Z i
  have distrib (t : Finset (Fin n)) : (∑ i ∈ t, A i) *ᵥ v=∑ i ∈ t, A i *ᵥ v := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [sum_insert hi,sum_insert hi,Matrix.add_mulVec,ih]
  change (∑ i, A i) *ᵥ v=_
  rw [distrib]
  simp only [A,Matrix.smul_mulVec_assoc,eig,smul_smul,← Complex.ofReal_mul,← Finset.sum_smul,
    ← Complex.ofReal_sum]
  push_cast
  rfl

private theorem opposite_eigenvector (Z : Mat S) (square : Z*Z=1)
    (b : Bool) (v : S → ℂ) (bad : Z *ᵥ v ≠ (sign b:ℂ) • v) :
    let u := Z *ᵥ v-(sign b:ℂ) • v
    u ≠ 0 ∧ Z *ᵥ u=(sign (!b):ℂ) • u := by
  dsimp only
  refine ⟨sub_ne_zero.mpr bad,?_⟩
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,square,Matrix.one_mulVec,Matrix.mulVec_smul]
  cases b <;> simp [sign,sub_eq_add_neg,add_comm]

private theorem basis_fin {n : ℕ} (Z : Fin n → Mat S) (herm : ∀ i, (Z i)ᴴ=Z i)
    (comm : ∀ i j, Commute (Z i) (Z j)) (square : ∀ i, Z i*Z i=1) :
    ∃ (U : Mat S) (b : S → Fin n → Bool), Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      ∀ i, Z i*U=U*Diagonal.realDiag (fun j => sign (b j i)) := by
  let coef (i : Fin n) := ((2:ℝ)^i.val:ℂ)
  let D := ∑ i, coef i • Z i
  have hD : D.IsHermitian := by
    show Dᴴ=D
    simp [D,coef,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,herm]
  let U : Mat S := hD.eigenvectorUnitary
  have iso : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hD.eigenvectorUnitary.2
  have cd (i : Fin n) : Commute D (Z i) :=
    Commute.sum_left univ (fun j => coef j • Z j) (Z i) (fun j _ => (comm j i).smul_left _)
  have common (j : S) : ∃ b : Fin n → Bool, ∀ i,
      Z i *ᵥ (hD.eigenvectorBasis j)=(sign (b i):ℂ) • (hD.eigenvectorBasis j) := by
    let v : S → ℂ := hD.eigenvectorBasis j
    let e := (hD.eigenvalues j:ℂ)
    have eig : D *ᵥ v=e • v := by
      simpa only [RCLike.real_smul_eq_coe_smul] using hD.mulVec_eigenvectorBasis j
    have nz : v ≠ 0 := hD.eigenvectorBasis.orthonormal.ne_zero j
    obtain ⟨w,hw,he,hws,_⟩ := joint_sign_vector D Z cd comm square univ e v nz eig
    choose b hb using fun i => hws i (mem_univ i)
    have value (w' : S → ℂ) (nonzero : w' ≠ 0) (eq : D *ᵥ w'=e • w')
        (b' : Fin n → Bool) (same : ∀ i, Z i *ᵥ w'=(sign (b' i):ℂ) • w') :
        e=((∑ i, (2:ℝ)^i.val * sign (b' i):ℝ):ℂ) :=
      smul_left_injective ℂ nonzero (eq.symm.trans (signed_sum_action Z b' w' same))
    refine ⟨b,fun i => ?_⟩
    change Z i *ᵥ v=(sign (b i):ℂ) • v
    by_contra bad
    let u := Z i *ᵥ v-(sign (b i):ℂ) • v
    obtain ⟨nu,opp⟩ := opposite_eigenvector (Z i) (square i) (b i) v bad
    have eigU : D *ᵥ u=e • u := by
      simp only [u,Matrix.mulVec_sub,Matrix.mulVec_smul,preserve_eigenvector (cd i) v e eig,eig,
        smul_sub,smul_smul,mul_comm]
    obtain ⟨w',nw',he',ws',old⟩ := joint_sign_vector D Z cd comm square univ e u nu eigU
    choose b' hb' using fun i => ws' i (mem_univ i)
    have same : b=b' := character_injective n (Complex.ofReal_injective
      ((value w hw he b hb).symm.trans (value w' nw' he' b' hb')))
    have signs : (sign (b' i):ℂ)=(sign (!(b i)):ℂ) :=
      smul_left_injective ℂ nw' ((hb' i).symm.trans (old i _ opp))
    rw [← same] at signs
    cases h : b i <;> norm_num [sign,h] at signs
  choose b hb using common
  refine ⟨U,b,iso,mul_eq_one_comm.mp iso,fun i => ?_⟩
  ext x j
  let v : S → ℂ := hD.eigenvectorBasis j
  have eq : (Z i *ᵥ v) x=((sign (b j i):ℂ) • v) x := congrFun (hb j i) x
  rw [Diagonal.realDiag,Matrix.mul_diagonal]
  simp only [Matrix.mul_apply,U,Matrix.IsHermitian.eigenvectorUnitary_apply]
  change (Z i *ᵥ v) x=v x*(sign (b j i):ℂ)
  exact eq.trans (mul_comm ..)

/-- A finite commuting family of Hermitian involutions has a complete
orthonormal basis with a sign for every member of the family. -/
theorem joint_basis {X : Type*} [Fintype X] (Z : X → Mat S) (herm : ∀ i, (Z i)ᴴ=Z i)
    (comm : ∀ i j, Commute (Z i) (Z j)) (square : ∀ i, Z i*Z i=1) :
    ∃ (U : Mat S) (b : S → X → Bool), Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      ∀ i, Z i*U=U*Diagonal.realDiag (fun j => sign (b j i)) := by
  let e := Fintype.equivFin X
  obtain ⟨U,b,iso,onto,existsSign⟩ := basis_fin (fun i => Z (e.symm i))
    (fun i => herm _) (fun i j => comm _ _) (fun i => square _)
  refine ⟨U,(fun j i => b j (e i)),iso,onto,fun i => ?_⟩
  simpa only [Equiv.symm_apply_apply] using existsSign (e i)

end
end MemoryProofs.CheckEigenbasis

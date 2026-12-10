import MemoryProofs.CNOT
import MemoryProofs.Sylvester

namespace MemoryProofs.CheckGate
open Matrix MemoryProofs.Diagonal MemoryProofs.Sylvester
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section
variable {n J : Type*} [Fintype n] [DecidableEq n] [Fintype J]
abbrev Mat (n : Type*) := Matrix n n ℂ

/-- P is the copied check in its conjugation law and Q the unchanged partner.
For an X row P is on the control, for a Z row P is on the target. -/
def H (P Q : J → Mat n) : Mat n := ∑ i, (P i + Q i)
def post (P Q : J → Mat n) : Mat n := ∑ i,
  ((P i + Q i - (P i*Q i + P i*Q i)) + Q i)

omit [DecidableEq n] in
theorem deficit (P Q : J → Mat n) :
    2 • H P Q - post P Q = ∑ i, (P i + (P i*Q i + P i*Q i)) := by
  simp only [H, post, two_nsmul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; abel

omit [DecidableEq n] in
theorem deficit_positive (P Q : J → Mat n)
    (ph : ∀ i, (P i)ᴴ=P i) (qh : ∀ i, (Q i)ᴴ=Q i)
    (pi : ∀ i, P i*P i=P i) (qi : ∀ i, Q i*Q i=Q i)
    (comm : ∀ i, Commute (P i) (Q i)) : (2 • H P Q - post P Q).PosSemidef := by
  rw [deficit]
  have hp i : (P i).PosSemidef := by
    simpa only [ph,pi] using Matrix.posSemidef_conjTranspose_mul_self (P i)
  have both i : (P i*Q i).PosSemidef := by
    have gram : (P i*Q i)ᴴ*(P i*Q i)=P i*Q i := calc
      _ = Q i*(P i*P i)*Q i := by rw [Matrix.conjTranspose_mul,ph,qh]; simp only [Matrix.mul_assoc]
      _ = P i*(Q i*Q i) := by rw [pi,(comm i).symm.eq,Matrix.mul_assoc]
      _ = _ := by rw [qi]
    simpa only [gram] using Matrix.posSemidef_conjTranspose_mul_self (P i*Q i)
  have hs (s : Finset J) : (∑ i ∈ s, (P i+(P i*Q i+P i*Q i))).PosSemidef := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Mat n).PosSemidef)
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact ((hp i).add ((both i).add (both i))).add ih
  exact hs _

omit [DecidableEq n] in
theorem post_commutes (P Q : J → Mat n)
    (pp : ∀ i j, Commute (P i) (P j)) (pq : ∀ i j, Commute (P i) (Q j))
    (qq : ∀ i j, Commute (Q i) (Q j)) : Commute (post P Q) (H P Q) := by
  apply Commute.sum_left; intro i _
  apply Commute.sum_right; intro j _
  have p := (pp i j).add_right (pq i j)
  have q := (pq j i).symm.add_right (qq i j)
  exact ((p.add_left q).sub_left ((p.mul_left q).add_left (p.mul_left q))).add_left q

def pull (G A : Mat n) := Gᴴ*A*G
omit [DecidableEq n] in
theorem pull_sum {G : Mat n} {P Q : J → Mat n}
    (hp : ∀ i, pull G (P i)=P i+Q i-(P i*Q i+P i*Q i)) (hq : ∀ i, pull G (Q i)=Q i) :
    pull G (H P Q)=post P Q := by
  unfold pull H post
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_add,Matrix.add_mul]
  apply Finset.sum_congr rfl; intro i _
  change pull G (P i)+pull G (Q i)=_
  rw [hp,hq]

theorem negative_exp_contraction {D : Mat n} (hd : D.PosSemidef) {β : ℝ} (hb : 0≤β) :
    ‖NormedSpace.exp ℂ ((-β : ℂ) • D)‖ ≤ 1 := by
  let U : Mat n := hd.isHermitian.eigenvectorUnitary
  have u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hd.isHermitian.eigenvectorUnitary.2
  let e := hd.isHermitian.eigenvalues
  have spec : D=U*realDiag e*Uᴴ := hd.isHermitian.spectral_theorem
  have inv : U⁻¹=Uᴴ := Matrix.inv_eq_left_inv u
  have unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse u)
  have scaled : (-β : ℂ) • D=U*((-β : ℂ) • realDiag e)*U⁻¹ := by
    rw [inv,Matrix.mul_smul,Matrix.smul_mul]; exact congrArg _ spec
  rw [scaled,Matrix.exp_conj ℂ U _ unit,inv,right_norm (V := Uᴴ) (by simpa using u),
      left_norm u]
  rw [show (- (β:ℂ)) = ((-β : ℝ) : ℂ) by simp,exp_realDiag]
  apply diag_norm_le _ zero_le_one
  intro i
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (hd.eigenvalues_nonneg i)

/-- This exp estimate needs commutation as well as the energy order. -/
theorem inverse_time_of_deficit {G A : Mat n} (u : Gᴴ*G=1) (v : G*Gᴴ=1)
    (hd : (2 • A - pull G A).PosSemidef) (hc : Commute (pull G A) A) {β : ℝ} (hb : 0≤β) :
    ‖NormedSpace.exp ℂ ((β:ℂ) • A)*G*
      NormedSpace.exp ℂ (((-2*β : ℝ):ℂ) • A)‖ ≤ 1 := by
  let K := pull G A
  have inv : G⁻¹=Gᴴ := Matrix.inv_eq_left_inv u
  have unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse u)
  have scale : (β:ℂ) • K=G⁻¹*((β:ℂ) • A)*G := by
    rw [inv,Matrix.mul_smul,Matrix.smul_mul]; rfl
  have pass : NormedSpace.exp ℂ ((β:ℂ) • A)*G = G*NormedSpace.exp ℂ ((β:ℂ) • K) := by
    rw [scale,Matrix.exp_conj' ℂ G _ unit,inv,← Matrix.mul_assoc,← Matrix.mul_assoc,v,Matrix.one_mul]
  have c : Commute ((β:ℂ) • K) (((-2*β : ℝ):ℂ) • A) := (hc.smul_left _).smul_right _
  have rates : (β:ℂ) • K + (((-2*β : ℝ):ℂ) • A) = (-(β:ℂ)) • (2 • A-K) := by
    push_cast; rw [two_nsmul,smul_sub,smul_add]; module
  rw [pass,Matrix.mul_assoc,← Matrix.exp_add_of_commute ℂ _ _ c,rates]
  apply (Matrix.l2_opNorm_mul ..).trans
  simpa only [one_mul] using
    (mul_le_mul (norm_unitary_le u) (negative_exp_contraction hd hb) (norm_nonneg _) zero_le_one)

end
end MemoryProofs.CheckGate

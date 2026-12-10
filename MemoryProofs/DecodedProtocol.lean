import MemoryProofs.SwapTransport
import MemoryProofs.PurifiedCollar
namespace MemoryProofs.DecodedProtocol
open Matrix Finset MemoryProofs.CarrierSwap MemoryProofs.SwapTransport MemoryProofs.PurifiedCollar
open MemoryProofs.Thermal MemoryProofs.ReducedChannel MemoryProofs.OperationalLimit
open scoped Matrix.L2OpNorm BigOperators Kronecker ComplexConjugate
noncomputable section
variable {A L B : Type*} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

theorem contract_left (U : Mat A) (V : Matrix A L ℂ) (h : ‖U‖≤1) : ‖U*V‖≤‖V‖ :=
  (Matrix.l2_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) h)

/-- Restrict a left intertwining defect to the unsafe *input*. S and S' can
differ at the end of the pulse. -/
theorem safe_column (D S S' Q : Mat A) (C : Matrix A L ℂ)
    (s : ‖S‖≤1) (s' : ‖S'‖≤1) (safe : (D*S-S'*D)*(1-Q)=0) :
    ‖(D*S-S'*D)*C‖≤2*‖D‖*‖Q*C‖ := by
  have fac : D*S-S'*D=(D*S-S'*D)*Q := by
    rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at safe; exact safe
  have m : ‖D*S-S'*D‖≤2*‖D‖ := (norm_sub_le ..).trans
    ((add_le_add ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) s))
      ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) s'))).trans_eq (by ring))
  calc _ = ‖(D*S-S'*D)*(Q*C)‖ := congrArg norm (by rw [← Matrix.mul_assoc,← fac])
       _ ≤ _ := (Matrix.l2_opNorm_mul ..).trans (mul_le_mul_of_nonneg_right m (norm_nonneg _))

theorem pinned_commutator (D B' S Q : Mat A) (C : Matrix A L ℂ) (s : ‖S‖≤1)
    (safe : (D*S-S*D)*(1-Q)=0) (bath : Commute B' S) :
    ‖(D*B'*S-S*(D*B'))*C‖ ≤ 2*‖D‖*‖Q*(B'*C)‖ := by
  have eq : D*B'*S-S*(D*B')=(D*S-S*D)*B' := by
    rw [Matrix.sub_mul,Matrix.mul_assoc D B',bath.eq]; simp only [Matrix.mul_assoc]
  rw [eq,Matrix.mul_assoc]; exact safe_column D S S Q _ s s safe

/-- Sum the actual generators, including the terms multiplied by a bath
field. Drift commuting with the swap drops out identically. -/
theorem local_sum {J : Type*} [Fintype J] (drift S Q : Mat A) (D B' : J → Mat A) (C : Matrix A L ℂ)
    (s : ‖S‖≤1) (steady : Commute drift S)
    (safe : ∀ j, (D j*S-S*D j)*(1-Q)=0) (bath : ∀ j, Commute (B' j) S) :
    let H := drift+∑ j, D j*B' j
    ‖(S*H-H*S)*C‖ ≤ ∑ j, 2*‖D j‖*‖Q*(B' j*C)‖ := by
  dsimp only; rw [Matrix.sub_mul,norm_sub_rev,← Matrix.sub_mul]
  have eq : (drift+∑ j, D j*B' j)*S-S*(drift+∑ j, D j*B' j)=∑ j, (D j*B' j*S-S*(D j*B' j)) := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.sum_mul,Matrix.mul_sum,steady.eq,sum_sub_distrib]; abel
  rw [eq,Matrix.sum_mul]; exact (norm_sum_le ..).trans (sum_le_sum (fun j _ => pinned_commutator _ _ _ _ _ s (safe j) (bath j)))

/-- Four displacements through the first hold, the moving pulse, its endpoint
and the second hold, all evaluated on the unmodified carrier orbit. -/
theorem telescope (E D R W S T : Mat A) (C : Matrix A L ℂ) (e : ‖E‖≤1) (d : ‖D‖≤1) (r : ‖R‖≤1) :
    ‖(E*D*R*W*S-T*(E*D*R*W))*C‖ ≤
      ‖(W*S-S*W)*C‖+‖(R*S-S*R)*(W*C)‖+‖(D*S-T*D)*(R*(W*C))‖+‖(E*T-T*E)*(D*(R*(W*C)))‖ := by
  let a := (W*S-S*W)*C
  let b := (R*S-S*R)*(W*C)
  let c := (D*S-T*D)*(R*(W*C))
  let f := (E*T-T*E)*(D*(R*(W*C)))
  have eq : (E*D*R*W*S-T*(E*D*R*W))*C=E*(D*(R*a))+E*(D*b)+E*c+f := by
    simp only [a,b,c,f,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]; abel
  rw [eq]
  have h₁ := norm_add_le (E*(D*(R*a))) (E*(D*b))
  have h₂ := norm_add_le (E*(D*(R*a))+E*(D*b)) (E*c)
  have h₃ := norm_add_le (E*(D*(R*a))+E*(D*b)+E*c) f
  change _ ≤ ‖a‖+‖b‖+‖c‖+‖f‖
  linarith [contract_left E (D*(R*a)) e,contract_left D (R*a) d,contract_left R a r,
    contract_left E (D*b) e,contract_left D b d,contract_left E c e]

def output (V : Mat (L×B)) (ψ : L×B → ℂ) :=
  swap (L := L) (B := B)*lift L V*swap*prep L ψ

/-- The actual and ideal dilations share the same evolved carrier; the ideal
one traces to the target logical gate even for an entangled carrier. -/
theorem decoded (V : Mat (L×B)) (G : Mat L) (ψ : L×B → ℂ)
    (vn : gramUnit V) (g : gramUnit G) (gi : gramUnit Gᴴ) (hn : mass ψ=1) :
    diamond (reduced (output V ψ)-(fun i j a b => G a i*conj (G b j))) ≤
      2*‖(lift L V*swap-twist G*lift L V)*prep L ψ‖ := by
  let s := swap (L := L) (B := B)
  let z := twist (B := B) G
  let C := prep L ψ
  have sc : gramUnit s := swap_self
  have zc : gramUnit z := twist_unit G g gi
  have vc := lift_unit (L := L) V vn
  have cn : ‖C‖≤1 := by simpa [C,hn] using norm_prep (L := L) ψ
  have ideal := ideal_channel G gi (V *ᵥ ψ) ((mass_unit _ vn _).trans hn)
  rw [← lift_prep] at ideal
  rw [← ideal]
  apply (two_displacement _ _ ((contract_left _ _ (opnorm_of_gram _ (gram_mul (gram_mul sc vc) sc))).trans cn)
    ((contract_left _ _ (opnorm_of_gram _ (gram_mul sc zc))).trans ((contract_left _ _ (opnorm_of_gram _ vc)).trans cn))).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have eq : s*lift L V*s*C-s*z*(lift L V*C)=s*((lift L V*s-z*lift L V)*C) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  rw [eq]; exact contract_left s _ (opnorm_of_gram _ sc)

end
end MemoryProofs.DecodedProtocol

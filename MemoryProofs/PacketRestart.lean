import MemoryProofs.ReducedChannel
import MemoryProofs.CarrierSwap

namespace MemoryProofs.PacketRestart
open Matrix Finset MemoryProofs.Thermal MemoryProofs.CarrierSwap
open MemoryProofs.ReducedChannel MemoryProofs.OperationalLimit
open scoped BigOperators ComplexConjugate Matrix.L2OpNorm ComplexInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

private theorem gram_comp {A D J : Type*} [Fintype A] [Fintype D] [Fintype J]
    [DecidableEq D] [DecidableEq J] (U : Matrix A D ℂ) (V : Matrix D J ℂ)
    (hU : Uᴴ*U=1) (hV : Vᴴ*V=1) : (U*V)ᴴ*(U*V)=1 := by
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul,hV]

omit [DecidableEq B] in
/-- A normalized comparison carrier implements the logical gate after
discarding the entire gauge and all previously used packets. -/
theorem reduced_comparison (G : Mat L) (ψ : B → ℂ) (unit : mass ψ=1) :
    reduced (prep L ψ*G)=(fun i j a b => G a i*conj (G b j)) := by
  have col (a : L) (b : B) (i : L) : (prep L ψ*G) (a,b) i=ψ b*G a i := by
    simp [prep,Matrix.mul_apply,ite_mul]
  funext i j a c
  unfold reduced cross
  simp only [col,map_mul]
  calc
    _ = (∑ b, ψ b*conj (ψ b))*(G a i*conj (G c j)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      ring
    _ = _ := by
      simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,← Complex.ofReal_sum]
      change (mass ψ:ℂ) * _ = _
      rw [unit,Complex.ofReal_one,one_mul]

/-- Actual unitary steps act on the original dilation throughout.
The comparison column at each step may use a different carrier. -/
theorem telescope_restart
    (U : ℕ → Mat (L × B)) (init : Dilation L L B)
    (A : ℕ → Dilation L L B) (start : A 0=init)
    (cost : ℕ → ℝ) (D : ℕ)
    (contract : ∀ j<D, ‖U j‖≤1)
    (close : ∀ j<D, ‖U j*A j-A (j+1)‖≤cost j) :
    let run : ℕ → Dilation L L B := Nat.rec init (fun j v => U j*v)
    ‖run D-A D‖ ≤ ∑ j ∈ Finset.range D,cost j := by
  intro run
  have bound (n : ℕ) (hn : n≤D) : ‖run n-A n‖ ≤ ∑ j ∈ Finset.range n,cost j := by
    induction n with
    | zero => simp [run,start]
    | succ n ih =>
      have lt : n<D := Nat.lt_of_succ_le hn
      have eq : run (n+1)-A (n+1)=U n*(run n-A n)+(U n*A n-A (n+1)) := by
        change U n*run n-A (n+1)=_
        rw [Matrix.mul_sub]
        abel
      rw [eq,Finset.sum_range_succ]
      apply (norm_add_le ..).trans
      refine add_le_add ?_ (close n lt)
      have hh : 0 ≤ ‖run n-A n‖ := norm_nonneg (run n-A n)
      have ha : ‖U n*(run n-A n)‖ ≤ ‖U n‖*‖run n-A n‖ := Matrix.l2_opNorm_mul _ _
      exact ha.trans ((mul_le_of_le_one_left hh (contract n lt)).trans (ih (Nat.le_of_lt lt)))
  exact bound D le_rfl

/-- A per-round dilation estimate on the comparison carriers gives the
unhalved circuit diamond estimate. The physical dilation uses one
chronological sequence of joint unitaries. -/
theorem circuit_bound
    (U : ℕ → Mat (L × B)) (ψ : ℕ → B → ℂ) (G : ℕ → Mat L)
    (D : ℕ) (cost : ℕ → ℝ)
    (unit : ∀ j<D, (U j)ᴴ*U j=1) (m0 : mass (ψ 0)=1) (mD : mass (ψ D)=1)
    (g0 : (G 0)ᴴ*G 0=1) (gD : (G D)ᴴ*G D=1)
    (close : ∀ j<D, ‖U j*(prep L (ψ j)*G j)-prep L (ψ (j+1))*G (j+1)‖≤cost j) :
    let run : ℕ → Dilation L L B := Nat.rec (prep L (ψ 0)*G 0) (fun j v => U j*v)
    diamond (reduced (run D)-(fun i j a b => G D a i*conj (G D b j))) ≤
      2*(∑ j ∈ Finset.range D,cost j) := by
  intro run
  let A (j : ℕ) : Dilation L L B := prep L (ψ j)*G j
  have prepIso (j : ℕ) (h : mass (ψ j)=1) : (prep L (ψ j))ᴴ*prep L (ψ j)=1 := by
    rw [gram_prep,h,Complex.ofReal_one,one_smul]
  have runIso (j : ℕ) (hj : j≤D) : (run j)ᴴ*run j=1 := by
    induction j with
    | zero => exact gram_comp _ _ (prepIso 0 m0) g0
    | succ j ih =>
      have le : j<D := Nat.lt_of_succ_le hj
      exact gram_comp _ _ (unit j le) (ih (Nat.le_of_lt le))
  have ideal : (A D)ᴴ*A D=1 := gram_comp _ _ (prepIso D mD) gD
  have distance := telescope_restart U (A 0) A rfl cost D
    (fun j hj => opnorm_of_gram (U j) (unit j hj)) close
  rw [← reduced_comparison (G D) (ψ D) mD]
  exact (two_displacement (run D) (A D) (opnorm_of_gram _ (runIso D le_rfl))
    (opnorm_of_gram _ ideal)).trans (mul_le_mul_of_nonneg_left distance (by norm_num))

/-- A size-uniform column error gives the polynomial-depth circuit
scaling once the per-layer physical comparison has been proved. -/
theorem exponential_circuit_bound (U : ℕ → Mat (L × B))
    (ψ : ℕ → B → ℂ) (G : ℕ → Mat L) (D M : ℕ) (C c : ℝ)
    (unit : ∀ j<D, (U j)ᴴ*U j=1) (m0 : mass (ψ 0)=1) (mD : mass (ψ D)=1)
    (g0 : (G 0)ᴴ*G 0=1) (gD : (G D)ᴴ*G D=1)
    (close : ∀ j<D, ‖U j*(prep L (ψ j)*G j)-prep L (ψ (j+1))*G (j+1)‖≤
      (C/2)*Real.exp (-c*M)) :
    let run : ℕ → Dilation L L B := Nat.rec (prep L (ψ 0)*G 0) (fun j v => U j*v)
    diamond (reduced (run D)-(fun i j a b => G D a i*conj (G D b j))) ≤
      C*D*Real.exp (-c*M) := by
  dsimp only
  have h := circuit_bound U ψ G D (fun _ => (C/2)*Real.exp (-c*M)) unit m0 mD g0 gD close
  dsimp only at h
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

/-- Normalizing the projection onto the ideal logical target and safe
gauge costs at most the square root of twice its omitted mass. The
comparison is a vector in the same joint Hilbert space. -/
theorem normalized_projection_close {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y : V) (unit : ‖x‖=1) (ortho : ⟪x-y, y⟫=0)
    {η : ℝ} (ηpos : 0 ≤ η) (ηsmall : η<1) (weight : 1-η ≤ ‖y‖^2) :
    let z := ((‖y‖⁻¹ : ℝ):ℂ) • y
    ‖z‖=1 ∧ ‖x-z‖ ≤ Real.sqrt (2*η) := by
  intro z
  have nz : 0 < ‖y‖ := by
    by_contra! h
    have zero : ‖y‖=0 := le_antisymm h (norm_nonneg _)
    rw [zero] at weight
    linarith
  have hin : ⟪x, y⟫=⟪y, y⟫ := by
    rwa [inner_sub_left,sub_eq_zero] at ortho
  have ycap : ‖y‖ ≤ 1 := by
    have sq := norm_sub_sq (𝕜 := ℂ) x y
    rw [unit,hin,← norm_sq_eq_re_inner] at sq
    nlinarith [sq_nonneg ‖x-y‖,norm_nonneg y]
  have zunit : ‖z‖=1 := by
    dsimp only [z]
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr nz.le),inv_mul_cancel₀ nz.ne']
  have coord : ⟪x, z⟫.re=‖y‖ := by
    dsimp only [z]
    rw [inner_smul_right,hin,Complex.re_ofReal_mul]
    have realSelf : ⟪y, y⟫.re=‖y‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
    rw [realSelf,pow_two,← mul_assoc,inv_mul_cancel₀ nz.ne',one_mul]
  refine ⟨zunit,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (Real.sqrt_nonneg _)
  rw [norm_sub_sq (𝕜 := ℂ),unit,zunit,Real.sq_sqrt (by positivity : 0 ≤ 2*η)]
  change 1^2-2*⟪x, z⟫.re+1^2≤2*η
  rw [coord]
  have h := mul_le_of_le_one_right (norm_nonneg y) ycap
  simp only [← pow_two] at h
  linarith

end
end MemoryProofs.PacketRestart

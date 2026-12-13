import MemoryProofs.PacketTilt
import MemoryProofs.PacketClock

namespace MemoryProofs.PacketDefect
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.DrivenContour
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Conjugating a local term by an entire Hamiltonian layer charges the
commutator with that term, even if the layer has extensive norm. -/
theorem one_layer (H A : Mat I) (herm : Hᴴ=H) {t : ℝ} (ht : 0 ≤ t) :
    ‖evolution H t*A*(evolution H t)ᴴ-A‖ ≤ t*‖A*H-H*A‖ := by
  let P := SwapTransport.hold H herm
  let U := evolution H t
  have unit : U*Uᴴ=1 := evolution_unitary H herm t
  have step := P.move A (1:Mat I) ht (m := ‖A*H-H*A‖) (by
    intro s _
    simp only [Matrix.mul_one]
    refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (P.norm_u s)).trans_eq ?_)
    change ‖A*(Chip.negI • H)-(Chip.negI • H)*A‖=_
    rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,norm_smul]; simp [Chip.negI])
  have iden : U*A*Uᴴ-A=(U*A-A*U)*Uᴴ := by rw [Matrix.sub_mul,Matrix.mul_assoc A,unit,Matrix.mul_one]
  change ‖U*A*Uᴴ-A‖ ≤ _
  rw [iden,Sylvester.right_norm (V := Uᴴ) (by simpa using mul_eq_one_comm.mp unit)]
  simpa only [P,U,SwapTransport.hold,Matrix.mul_one,mul_comm t] using step

/-- Terms disjoint from the seed commute and drop out of the overlap sum. -/
theorem overlap {J : Type*} [Fintype J] (H : J → Mat I) (A : Mat I) (near : Finset J)
    (far : ∀ j ∉ near, Commute A (H j)) :
    ‖A*(∑ j, H j)-(∑ j, H j)*A‖ ≤ 2*(∑ j ∈ near, ‖H j‖)*‖A‖ := by
  classical
  rw [Matrix.mul_sum,Matrix.sum_mul,← sum_sub_distrib,
    ← sum_subset (subset_univ near) (fun j _ hj => sub_eq_zero.mpr (far j hj).eq)]
  refine (norm_sum_le ..).trans ?_
  calc _ ≤ ∑ j ∈ near, 2*‖H j‖*‖A‖ := by
         apply sum_le_sum; intro j _
         exact (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq (by ring))
       _ = _ := by rw [mul_sum,sum_mul]

/-- The list is in physical product order. Each needed commutator acts on the
original seed term. Unitary prefixes preserve its norm. -/
def layers (hs : List (Mat I)) (t : ℝ) := (hs.map (fun H => evolution H t)).prod

theorem layers_unit (hs : List (Mat I)) (hh : ∀ H ∈ hs, Hᴴ=H) (t : ℝ) :
    (layers hs t)ᴴ * layers hs t = 1 := by
  induction hs with
  | nil => simp [layers]
  | cons h hs ih =>
    have u := mul_eq_one_comm.mp (evolution_unitary h (hh h List.mem_cons_self) t)
    change (evolution h t*layers hs t)ᴴ*(evolution h t*layers hs t)=_
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (evolution h t)ᴴ,u,Matrix.one_mul]
    exact ih (fun k hk => hh k (List.mem_cons_of_mem _ hk))

theorem prefix_defect (hs : List (Mat I)) (A : Mat I) (hh : ∀ H ∈ hs, Hᴴ=H) {t : ℝ} (ht : 0 ≤ t) :
    ‖layers hs t*A*(layers hs t)ᴴ-A‖ ≤ t*(hs.map (fun H => ‖A*H-H*A‖)).sum := by
  induction hs with
  | nil => simp [layers]
  | cons h hs ih =>
    let U := evolution h t
    let V := layers hs t
    have u : Uᴴ*U=1 := mul_eq_one_comm.mp (evolution_unitary h (hh h List.mem_cons_self) t)
    have iden : (U*V)*A*(U*V)ᴴ-A= U*(V*A*Vᴴ-A)*Uᴴ+(U*A*Uᴴ-A) := by
      rw [Matrix.conjTranspose_mul]; noncomm_ring
    change ‖(U*V)*A*(U*V)ᴴ-A‖ ≤ _
    rw [iden]; refine (norm_add_le ..).trans ?_
    rw [Sylvester.right_norm (V := Uᴴ) (by simpa using u),Sylvester.left_norm u]
    exact (add_le_add (ih (fun k hk => hh k (List.mem_cons_of_mem _ hk)))
      (one_layer h A (hh h List.mem_cons_self) ht)).trans_eq (by simp [mul_add,add_comm])

/-- Instantaneous Hermitian generator of a partial product-formula step. -/
def dressed : List (Mat I) → ℝ → Mat I
  | [],_ => 0
  | h::hs,t => h + evolution h t * dressed hs t * (evolution h t)ᴴ

theorem layer_derivative (hs : List (Mat I)) (hh : ∀ H ∈ hs, Hᴴ=H) (t : ℝ) :
    HasDerivAt (layers hs) ((Chip.negI • dressed hs t)*layers hs t) t := by
  induction hs with
  | nil => simpa [layers,dressed] using hasDerivAt_const t (1:Mat I)
  | cons h hs ih =>
    let U := evolution h t
    have herm := hh h List.mem_cons_self
    have hu := mul_eq_one_comm.mp (evolution_unitary h herm t)
    have f := (SwapTransport.hold h herm).forward t
    change HasDerivAt (evolution h) ((Chip.negI • h)*U) t at f
    have g := ih (fun H hH => hh H (List.mem_cons_of_mem _ hH))
    change HasDerivAt (fun z => evolution h z * layers hs z)
      ((Chip.negI • (h+U*dressed hs t*Uᴴ))*(U*layers hs t)) t
    convert f.mul g using 1
    change _ = (Chip.negI • h)*U*layers hs t + U*((Chip.negI • dressed hs t)*layers hs t)
    have inv : Uᴴ*U=1 := hu
    simp only [smul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ U, inv,Matrix.one_mul]

/-- A uniform overlap budget for each preceding layer gives a local mesh
defect proportional to the partial step duration and number of layers. -/
theorem prefix_overlap {J : Type*} [Fintype J] [DecidableEq J] (H : J → Mat I) (blocks : List (Finset J))
    (A : Mat I) (near : Finset J) (far : ∀ j ∉ near, Commute A (H j))
    (herm : ∀ j, (H j)ᴴ=H j) {t g : ℝ} (ht : 0 ≤ t)
    (incident : ∀ b ∈ blocks, ∑ j ∈ b ∩ near, ‖H j‖ ≤ g) :
    let hs := blocks.map fun b => ∑ j ∈ b, H j
    ‖layers hs t*A*(layers hs t)ᴴ-A‖ ≤ 2*t*blocks.length*g*‖A‖ := by
  classical
  let hs := blocks.map fun b => ∑ j ∈ b, H j
  have herms : ∀ Q ∈ hs, Qᴴ=Q := by
    intro Q hQ; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hQ
    simp [Matrix.conjTranspose_sum,herm]
  have cap (b : Finset J) (hb : b ∈ blocks) : ‖A*(∑ j ∈ b,H j)-(∑ j ∈ b,H j)*A‖ ≤ 2*g*‖A‖ := by
    rw [Matrix.mul_sum,Matrix.sum_mul,← sum_sub_distrib,← sum_subset (inter_subset_left (s₂ := near))
      (fun j hj out => sub_eq_zero.mpr (far j (fun h => out (mem_inter.mpr ⟨hj,h⟩))).eq)]
    refine (norm_sum_le ..).trans ?_
    calc _ ≤ ∑ j ∈ b ∩ near, 2*‖H j‖*‖A‖ := by
            apply sum_le_sum; intro j _
            exact (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq (by ring))
         _ = 2*(∑ j ∈ b ∩ near, ‖H j‖)*‖A‖ := by rw [mul_sum,sum_mul]
         _ ≤ _ := by gcongr; exact incident b hb
  have sumcap (bs : List (Finset J)) (sub : ∀ b ∈ bs, b ∈ blocks) :
      ((bs.map (fun b => ∑ j ∈ b,H j)).map (fun h => ‖A*h-h*A‖)).sum ≤ bs.length*(2*g*‖A‖) := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [add_mul,one_mul,add_comm (_ * _)]
      exact add_le_add (cap b (sub _ List.mem_cons_self)) (ih (fun k hk => sub k (List.mem_cons_of_mem _ hk)))
  refine (prefix_defect hs A herms ht).trans ((mul_le_mul_of_nonneg_left (sumcap blocks (fun _ h => h)) ht).trans_eq ?_)
  ring

/-- The suffix transports the actual generator difference. Both evolutions
may have right derivatives at a mesh boundary. -/
theorem relative_generator (C U : ℝ → Mat I) (F H K : Mat I) (s : ℝ)
    (unitF : Fᴴ*F=1) (unitC : (C s)ᴴ*C s=1) (herm : Kᴴ=K)
    (phys : HasDerivWithinAt U ((Chip.negI • H)*U s) (Set.Ici s) s)
    (mesh : HasDerivWithinAt C ((Chip.negI • K)*C s) (Set.Ici s) s) :
    let S := F*(C s)ᴴ
    HasDerivWithinAt (fun t => F*(C t)ᴴ*U t)
      ((Chip.negI • (S*(H-K)*Sᴴ))*(F*(C s)ᴴ*U s)) (Set.Ici s) s := by
  have back := ContourIntegrals.adjoint.hasFDerivAt.comp_hasDerivWithinAt s mesh
  change HasDerivWithinAt (fun t => (C t)ᴴ) (((Chip.negI • K)*C s)ᴴ) (Set.Ici s) s at back
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,herm] at back
  have starI : star Chip.negI = -Chip.negI := by simp [Chip.negI,Complex.star_def]
  rw [starI,neg_smul,Matrix.mul_neg] at back
  have deriv := ((back.const_mul F).mul phys)
  dsimp only
  convert deriv using 1
  have cc := mul_eq_one_comm.mp unitC
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc Fᴴ F,unitF,Matrix.one_mul,← Matrix.mul_assoc (C s) (C s)ᴴ,cc,
    Matrix.sub_mul,Matrix.mul_sub,smul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.neg_mul,Matrix.mul_neg]
  abel

section Shells
variable {E : Type*} [NormedAddCommGroup E]

/-- Differences of nested truncations. The last truncation is exact on the
finite circuit cone. -/
def shell (P : ℕ → E) : ℕ → E
  | 0 => P 0
  | n+1 => P (n+1)-P n

theorem exact_shells (P : ℕ → E) (R : ℕ) : ∑ k ∈ range (R+1), shell P k = P R := by
  induction R with
  | zero => simp [shell]
  | succ k ih => rw [sum_range_succ,ih,shell]; abel

theorem shell_size (P : ℕ → E) (R : ℕ) {a H η : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (endNorm : ‖P R‖ ≤ a)
    (truncate : ∀ k ≤ R, ‖P k-P R‖ ≤ H*η^(k+1)*a) (k : ℕ) (hk : k ≤ R) :
    ‖shell P k‖ ≤ (1+2*H)*η^k*a := by
  cases k with
  | zero =>
    have h := norm_add_le (P 0-P R) (P R)
    rw [sub_add_cancel] at h
    simp only [shell,pow_zero,mul_one]
    have t := truncate 0 (Nat.zero_le _)
    simp only [zero_add,pow_one] at t
    nlinarith [mul_nonneg (mul_nonneg hH ha) (sub_nonneg.mpr hη1)]
  | succ n =>
    have h := norm_add_le (P (n+1)-P R) (P R-P n)
    rw [sub_add_sub_cancel,norm_sub_rev (P R) (P n)] at h
    have bound := h.trans (add_le_add (truncate _ hk) (truncate n (by omega)))
    change ‖P (n+1)-P n‖ ≤ _
    refine bound.trans ?_
    rw [pow_succ η (n+1)]
    have hp := pow_nonneg hη (n+1)
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hH hp) ha) (sub_nonneg.mpr hη1),
      mul_nonneg hp ha]

/-- The weighted sum is independent of the last radius R, although the
individual support bound at that radius may be mesh dependent. -/
theorem weighted_shells (P : ℕ → E) (R : ℕ) (s : ℕ → ℝ) {a H η B d : ℝ}
    (ha : 0 ≤ a) (hH : 0 ≤ H) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hB : 0 ≤ B) (hd : 0 ≤ d) (ratio : d*η < 1)
    (endNorm : ‖P R‖ ≤ a) (truncate : ∀ k ≤ R, ‖P k-P R‖ ≤ H*η^(k+1)*a)
    (volume : ∀ k ≤ R, s k ≤ B*d^k) :
    (∑ k ∈ range (R+1), s k * ‖shell P k‖) ≤ B*(1+2*H)*(1-d*η)⁻¹*a := by
  have geo := hasSum_geometric_of_lt_one (mul_nonneg hd hη) ratio
  calc _ ≤ ∑ k ∈ range (R+1), (B*(1+2*H)*a)*(d*η)^k := by
          apply sum_le_sum; intro k hk
          have kr := Nat.le_of_lt_succ (mem_range.mp hk)
          refine (mul_le_mul (volume k kr) (shell_size P R ha hH hη hη1 endNorm truncate k kr)
            (norm_nonneg _) (by positivity)).trans_eq ?_
          rw [mul_pow]; ring
       _ = (B*(1+2*H)*a)*∑ k ∈ range (R+1), (d*η)^k := (mul_sum ..).symm
       _ ≤ (B*(1+2*H)*a)*(1-d*η)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (geo.summable.sum_le_tsum _ (fun k _ => pow_nonneg (mul_nonneg hd hη) k)).trans_eq geo.tsum_eq
       _ = _ := by ring

theorem uniform_budget {J : Type*} [Fintype J] (P : J → ℕ → E) (R : ℕ) (s : J → ℕ → ℝ)
    (a : J → ℝ) {H η B d m : ℝ} (ha : ∀ j, 0 ≤ a j) (hH : 0 ≤ H) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hB : 0 ≤ B) (hd : 0 ≤ d) (ratio : d*η < 1)
    (endNorm : ∀ j, ‖P j R‖ ≤ a j)
    (truncate : ∀ j k, k ≤ R → ‖P j k-P j R‖ ≤ H*η^(k+1)*a j)
    (volume : ∀ j k, k ≤ R → s j k ≤ B*d^k) (raw : ∑ j, a j ≤ m) :
    (∑ j, ∑ k ∈ range (R+1), s j k*‖shell (P j) k‖) ≤ B*(1+2*H)*(1-d*η)⁻¹*m := by
  refine (sum_le_sum (fun j _ => weighted_shells (P j) R (s j) (ha j) hH hη hη1 hB hd ratio
    (endNorm j) (truncate j) (volume j))).trans ?_
  rw [← mul_sum]; exact mul_le_mul_of_nonneg_left raw (by have h := sub_pos.mpr ratio; positivity)

/-- Both estimates of (S15.2) for the very same finite decomposition.
The weighted sum is independent of R. The maximum support may grow as d^R. -/
theorem decomposition {J : Type*} [Fintype J] (P : J → ℕ → E) (R : ℕ) (s : J → ℕ → ℝ)
    (a : J → ℝ) {H η B d m : ℝ} (ha : ∀ j, 0 ≤ a j) (hH : 0 ≤ H) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hB : 0 ≤ B) (hd : 1 ≤ d) (ratio : d*η < 1)
    (endNorm : ∀ j, ‖P j R‖ ≤ a j)
    (truncate : ∀ j k, k ≤ R → ‖P j k-P j R‖ ≤ H*η^(k+1)*a j)
    (volume : ∀ j k, k ≤ R → s j k ≤ B*d^k) (raw : ∑ j, a j ≤ m) :
    (∑ z : J × Fin (R+1), shell (P z.1) z.2.val) = ∑ j, P j R ∧
    (∑ z : J × Fin (R+1), s z.1 z.2.val*‖shell (P z.1) z.2.val‖) ≤ B*(1+2*H)*(1-d*η)⁻¹*m ∧
    (∀ z : J × Fin (R+1), s z.1 z.2.val ≤ B*d^R) := by
  constructor
  · rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro j _
    simpa only [Fin.sum_univ_eq_sum_range] using (exact_shells (P j) R)
  constructor
  · rw [Fintype.sum_prod_type]
    have row (j : J) : (∑ k : Fin (R+1), s j k.val*‖shell (P j) k.val‖) =
        ∑ k ∈ range (R+1), s j k*‖shell (P j) k‖ :=
      Fin.sum_univ_eq_sum_range (fun k => s j k*‖shell (P j) k‖) _
    simp_rw [row]
    exact uniform_budget P R s a ha hH hη hη1 hB (zero_le_one.trans hd) ratio endNorm truncate volume raw
  · rintro ⟨j,k⟩
    exact (volume j k.val (Nat.le_of_lt_succ k.isLt)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (Nat.le_of_lt_succ k.isLt)) hB)

end Shells
end
end MemoryProofs.PacketDefect

import MemoryProofs.NativeStripSamples

namespace MemoryProofs.NativeStripSpin
open Matrix Finset MeasureTheory MemoryProofs.Thermal
open MemoryProofs.BranchExpansion MemoryProofs.OrderedIntegrals MemoryProofs.NativeStripSamples MemoryProofs.LabelledDyson
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem diagonal_heat (e : I → ℝ) (t : ℝ) :
    ForwardSamples.drift (Diagonal.realDiag e) t=SpinWords.heat e t := by
  unfold ForwardSamples.drift BranchExpansion.heat SpinWords.heat
  rw [show -(t:ℂ)=((-t:ℝ):ℂ) by simp,Diagonal.exp_realDiag]

private theorem rotate_letter (H A : Mat I) (t : ℝ) :
    WorkSamples.spinAt H A (-1) t=ForwardSamples.rotated H (-A) t := by
  simp [WorkSamples.spinAt,ForwardSamples.rotated,ForwardSamples.drift]

private theorem spinWord_eq {J : Type*} (H : Mat I) (L : J → Mat I)
    (w : History J) (a : Fin w.1 → ℝ) :
    spinWord H L w a=(List.ofFn (fun i => ForwardSamples.rotated H (-L (w.2 i)) (a i))).prod := by
  simp only [spinWord,NativeGaussianWork.timed,List.map_ofFn,rotate_letter,Function.comp_def]

/-- Chronological unrotated insertions and the last free gap, obtained
from the original antitone Dyson coordinates. -/
def gaps {J : Type*} (L : J → Mat I) : (n : ℕ) → (Fin n → J) → (Fin n → ℝ) → ℝ →
    List (ℝ × Mat I) × ℝ
  | 0,_,_,T => ([],T)
  | n+1,w,a,T =>
    let p := gaps L n (Fin.tail w) (Fin.tail a) (a 0)
    (p.1 ++ [(p.2,-L (w 0))],T-a 0)

theorem gap_data {J : Type*} (L : J → Mat I) :
    ∀ n (w : Fin n → J) (a : Fin n → ℝ) {T : ℝ}, 0 ≤ T → Ordered T a →
      let p := gaps L n w a T
      p.1.length=n ∧ 0 ≤ p.2 ∧ (p.1.map Prod.fst).sum+p.2=T ∧
      (∀ v ∈ p.1, 0 ≤ v.1 ∧ ∃ i, v.2 = -L (w i)) ∧
      (p.1.map (fun v => ‖v.2‖)).prod = ∏ i, ‖L (w i)‖
  | 0,w,a,T,hT,_ => by simp [gaps,hT]
  | n+1,w,a,T,_,ha => by
    have htail : Ordered (a 0) (Fin.tail a) :=
      ⟨fun _ _ h => ha.1 (Fin.succ_le_succ_iff.mpr h),
        fun i => ⟨(ha.2 i.succ).1,ha.1 (Fin.zero_le _)⟩⟩
    obtain ⟨len,last,total,mem,weight⟩ := gap_data L n (Fin.tail w) (Fin.tail a) (ha.2 0).1 htail
    dsimp only [gaps]
    refine ⟨by simp [len],sub_nonneg.mpr (ha.2 0).2,?_,?_,?_⟩
    · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      linarith
    · intro v hv
      rcases List.mem_append.mp hv with left|right
      · obtain ⟨pos,i,eq⟩ := mem v left
        exact ⟨pos,i.succ,eq⟩
      · simp only [List.mem_singleton] at right
        subst v
        exact ⟨last,0,rfl⟩
    · simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,norm_neg,weight,Fin.prod_univ_succ,Fin.tail,mul_comm,one_mul]

private theorem history_append (e : I → ℝ) (w z : List (ℝ × Mat I)) (X : Mat I) :
    SpinWords.history e (w++z) X=SpinWords.history e z (SpinWords.history e w X) := by
  induction w generalizing X with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨u,A⟩ := a
    exact ih _

/-- Return the actual short branch to the unrotated chronological form.
The last free gap and the position of the collar projector are exact. -/
theorem short_heat_gaps {J : Type*} (e : I → ℝ) (L : J → Mat I) (Q : Mat I) :
    ∀ n (w : Fin n → J) (a : Fin n → ℝ) (T : ℝ),
      let p := gaps L n w a T
      ForwardSamples.drift (Diagonal.realDiag e) T * spinWord (Diagonal.realDiag e) L ⟨n,w⟩ a * Q =
        SpinWords.heat e p.2 * SpinWords.history e p.1 Q
  | 0,w,a,T => by simp [gaps,spinWord_eq,diagonal_heat,SpinWords.history]
  | n+1,w,a,T => by
    let H := Diagonal.realDiag e
    let tail := gaps L n (Fin.tail w) (Fin.tail a) (a 0)
    have ih := short_heat_gaps e L Q n (Fin.tail w) (Fin.tail a) (a 0)
    rw [spinWord_eq] at ih
    rw [spinWord_eq,List.ofFn_succ,List.prod_cons]
    change (ForwardSamples.drift H T *
      (ForwardSamples.rotated H (-L (w 0)) (a 0) *
        (List.ofFn (fun i : Fin n => ForwardSamples.rotated H (-L (w i.succ)) (a i.succ))).prod))*Q =
        SpinWords.heat e (T-a 0)*SpinWords.history e (tail.1++[(tail.2,-L (w 0))]) Q
    let W := (List.ofFn (fun i : Fin n => ForwardSamples.rotated H (-L (w i.succ)) (a i.succ))).prod
    change ForwardSamples.drift H T*(ForwardSamples.rotated H (-L (w 0)) (a 0)*W)*Q = _
    have eq : ForwardSamples.drift H T*(ForwardSamples.rotated H (-L (w 0)) (a 0)*W)*Q =
        ForwardSamples.drift H (T-a 0)*(-L (w 0)*(ForwardSamples.drift H (a 0)*W*Q)) := by
      unfold ForwardSamples.rotated
      simp only [← Matrix.mul_assoc,ForwardSamples.drift_add,← sub_eq_add_neg]
    change ForwardSamples.drift H (a 0)*W*Q =
      SpinWords.heat e tail.2*SpinWords.history e tail.1 Q at ih
    rw [eq,ih,history_append,show ForwardSamples.drift H (T-a 0)=SpinWords.heat e (T-a 0) from diagonal_heat _ _]
    rfl

private theorem positive_history (e : I → ℝ) (he : ∀ i, 0 ≤ e i)
    (steps : List (ℝ × Mat I)) (positive : ∀ v ∈ steps, 0 ≤ v.1)
    (X : Mat I) :
    ‖SpinWords.history e steps X‖ ≤ (steps.map (fun v => ‖v.2‖)).prod*‖X‖ := by
  have bound (t : ℝ) (ht : 0 ≤ t) : ‖SpinWords.heat e t‖ ≤ 1 := by
    apply Diagonal.diag_norm_le _ zero_le_one
    intro i
    simp only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (he i)
  induction steps generalizing X with
  | nil => simp [SpinWords.history]
  | cons v vs ih =>
    have v₀ := positive v List.mem_cons_self
    have h := ih (fun l hl => positive l (List.mem_cons_of_mem _ hl)) (v.2*(SpinWords.heat e v.1*X))
    have hx := (norm_mul_le (SpinWords.heat e v.1) X).trans (mul_le_of_le_one_left (norm_nonneg _) (bound _ v₀))
    have ha := (norm_mul_le v.2 (SpinWords.heat e v.1*X)).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    have pos (l : List (ℝ × Mat I)) : 0 ≤ (l.map (fun x => ‖x.2‖)).prod := by
      induction l with
      | nil => simp
      | cons a as ih => exact mul_nonneg (norm_nonneg _) ih
    exact h.trans ((mul_le_mul_of_nonneg_left ha (pos vs)).trans_eq (by
      simp only [List.map_cons,List.prod_cons]; ring))

/-- The shifted spin trace for a short history with enough energy room.
The long spin Hamiltonian is allowed to be noncommuting. Its exact ground
energy enters once, over the long strip only. -/
theorem shifted_short_trace {A F : Type*} (e : I → ℝ) (H : Mat I) (hk : H.IsHermitian)
    (L : A ⊕ F → Mat I) (u : PhysicalMoments.Params) (w : ProtocolMoments.Strip A F)
    {groundEnergy : ℝ} (ground : ∀ i, groundEnergy ≤ hk.eigenvalues i) (groundUpper : groundEnergy ≤ u.M*u.ε)
    (qpos : 0 ≤ u.q) (gpos : 0 ≤ u.g) (field : ∀ j, ‖L (.inr j)‖ ≤ u.g)
    (loc : ∀ l, ContourSpinCost.Local e u.q (L l))
    (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (room : u.b*u.M/2 ≤ u.b*u.M-w.2.1*u.q)
    (a : Fin w.1.1 → ℝ) (b : Fin w.2.1 → ℝ) (ha : Ordered (u.β-u.T) a) (hb : Ordered u.T b) :
    let Q := Diagonal.realDiag fun i => if u.b*u.M ≤ e i then 1 else 0
    Real.exp (u.β*groundEnergy)*
      ‖(heat H (-(↑(u.β-u.T):ℂ))*spinWord H (fun j => L (.inr j)) w.1 a*
        (heat (Diagonal.realDiag e) (-(u.T:ℂ))*spinWord (Diagonal.realDiag e) L w.2 b)*Q).trace‖ ≤
      Fintype.card I*Real.exp (u.M*u.T*u.ε)*Real.exp (-u.M*(u.T*u.b/2))*
        u.g^w.1.1*(∏ i, ‖L (w.2.2 i)‖) := by
  dsimp only
  let Q := Diagonal.realDiag fun i => if u.b*u.M ≤ e i then 1 else 0
  let G := gaps L w.2.1 w.2.2 b u.T
  let rest := ForwardSamples.drift H (u.β-u.T)*spinWord H (fun j => L (.inr j)) w.1 a
  have gp := gap_data L w.2.1 w.2.2 b hT hb
  dsimp only at gp
  have localNeg (l : A ⊕ F) : ContourSpinCost.Local e u.q (-L l) := by
    obtain ⟨x,y,h,a,b,c⟩ := loc l
    exact ⟨x,y,h,a,b,c.neg_right⟩
  have allowed : ∀ v ∈ G.1, 0 ≤ v.1 ∧ ContourSpinCost.Local e u.q v.2 := by
    intro v hv
    obtain ⟨h,i,eq⟩ := gp.2.2.2.1 v hv
    exact ⟨h,eq ▸ localNeg (w.2.2 i)⟩
  have hroom : u.b*u.M/2 ≤ u.b*u.M-G.1.length*u.q := by rw [show G.1.length=w.2.1 from gp.1]; exact room
  have short := ContourSpinCost.pinned_short_trace e (u.b*u.M) u.q (u.b*u.M/2)
    G.2 qpos G.1 gp.2.1 allowed hroom rest
  have qeq : (Matrix.diagonal fun i => if u.b*u.M ≤ e i then (1:ℂ) else 0) = Q := by
    unfold Q Diagonal.realDiag
    apply congrArg Matrix.diagonal
    funext i
    by_cases h : u.b*u.M ≤ e i <;> simp [h]
  dsimp only at short
  rw [qeq,show (G.1.map Prod.fst).sum+G.2=u.T from gp.2.2.1,
    show (G.1.map (fun v => ‖v.2‖)).prod=∏ i, ‖L (w.2.2 i)‖ from gp.2.2.2.2] at short
  have e₁ := short_heat_gaps e L Q w.2.1 w.2.2 b u.T
  change _ at e₁
  have long : ‖rest‖ ≤ Real.exp (-(u.β-u.T)*groundEnergy)*u.g^w.1.1 := by
    unfold rest
    rw [spinWord_eq]
    simpa only [neg_neg,mul_neg,neg_mul] using ForwardSamples.spin_word H hk (δ := -groundEnergy)
      (fun i => by simpa using ground i) (fun j => -L (.inr j)) gpos
      (fun j => by simpa using field j) _ w.1.2 a _ (sub_nonneg.mpr hTβ) ha.1 ha.2
  change Real.exp (u.β*groundEnergy)*‖(rest*(ForwardSamples.drift (Diagonal.realDiag e) u.T*
      spinWord (Diagonal.realDiag e) L w.2 b)*Q).trace‖ ≤ _
  rw [Matrix.mul_assoc rest,e₁]
  refine (mul_le_mul_of_nonneg_left short (Real.exp_pos _).le).trans ?_
  have texp : Real.exp (u.T*groundEnergy) ≤ Real.exp (u.M*u.T*u.ε) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left groundUpper hT])
  calc
    _ ≤ Real.exp (u.β*groundEnergy) * (Fintype.card I*(Real.exp (-(u.β-u.T)*groundEnergy)*u.g^w.1.1)*
        Real.exp (-u.T*(u.b*u.M/2))*(∏ i, ‖L (w.2.2 i)‖)) := by gcongr
    _ = Fintype.card I*Real.exp (u.T*groundEnergy)*Real.exp (-u.M*(u.T*u.b/2))*u.g^w.1.1*
        (∏ i, ‖L (w.2.2 i)‖) := by
      rw [show -u.M*(u.T*u.b/2) = -u.T*(u.b*u.M/2) by ring,
        show u.T*groundEnergy=u.β*groundEnergy+ (-(u.β-u.T)*groundEnergy) by ring,Real.exp_add]; ring
    _ ≤ _ := by gcongr


/-- Without an energy-room condition the same shifted trace still pays
only the spin limit and letter sizes, with no short-branch penalty. -/
theorem shifted_unrestricted_trace {A F : Type*} (e : I → ℝ) (H : Mat I) (hk : H.IsHermitian)
    (L : A ⊕ F → Mat I) (u : PhysicalMoments.Params) (w : ProtocolMoments.Strip A F)
    {groundEnergy : ℝ} (ground : ∀ i, groundEnergy ≤ hk.eigenvalues i)
    (groundUpper : groundEnergy ≤ u.M*u.ε) (he : ∀ i, 0 ≤ e i)
    (gpos : 0 ≤ u.g) (field : ∀ j, ‖L (.inr j)‖ ≤ u.g)
    (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (a : Fin w.1.1 → ℝ) (b : Fin w.2.1 → ℝ) (ha : Ordered (u.β-u.T) a) (hb : Ordered u.T b) :
    let Q := Diagonal.realDiag fun i => if u.b*u.M ≤ e i then 1 else 0
    Real.exp (u.β*groundEnergy)*
      ‖(heat H (-(↑(u.β-u.T):ℂ))*spinWord H (fun j => L (.inr j)) w.1 a*
        (heat (Diagonal.realDiag e) (-(u.T:ℂ))*spinWord (Diagonal.realDiag e) L w.2 b)*Q).trace‖ ≤
      Fintype.card I*Real.exp (u.M*u.T*u.ε)*u.g^w.1.1*(∏ i, ‖L (w.2.2 i)‖) := by
  dsimp only
  let Q := Diagonal.realDiag fun i => if u.b*u.M ≤ e i then 1 else 0
  let G := gaps L w.2.1 w.2.2 b u.T
  let rest := ForwardSamples.drift H (u.β-u.T)*spinWord H (fun j => L (.inr j)) w.1 a
  have gp := gap_data L w.2.1 w.2.2 b hT hb
  dsimp only at gp
  have qnorm : ‖Q‖≤1 := by
    apply Diagonal.diag_norm_le _ zero_le_one
    intro i
    by_cases h : u.b*u.M ≤ e i <;> simp [h]
  have short := positive_history e he G.1 (fun v hv => (gp.2.2.2.1 v hv).1) Q
  rw [show (G.1.map (fun v => ‖v.2‖)).prod=∏ i, ‖L (w.2.2 i)‖ from gp.2.2.2.2] at short
  have last : ‖SpinWords.heat e G.2‖ ≤ 1 := by
    apply Diagonal.diag_norm_le _ zero_le_one
    intro i
    simp only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gp.2.1) (he i)
  have short' : ‖SpinWords.heat e G.2*SpinWords.history e G.1 Q‖ ≤ ∏ i, ‖L (w.2.2 i)‖ :=
    ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) last)).trans
      (short.trans (mul_le_of_le_one_right (prod_nonneg (fun i _ => norm_nonneg _)) qnorm))
  have long : ‖rest‖ ≤ Real.exp (-(u.β-u.T)*groundEnergy)*u.g^w.1.1 := by
    unfold rest
    rw [spinWord_eq]
    simpa only [neg_neg,mul_neg,neg_mul] using ForwardSamples.spin_word H hk (δ := -groundEnergy)
      (fun i => by simpa using ground i) (fun j => -L (.inr j)) gpos
      (fun j => by simpa using field j) _ w.1.2 a _ (sub_nonneg.mpr hTβ) ha.1 ha.2
  change Real.exp (u.β*groundEnergy)*‖(rest*(ForwardSamples.drift (Diagonal.realDiag e) u.T*
      spinWord (Diagonal.realDiag e) L w.2 b)*Q).trace‖ ≤ _
  rw [Matrix.mul_assoc rest,short_heat_gaps]
  have bp := (OrderedVolume.trace_bound _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le ..).trans (mul_le_mul long short' (norm_nonneg _) (by positivity))) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left bp (Real.exp_pos _).le).trans ?_
  have texp : Real.exp (u.T*groundEnergy) ≤ Real.exp (u.M*u.T*u.ε) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left groundUpper hT])
  calc
    _ = Fintype.card I*Real.exp (u.T*groundEnergy)*u.g^w.1.1*(∏ i, ‖L (w.2.2 i)‖) := by
      rw [show u.T*groundEnergy=u.β*groundEnergy+ (-(u.β-u.T)*groundEnergy) by ring,Real.exp_add]
      ring
    _ ≤ _ := by gcongr

open scoped ComplexOrder in
theorem lowest_eigenvalue_le_row (H : Mat I) (hH : H.IsHermitian) (a : I) {en : ℝ}
    (floor : ∀ i, en ≤ hH.eigenvalues i) : en ≤ (H a a).re := by
  let V : Mat I := hH.eigenvectorUnitary
  have unit : V*Vᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  let D := Diagonal.realDiag (fun i => hH.eigenvalues i-en)
  have hd : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i => by
    change (0:ℂ) ≤ ((hH.eigenvalues i-en:ℝ):ℂ)
    exact_mod_cast sub_nonneg.mpr (floor i))
  have eq : V*D*Vᴴ=H-(en:ℂ) • 1 := by
    have m : D=Diagonal.realDiag hH.eigenvalues-(en:ℂ) • (1:Mat I) := by
      ext i j
      by_cases e : i=j
      · subst j
        simp [D,Diagonal.realDiag]
      · simp [D,Diagonal.realDiag,Matrix.diagonal_apply,Matrix.one_apply,e]
    have spec : H=V*Diagonal.realDiag hH.eigenvalues*Vᴴ := hH.spectral_theorem
    rw [m,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,unit,← spec]
  have ps := hd.mul_mul_conjTranspose_same V
  rw [eq] at ps
  have sign := ps.re_dotProduct_nonneg (Pi.single a (1:ℂ))
  classical
  simpa [Matrix.mulVec, dotProduct,Pi.single_apply,Matrix.one_apply,sub_nonneg] using sign


section Hardware
open MemoryProofs.PhysicalMoments MemoryProofs.PhysicalCNOT MemoryProofs.NativeCNOTWork
open MemoryProofs.ProtocolMoments MemoryProofs.DrivenContour.Chip
variable {A F C J : Type*} [Fintype A] [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C] [Fintype J]

omit [Fintype I] [DecidableEq C] in
private theorem diagonal_sum (e : C → I → ℝ) :
    (∑ c, Diagonal.realDiag (e c))=Diagonal.realDiag (∑ c, e c) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [Diagonal.realDiag,Matrix.sum_apply,Finset.sum_apply,Complex.ofReal_sum]
  · simp [Diagonal.realDiag,Matrix.diagonal_apply,Matrix.sum_apply,h]

omit [Fintype A] [Fintype F] [DecidableEq F] in
private theorem slot_product (w : History (A ⊕ F)) (r : A ⊕ F → Mat I) {ε g : ℝ}
    (d : ∀ a, ‖r (.inl a)‖ ≤ ε) (f : ∀ j, ‖r (.inr j)‖ ≤ g) :
    (∏ i, ‖r (w.2 i)‖) ≤ ε^(counts isField w).1*g^(counts isField w).2 := by
  let check := fun i => isField (w.2 i)=false
  let bound := fun i => if check i then ε else g
  have point (i : Fin w.1) : ‖r (w.2 i)‖ ≤ bound i := by
    unfold bound check
    cases h : w.2 i with
    | inl a => simpa [isField,h] using d a
    | inr j => simpa [isField,h] using f j
  apply (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => point i)).trans_eq
  rw [← prod_filter_mul_prod_filter_not univ check]
  have h₀ : (∏ i ∈ univ.filter check, bound i)=ε^(counts isField w).1 := by
    unfold counts
    change _ = ε^(univ.filter check).card
    rw [← Finset.prod_const]
    exact prod_congr rfl (fun i hi => if_pos (mem_filter.mp hi).2)
  have h₁ : (∏ i ∈ univ.filter (fun i => ¬check i), bound i)=g^(counts isField w).2 := by
    unfold counts check
    rw [← Finset.prod_const]
    apply prod_congr
    · ext i; simp only [mem_filter,mem_univ,true_and,Bool.not_eq_false]
    · intro i hi
      simp [bound,check,(mem_filter.mp hi).2]
  rw [h₀,h₁]

omit [Fintype F] [DecidableEq F] in
/-- The shifted trace estimate on the native CSS chip. The minimum spin
energy is bounded using an actual bare code vector. One-site geometry gives
the short-window penalty exactly on the low-history subset. -/
theorem hardware_shifted_spin (D : Hardware I A F C J) (u : Params)
    (a₀ aCode : Space I) (ground : ∀ i, D.spinHamiltonian_hermitian.eigenvalues a₀ ≤
      D.spinHamiltonian_hermitian.eigenvalues i) (code : (∑ c, D.e c aCode)=0)
    (siteCount : Fintype.card A=u.M) (size : u.M=2*Fintype.card I) (degree : u.q=D.q)
    (singleSite : ∀ l, (D.sitePatch l).card ≤ 1) (gp : 0 ≤ u.g)
    (disorder : ∀ a, ‖D.site (.inl a)‖ ≤ u.ε) (field : ∀ j, ‖D.site (.inr j)‖ ≤ u.g)
    (gamma : u.γ*u.q ≤ u.b/2) (hT : 0 ≤ u.T) (hTβ : u.T ≤ u.β)
    (w : Strip A F) (short : Bool) (low : short=true → w ∈ ProtocolMoments.low u)
    (a : Fin w.1.1 → ℝ) (b : Fin w.2.1 → ℝ) (ha : Ordered (u.β-u.T) a) (hb : Ordered u.T b) :
    let H₀ := ∑ c, Diagonal.realDiag (D.e c)
    let K := D.spinHamiltonian
    let Q := Diagonal.realDiag fun i => if u.b*u.M ≤ (∑ c, D.e c i) then 1 else 0
    let r := if short then Real.exp (-u.M*(u.T*u.b/2)) else 1
    Real.exp (u.β*D.spinHamiltonian_hermitian.eigenvalues a₀)*
      ‖(heat K (-(↑(u.β-u.T):ℂ))*spinWord K (fun j => D.bareSite (.inr j)) w.1 a*
        (heat H₀ (-(u.T:ℂ))*spinWord H₀ D.bareSite w.2 b)*Q).trace‖ ≤
      ((2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε)*r)*(u.ε^(stripDegree w).1*u.g^(stripDegree w).2) := by
  dsimp only
  let e := ∑ c, D.e c
  let K := D.spinHamiltonian
  let Om := D.cleanModel singleSite disorder field
  let Q := Diagonal.realDiag fun i => if u.b*u.M ≤ e i then 1 else 0
  have dsize : ∀ a, ‖D.bareSite (.inl a)‖ ≤ u.ε := Om.driftSize
  have fsize : ∀ j, ‖D.bareSite (.inr j)‖ ≤ u.g := Om.fieldSize
  have nonneg (i : Space I) : 0 ≤ e i := by
    simp only [e,Finset.sum_apply]
    exact sum_nonneg (fun c _ => D.checkLow c i)
  have qpos : 0 ≤ u.q := degree.symm ▸ Nat.cast_nonneg D.q
  have spec := lowest_eigenvalue_le_row K D.spinHamiltonian_hermitian aCode ground
  have zero : (∑ c, Diagonal.realDiag (D.e c)) aCode aCode=0 := by
    rw [diagonal_sum]
    simp only [Diagonal.realDiag,Matrix.diagonal_apply_eq,Finset.sum_apply,code,Complex.ofReal_zero]
  have hUpper := (spec.trans (WorkNormalization.code_diagonal _ (fun a : A => D.bareSite (.inl a))
    aCode zero dsize))
  rw [siteCount] at hUpper
  have off (l : A ⊕ F) : ContourSpinCost.Local e u.q (D.bareSite l) := by
    cases l with
    | inl a =>
      exact ContourSpinCost.local_of_checks D.e _ (Om.driftChecks a) D.checkLow D.checkHigh
        (Om.driftOff a) ((Om.driftWidth a).trans_eq degree.symm)
    | inr j =>
      exact ContourSpinCost.local_of_checks D.e _ (Om.fieldChecks j) D.checkLow D.checkHigh
        (Om.fieldOff j) ((Om.fieldWidth j).trans_eq degree.symm)
  have dim : (Fintype.card (Space I):ℝ)=(2:ℝ)^u.M := by
    rw [Hardware.spin_dimension,size,Nat.cast_pow,Nat.cast_ofNat]
  have weight := slot_product w.2 D.bareSite dsize fsize
  rw [diagonal_sum]
  have qe : (Diagonal.realDiag fun i => if u.b*u.M ≤ (∑ c, D.e c i) then 1 else 0)=Q := by
    unfold Q e
    simp only [Finset.sum_apply]
  rw [qe]
  cases short with
  | false =>
    have h := shifted_unrestricted_trace e K D.spinHamiltonian_hermitian D.bareSite u w
      ground hUpper nonneg gp fsize hT hTβ a b ha hb
    refine h.trans ?_
    rw [dim,stripDegree,if_neg Bool.false_ne_true,mul_one,pow_add]
    refine (mul_le_mul_of_nonneg_left weight (by positivity)).trans_eq ?_
    ring
  | true =>
    have ls : (w.2.1:ℝ) ≤ u.γ*u.M := low rfl
    have room : u.b*u.M/2 ≤ u.b*u.M-w.2.1*u.q := by
      have h := (mul_le_mul_of_nonneg_right ls qpos).trans
        (show u.γ*u.M*u.q ≤ (u.b/2)*u.M by
          nlinarith [mul_le_mul_of_nonneg_right gamma (Nat.cast_nonneg u.M : 0≤(u.M:ℝ))])
      linarith
    have h := shifted_short_trace e K D.spinHamiltonian_hermitian D.bareSite u w
      ground hUpper qpos gp fsize off hT hTβ room a b ha hb
    refine h.trans ?_
    rw [dim,stripDegree,if_pos rfl,pow_add]
    refine (mul_le_mul_of_nonneg_left weight (by positivity)).trans_eq ?_
    ring

end Hardware
end
end MemoryProofs.NativeStripSpin

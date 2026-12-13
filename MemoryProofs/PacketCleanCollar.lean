import MemoryProofs.PacketThermalReturn

namespace MemoryProofs.PacketCleanCollar
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketOrbitReturn
open MemoryProofs.ResonantPackets
open scoped BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

private theorem diag_nonneg {I : Type*} [Fintype I] [DecidableEq I] {A : Mat I}
    (h : A.PosSemidef) (i : I) : 0 ≤ (A i i).re := by
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using h.re_dotProduct_nonneg (Pi.single i 1)

private theorem of_band (ρ : Mat S) (pos : ρ.PosSemidef) (norm : ρ.trace.re=1)
    (P : Mat S) (herm : Pᴴ=P) (idem : P*P=P) (support : P*ρ=ρ) :
    (P-ρ).PosSemidef := by
  let h := pos.isHermitian
  let U : Mat S := h.eigenvectorUnitary
  let E := Diagonal.realDiag h.eigenvalues
  have iso : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2
  have total : (∑ i, h.eigenvalues i)=1 := (CodeWeights.spectrum_sum ρ h).symm.trans norm
  have cap (i : S) : h.eigenvalues i ≤ 1 :=
    (single_le_sum (f := h.eigenvalues) (fun j _ => pos.eigenvalues_nonneg j) (mem_univ i)).trans_eq total
  have diag : (Diagonal.realDiag (fun i => 1-h.eigenvalues i)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => by
      change (0:ℂ) ≤ ((1-h.eigenvalues i : ℝ):ℂ)
      exact_mod_cast sub_nonneg.mpr (cap i))
  have spec : ρ=U*E*Uᴴ := h.spectral_theorem
  have one : (1 : Mat S)=U*1*Uᴴ := by rw [Matrix.mul_one,mul_eq_one_comm.mp iso]
  have sub : (1-ρ).PosSemidef := by
    have eq : 1-E=Diagonal.realDiag (fun i => 1-h.eigenvalues i) := by
      unfold E Diagonal.realDiag
      simp only [Complex.ofReal_sub,Complex.ofReal_one,← Matrix.diagonal_sub,Matrix.diagonal_one]
    have decomp : 1-ρ=U*(1-E)*Uᴴ := by
      rw [Matrix.mul_sub,Matrix.sub_mul,← one,← spec]
    rw [decomp,eq]
    exact diag.mul_mul_conjTranspose_same U
  have right : ρ*P=ρ := by
    simpa only [Matrix.conjTranspose_mul,herm,show ρᴴ=ρ from pos.isHermitian] using
      congrArg Matrix.conjTranspose support
  have hp := sub.mul_mul_conjTranspose_same P
  rwa [herm,Matrix.mul_sub,Matrix.mul_one,support,Matrix.sub_mul,idem,right] at hp

omit [Fintype S] [DecidableEq S] in
private theorem packet_decomp (ρ : Mat S) (b : B → ℝ) (β : ℝ) :
    withPacket ρ b β=ρ ⊗ₖ Diagonal.realDiag (probability b β) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [withPacket,Matrix.kronecker_apply,Diagonal.realDiag,Matrix.diagonal_apply]

/-- An entrance-band density is dominated by a scaled Gibbs density
before and after every Gibbs-preserving unitary, with the bath kept. -/
theorem prefix_domination (e : S → ℝ) (b : B → ℝ) (β cut : ℝ) (hβ : 0 ≤ β)
    (ρ : Mat S) (pos : ρ.PosSemidef) (norm : ρ.trace.re=1)
    (band : (1-upperBand e cut)*ρ=ρ)
    (W : Mat (S × B)) (fixed : push W (jointGibbs e b β)=jointGibbs e b β) :
    let C := (∑ i, Real.exp (-β*e i))*Real.exp (β*cut)
    ((C:ℂ) • jointGibbs e b β-push W (withPacket ρ b β)).PosSemidef := by
  intro C
  let P := 1-upperBand e cut
  let G := Diagonal.realDiag (probability e β)
  have pDiag : P=Diagonal.realDiag (fun i => if e i ≤ cut then 1 else 0) := by
    ext i j
    by_cases h : i=j
    · subst j
      by_cases lo : e i ≤ cut
      · simp [P,upperBand,Diagonal.realDiag,lo,not_lt.mpr lo]
      · simp [P,upperBand,Diagonal.realDiag,lo,lt_of_not_ge lo]
    · simp [P,upperBand,Diagonal.realDiag,Matrix.one_apply,Matrix.diagonal_apply,h]
  have pHerm : Pᴴ=P := by rw [pDiag]; simp [Diagonal.realDiag,Matrix.diagonal_conjTranspose]
  have pIdem : P*P=P := by
    rw [pDiag]
    simp only [Diagonal.realDiag,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases lo : e i ≤ cut <;> simp [lo]
  have d0 (i : S) : (if e i≤cut then (1:ℝ) else 0) ≤ C*probability e β i := by
    have zi : 0 < ∑ j, Real.exp (-β*e j) :=
      lt_of_lt_of_le (Real.exp_pos _) (single_le_sum (fun _ _ => (Real.exp_pos _).le) (mem_univ i))
    have exactEntry : C*probability e β i=Real.exp (β*(cut-e i)) := by
      let Z := ∑ j, Real.exp (-β*e j)
      change Z*Real.exp (β*cut)*(Real.exp (-β*e i)/Z)=Real.exp (β*(cut-e i))
      rw [show β*(cut-e i)=β*cut+(-β*e i) by ring,Real.exp_add]
      calc
        _ = (Real.exp (β*cut)*Real.exp (-β*e i))*(Z/Z) := by ring
        _ = _ := by rw [div_self (show Z≠0 from zi.ne'),mul_one]
    rw [exactEntry]
    by_cases lo : e i≤cut
    · rw [if_pos lo]
      exact Real.one_le_exp (mul_nonneg hβ (sub_nonneg.mpr lo))
    · simp [lo,(Real.exp_pos _).le]
  have init : ((C:ℂ) • G-ρ).PosSemidef := by
    have diag : ((C:ℂ) • G-P).PosSemidef := by
      rw [pDiag]
      change ((C:ℂ) • Diagonal.realDiag (probability e β)-
          Diagonal.realDiag (fun i => if e i≤cut then 1 else 0)).PosSemidef
      have eq : (C:ℂ) • Diagonal.realDiag (probability e β)-
          Diagonal.realDiag (fun i => if e i≤cut then 1 else 0) =
          Diagonal.realDiag (fun i => C*probability e β i-if e i≤cut then 1 else 0) := by
        ext i j
        by_cases h : i=j <;> simp [Diagonal.realDiag,Matrix.diagonal_apply,h]
      rw [eq]
      apply Matrix.PosSemidef.diagonal
      intro i
      change (0:ℂ) ≤ ((C*probability e β i-(if e i≤cut then 1 else 0):ℝ):ℂ)
      exact_mod_cast sub_nonneg.mpr (d0 i)
    simpa only [sub_add_sub_cancel] using diag.add (of_band ρ pos norm P pHerm pIdem band)
  let Bath := Diagonal.realDiag (probability b β)
  have bPos : Bath.PosSemidef := Matrix.PosSemidef.diagonal (fun k => by
    change (0:ℂ) ≤ (probability b β k:ℂ)
    exact_mod_cast (show 0 ≤ probability b β k from
      div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)))
  have loaded : ((C:ℂ) • jointGibbs e b β-withPacket ρ b β).PosSemidef := by
    have hK : (((C:ℂ) • G-ρ) ⊗ₖ Bath).PosSemidef := by
      obtain ⟨U,hU⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp init
      obtain ⟨V,hV⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp bPos
      rw [hU,hV,Matrix.mul_kronecker_mul,← CarrierSwap.adj_tensor]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    rw [← withPacket_gibbs,packet_decomp,packet_decomp]
    convert hK using 1
    ext x y
    simp only [G,Bath,Matrix.kroneckerMap_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have pushed := loaded.mul_mul_conjTranspose_same W
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at pushed
  change ((C:ℂ) • push W (jointGibbs e b β)-push W (withPacket ρ b β)).PosSemidef at pushed
  rwa [fixed] at pushed

/-- A uniform clean-prefix estimate for the tilted chip energy. The
thermal penalty comes from the chip state count alone. -/
theorem prefix_moment [Nonempty B]
    (e : S → ℝ) (b : B → ℝ) (β cut level emax θ : ℝ)
    (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (bounded : ∀ i, e i≤emax)
    (ρ : Mat S) (pos : ρ.PosSemidef) (norm : ρ.trace.re=1)
    (band : (1-upperBand e cut)*ρ=ρ) (W : Mat (S × B))
    (unit : Wᴴ*W=1) (fixed : push W (jointGibbs e b β)=jointGibbs e b β) :
    Thermal.expect (push W (withPacket ρ b β))
        (Diagonal.realDiag fun i => Real.exp (θ*e i.1)) ≤
      Real.exp (θ*level)+Real.exp (θ*emax)*(Fintype.card S:ℝ)*Real.exp (-β*(level-cut)) := by
  let C := (∑ i, Real.exp (-β*e i))*Real.exp (β*cut)
  let σ := push W (withPacket ρ b β)
  let p (i : S × B) := (σ i i).re
  have posσ : σ.PosSemidef := by
    exact (PacketThermalReturn.thermal_state b β ρ pos norm).1.mul_mul_conjTranspose_same W
  have pmass : ∑ i, p i=1 := by
    have mass := (PacketThermalReturn.thermal_state b β ρ pos norm).2
    have ht : σ.trace.re=1 := by
      unfold σ push
      rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,unit,Matrix.one_mul,mass]
    simpa only [p,Matrix.trace,Matrix.diag,Complex.re_sum] using ht
  have point (i : S × B) (hi : level < e i.1) :
      p i ≤ Real.exp (-β*(level-cut))*probability b β i.2 := by
    have d := diag_nonneg (prefix_domination e b β cut hβ ρ pos norm band W fixed) i
    change 0 ≤ (((C:ℂ) • jointGibbs e b β-σ) i i).re at d
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,jointGibbs,Diagonal.realDiag,
      Matrix.diagonal_apply_eq,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re] at d
    have zin : 0 < ∑ j, Real.exp (-β*e j) :=
      lt_of_lt_of_le (Real.exp_pos _) (single_le_sum (fun _ _ => (Real.exp_pos _).le) (mem_univ i.1))
    have fact : C*probability e β i.1=Real.exp (β*(cut-e i.1)) := by
      let Z := ∑ j, Real.exp (-β*e j)
      change Z*Real.exp (β*cut)*(Real.exp (-β*e i.1)/Z)=Real.exp (β*(cut-e i.1))
      rw [show β*(cut-e i.1)=β*cut+(-β*e i.1) by ring,Real.exp_add]
      calc
        _ = (Real.exp (β*cut)*Real.exp (-β*e i.1))*(Z/Z) := by ring
        _ = _ := by rw [div_self (show Z≠0 from zin.ne'),mul_one]
    rw [← mul_assoc,fact] at d
    have prob : 0 ≤ probability b β i.2 := div_nonneg (Real.exp_pos _).le
      (sum_nonneg fun _ _ => (Real.exp_pos _).le)
    exact (sub_nonneg.mp d).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ (sub_nonneg.mpr hi.le)])) prob)
  have pBound (i : S × B) :
      p i*Real.exp (θ*e i.1) ≤ p i*Real.exp (θ*level)+
        Real.exp (θ*emax)*Real.exp (-β*(level-cut))*probability b β i.2 := by
    have np := diag_nonneg posσ i
    have nb : 0 ≤ probability b β i.2 := div_nonneg (Real.exp_pos _).le
      (sum_nonneg fun _ _ => (Real.exp_pos _).le)
    by_cases hi : e i.1 ≤ level
    · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hθ)) np).trans
        (le_add_of_nonneg_right (by positivity))
    · have expo := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (bounded i.1) hθ)
      calc
        _ ≤ (Real.exp (-β*(level-cut))*probability b β i.2)*Real.exp (θ*emax) :=
          mul_le_mul (point i (lt_of_not_ge hi)) expo (Real.exp_pos _).le (by positivity)
        _ ≤ _ := by
          rw [show Real.exp (-β*(level-cut))*probability b β i.2*Real.exp (θ*emax)=
            Real.exp (θ*emax)*Real.exp (-β*(level-cut))*probability b β i.2 by ring]
          exact le_add_of_nonneg_left (by exact mul_nonneg np (Real.exp_pos _).le)
  change Thermal.expect σ _ ≤ _
  unfold Thermal.expect
  simp only [Diagonal.realDiag,Matrix.mul_diagonal,Matrix.trace,Matrix.diag,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  calc
    _ ≤ ∑ i : S × B, (p i*Real.exp (θ*level)+
        Real.exp (θ*emax)*Real.exp (-β*(level-cut))*probability b β i.2) :=
      sum_le_sum (fun i _ => pBound i)
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,pmass,one_mul,Fintype.sum_prod_type]
      simp only [← mul_sum,probabilities_sum,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

end
end MemoryProofs.PacketCleanCollar

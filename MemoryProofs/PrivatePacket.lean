import MemoryProofs.PacketCharge

namespace MemoryProofs.PrivatePacket
open Matrix Finset MemoryProofs.Thermal MemoryProofs.ResonantPackets
open MemoryProofs.PacketExchangeSupport
open scoped BigOperators Kronecker Matrix.L2OpNorm ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

def spinEnergy (ω : ℝ) (b : Bool) : ℝ := if b then ω else 0

def energy (ω : J → ℝ) (x : J → Bool) : ℝ := ∑ j, spinEnergy (ω j) (x j)

def raising : Mat Bool := fun i j => if i=true ∧ j=false then 1 else 0

def flip : Mat Bool := fun i j => if i≠j then 1 else 0

theorem flip_adjoint : flipᴴ=flip := by
  ext i j
  cases i <;> cases j <;> simp [flip,Matrix.conjTranspose_apply]

private theorem local_entry (j : J) (R : Mat Bool) (x y : J → Bool) :
    ModeTensor.localOp j R x y = if ∀ k, k≠j → x k=y k then R (x j) (y j) else 0 := by
  classical
  unfold ModeTensor.localOp ModeTensor.tensor
  by_cases h : ∀ k, k≠j → x k=y k
  · rw [if_pos h]
    calc
      _ = (if j=j then R else (1:Mat Bool)) (x j) (y j) := by
        apply Finset.prod_eq_single j
        · intro k _ hkj
          simp [Ne.symm hkj,h k hkj,Matrix.one_apply]
        · simp
      _ = _ := by simp
  · rw [if_neg h]
    push_neg at h
    obtain ⟨k,hkj,diff⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Ne.symm hkj,Matrix.one_apply,diff])

private theorem energy_delta (ω : J → ℝ) (j : J) (x y : J → Bool)
    (h : ∀ k, k≠j → x k=y k) :
    energy ω x-energy ω y=spinEnergy (ω j) (x j)-spinEnergy (ω j) (y j) := by
  have eq : (∑ k ∈ (univ : Finset J).erase j, spinEnergy (ω k) (x k)) =
      ∑ k ∈ (univ : Finset J).erase j, spinEnergy (ω k) (y k) := by
    apply sum_congr rfl
    intro k hk
    rw [h k (mem_erase.mp hk).1]
  unfold energy
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ _ (mem_univ j),eq]
  ring

/-- The positive-frequency part of a private spin flip is exactly the
local raising matrix. All other spins are unchanged. -/
theorem positive_packet_slice (ω : J → ℝ) (j : J) (hω : 0 < ω j) :
    lowering (fun x => -energy ω x) (ω j) (ModeTensor.localOp j flip) =
      ModeTensor.localOp j raising := by
  classical
  ext x y
  simp only [lowering,neg_sub_neg,local_entry]
  by_cases h : ∀ k, k≠j → x k=y k
  · rw [energy_delta ω j x y h]
    have neg : -(ω j) ≠ ω j := by linarith
    cases a : x j <;> cases b : y j <;>
      simp [h,spinEnergy,a,b,flip,raising,hω.ne,hω.ne',neg]
  · simp [h]

/-- With zero energy gap the entire private flip lies in the zero slice. -/
theorem zero_packet_slice (ω : J → ℝ) (j : J) (hω : ω j=0) :
    lowering (fun x => -energy ω x) 0 (ModeTensor.localOp j flip) =
      ModeTensor.localOp j flip := by
  classical
  ext x y
  simp only [lowering,neg_sub_neg,local_entry]
  by_cases h : ∀ k, k≠j → x k=y k
  · rw [energy_delta ω j x y h]
    simp [h,spinEnergy,hω]
  · simp [h]

omit [Fintype S] [DecidableEq S] in
theorem zero_slice_adjoint (e : S → ℝ) (A : Mat S) (h : Aᴴ=A) :
    (lowering e 0 A)ᴴ=lowering e 0 A := by
  ext i j
  have entry := congrFun (congrFun h i) j
  simp only [Matrix.conjTranspose_apply, lowering, sub_eq_zero] at entry ⊢
  by_cases eq : e i=e j
  · simpa [eq] using entry
  · simp [eq,Ne.symm eq]

/-- The zero-gap exchange contains the same Hermitian summand twice.
Its prefactor is chosen to give exactly X divided by sqrt(2). -/
def couplingScale (ω : ℝ) : ℝ := if ω=0 then (2*Real.sqrt 2)⁻¹ else 1

def contact (e : S → ℝ) (ω : J → ℝ) (j : J) (A : Mat S) : Mat (S × (J → Bool)) :=
  (couplingScale (ω j):ℂ) • exchange e (energy ω) (ω j) A (ModeTensor.localOp j flip)

omit [Fintype S] [DecidableEq S] in
theorem positive_contact (e : S → ℝ) (ω : J → ℝ) (j : J) (A : Mat S) (hω : 0 < ω j) :
    contact e ω j A =
      lowering e (ω j) A ⊗ₖ ModeTensor.localOp j raising +
        (lowering e (ω j) A)ᴴ ⊗ₖ ModeTensor.localOp j raisingᴴ := by
  rw [contact,couplingScale,if_neg hω.ne',Complex.ofReal_one,one_smul,exchange,
    PacketCharge.transfer_slices,positive_packet_slice ω j hω,CarrierSwap.adj_tensor,ModeTensor.local_adjoint]

omit [Fintype S] [DecidableEq S] in
theorem zero_contact (e : S → ℝ) (ω : J → ℝ) (j : J) (A : Mat S) (hω : ω j=0) (herm : Aᴴ=A) :
    contact e ω j A = ((Real.sqrt 2:ℂ)⁻¹) •
      (lowering e 0 A ⊗ₖ ModeTensor.localOp j flip) := by
  rw [contact,exchange,PacketCharge.transfer_slices,hω,zero_packet_slice ω j hω,CarrierSwap.adj_tensor,
    zero_slice_adjoint e A herm,ModeTensor.local_adjoint,flip_adjoint,← two_smul ℂ,smul_smul]
  congr 1
  simp only [couplingScale,if_pos hω,if_pos rfl,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have nz : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : 0<(2:ℝ))).ne'
  field_simp

omit [Fintype S] [DecidableEq S] in
theorem contact_hermitian (e : S → ℝ) (ω : J → ℝ) (j : J) (A : Mat S) :
    (contact e ω j A)ᴴ=contact e ω j A := by
  simp [contact,exchange,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
    Complex.star_def,add_comm]

/-- Adding the concrete contacts preserves the joint chip-packet energy
for all inputs, including correlated inputs. -/
theorem contact_sum_conserves (e : S → ℝ) (ω : J → ℝ) (A : J → Mat S) :
    Commute (Diagonal.realDiag (bare e (energy ω))) (∑ j, contact e ω j (A j)) := by
  apply Commute.sum_right
  intro j _
  have h : Commute (Diagonal.realDiag (bare e (energy ω)))
      (exchange e (energy ω) (ω j) (A j) (ModeTensor.localOp j flip)) := by
    show _*_=_*_
    ext x y
    simp only [Diagonal.realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases eq : bare e (energy ω) x=bare e (energy ω) y
    · rw [eq,mul_comm]
    · rw [exchange_shell e (energy ω) _ _ _ x y eq, mul_zero, zero_mul]
  exact h.smul_right _

/-- Gibbs loading for the entire packet is the product of the private
spin occupations, even for distinct and zero gaps. -/
theorem packet_gibbs_product (ω : J → ℝ) (β : ℝ) (x : J → Bool) :
    probability (energy ω) β x =
      ∏ j, probability (spinEnergy (ω j)) β (x j) := by
  have factor (y : J → Bool) :
      Real.exp (-β*energy ω y)=∏ j, Real.exp (-β*spinEnergy (ω j) (y j)) := by
    rw [energy,Finset.mul_sum,Real.exp_sum]
  unfold probability
  rw [Finset.prod_div_distrib]
  simp_rw [factor]
  rw [Fintype.prod_sum]

/-- An initially excited packet enables the upward chip jump. The
ground-state packet weight enables the downward jump. -/
theorem gibbs_weights (ω β : ℝ) :
    probability (spinEnergy ω) β true = (1+Real.exp (β*ω))⁻¹ ∧
    probability (spinEnergy ω) β false = (1+Real.exp (-β*ω))⁻¹ := by
  have sum : (∑ b, Real.exp (-β*spinEnergy ω b))=1+Real.exp (-β*ω) := by
    rw [show (univ : Finset Bool)={false,true} by decide]
    simp [spinEnergy]
  constructor
  · rw [probability,spinEnergy,if_pos rfl,sum,neg_mul,Real.exp_neg]
    have ep := Real.exp_pos (β*ω)
    have hp : (1+Real.exp (β*ω)) ≠ 0 := by positivity
    have hn : (1+(Real.exp (β*ω))⁻¹) ≠ 0 := by positivity
    field_simp
    ring
  · rw [probability,sum]
    simp [spinEnergy,one_div]

theorem zero_gibbs_weight (β : ℝ) (x : Bool) : probability (spinEnergy 0) β x=1/2 := by
  cases x
  · simpa [one_div, show (1:ℝ)+1=2 by norm_num] using (gibbs_weights 0 β).2
  · simpa [one_div, show (1:ℝ)+1=2 by norm_num] using (gibbs_weights 0 β).1

/-- The concrete private contact has the joint sign symmetry, with the
same proof covering the normalized zero-gap term. -/
theorem contact_charge (e : S → ℝ) (ω : J → ℝ) (j : J) (C A : Mat S) (odd : J → Bool)
    (hc : Cᴴ=C) (ec : Commute C (Diagonal.realDiag e))
    (spin : C*A=(PacketCharge.contactSign odd j:ℂ) • (A*C)) :
    Commute (C ⊗ₖ Diagonal.realDiag (PacketCharge.packetSign odd)) (contact e ω j A) :=
  (PacketCharge.private_exchange_charge e (energy ω) (ω j) C A odd j flip hc ec spin
    (fun k => by simp [flip])).smul_right _

omit [Fintype S] [DecidableEq S] in
/-- Each nonzero matrix element flips exactly its own private packet
coordinate. Neither the resonance projector nor its adjoint changes
the spectator coordinates. -/
theorem contact_private_flip (e : S → ℝ) (ω : J → ℝ) (j : J) (A : Mat S)
    (x y : S × (J → Bool)) (nz : contact e ω j A x y ≠ 0) :
    x.2 j ≠ y.2 j ∧ ∀ k, k≠j → x.2 k=y.2 k := by
  have entry : ModeTensor.localOp j flip x.2 y.2 ≠ 0 := by
    intro h
    have adj := congrFun (congrFun (ModeTensor.local_adjoint j flip) x.2) y.2
    rw [flip_adjoint] at adj
    have h' : ModeTensor.localOp j flip y.2 x.2=0 := by
      simpa [Matrix.conjTranspose_apply,h] using adj
    apply nz
    simp [contact,exchange,transfer,Matrix.conjTranspose_apply,h,h']
  rw [local_entry] at entry
  split at entry
  · rename_i ok
    exact ⟨fun eq => entry (by simp [flip,eq]),ok⟩
  · exact (entry rfl).elim

section Quadratic
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The diagonal coefficient from two contacts in the second-order
Heisenberg expansion. -/
theorem diagonal_quadratic (D E : Mat I) (f : I → ℝ) (x : I) :
    let F := Diagonal.realDiag f
    (D*F*E-(1/2:ℂ) • (D*E*F+F*(D*E))) x x =
      ∑ y, D x y*E y x*((f y-f x:ℝ):ℂ) := by
  let F := Diagonal.realDiag f
  have right (M : Mat I) (y : I) : (M*F) x y=M x y*(f y:ℂ) := Matrix.mul_diagonal _ _ _ _
  have left (M : Mat I) : (F*M) x x=(f x:ℂ)*M x x := Matrix.diagonal_mul _ _ _ _
  change ((D*F*E)-(1/2:ℂ) • (D*E*F+F*(D*E))) x x = _
  have product (M N : Mat I) : (M*N) x x=∑ y, M x y*N y x := Matrix.mul_apply
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,right,left,
    product (D*F) E,product D E]
  simp only [right,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [Complex.ofReal_sub]
  ring

end Quadratic

/-- In the quadratic coefficient of the entire simultaneous collision
the different-private-spin contributions vanish entrywise on the
diagonal. This calculation does not separate the physical propagator. -/
theorem quadratic_contact_row (e : S → ℝ) (ω : J → ℝ) (A : J → Mat S)
    (f : S × (J → Bool) → ℝ) (x : S × (J → Bool)) :
    let K := ∑ j, contact e ω j (A j)
    let F := Diagonal.realDiag f
    (K*F*K-(1/2:ℂ) • (K*K*F+F*(K*K))) x x =
      ∑ j, ∑ y, (‖contact e ω j (A j) y x‖^2*(f y-f x):ℝ) := by
  dsimp only
  rw [diagonal_quadratic]
  let D := fun j => contact e ω j (A j)
  have same (i j : J) (y : S × (J → Bool)) :
      D i x y*D j y x = if i=j then D i x y*D i y x else 0 := by
    by_cases h : i=j
    · subst j
      rw [if_pos rfl]
    · rw [if_neg h]
      by_contra hn
      have left := (mul_ne_zero_iff.mp hn).1
      have right := (mul_ne_zero_iff.mp hn).2
      exact (contact_private_flip e ω i (A i) x y left).1
        ((contact_private_flip e ω j (A j) y x right).2 i h).symm
  have row (y : S × (J → Bool)) :
      (∑ i, D i) x y*(∑ j, D j) y x = ∑ j, D j x y*D j y x := by
    simp only [Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ i, if i=j then D i x y*D i y x else 0 := sum_congr rfl (fun i _ => same i j y)
      _ = _ := by simp
  change (∑ y, (∑ j, D j) x y*(∑ j, D j) y x*((f y-f x:ℝ):ℂ)) = _
  simp_rw [row,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro y _
  have h := congrFun (congrFun (contact_hermitian e ω j (A j)) x) y
  change conj (D j y x)=D j x y at h
  rw [← h,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]

/-- On a sharp joint input, the Gibbs-averaged quadratic coefficient is
the sum of the physical contact rates. The weights use the actual fresh
packet distribution and retain the normalization of zero-gap contacts. -/
theorem thermal_quadratic_row (e : S → ℝ) (ω : J → ℝ) (A : J → Mat S)
    (β : ℝ) (f : S → ℝ) (x : S) :
    let K := ∑ j, contact e ω j (A j)
    let F := Diagonal.realDiag (fun i : S × (J → Bool) => f i.1)
    let Q := K*F*K-(1/2:ℂ) • (K*K*F+F*(K*K))
    (PacketThermalReturn.thermalCompress (energy ω) β Q x x).re =
      ∑ p : J → Bool, (∏ j, probability (spinEnergy (ω j)) β (p j)) *
        ∑ j, ∑ y : S × (J → Bool), ‖contact e ω j (A j) y (x,p)‖^2*(f y.1-f x) := by
  simp only [PacketThermalReturn.thermalCompress,Complex.re_sum,Complex.re_ofReal_mul,
    quadratic_contact_row,Complex.ofReal_re,packet_gibbs_product]

def logistic (β d : ℝ) : ℝ := (1+Real.exp (β*d))⁻¹

theorem packet_marginal (ω : J → ℝ) (β : ℝ) (j : J) (u : Bool → ℝ) :
    (∑ p : J → Bool, (∏ k, probability (spinEnergy (ω k)) β (p k))*u (p j)) =
      ∑ b, probability (spinEnergy (ω j)) β b*u b := by
  let w (k : J) (b : Bool) := probability (spinEnergy (ω k)) β b
  let v (k : J) (b : Bool) := if k=j then u b else 1
  have split (p : J → Bool) : (∏ k, w k (p k))*u (p j) = ∏ k, w k (p k)*v k (p k) := by
    rw [prod_mul_distrib]
    congr 1
    symm
    calc
      _ = v j (p j) := prod_eq_single j (fun k _ h => by simp [v,h]) (by simp)
      _ = _ := by simp [v]
  change (∑ p : J → Bool, (∏ k, w k (p k))*u (p j)) = ∑ b, w j b*u b
  simp_rw [split]
  rw [← Fintype.prod_sum (fun k b => w k b*v k b)]
  calc
    _ = ∑ b, w j b*v j b := by
      apply Finset.prod_eq_single j
      · intro k _ ne
        simp only [v,if_neg ne,mul_one]
        exact probabilities_sum (spinEnergy (ω k)) β
      · simp
    _ = _ := by simp [v]

private def flipped (j : J) (p : J → Bool) : J → Bool :=
  Function.update p j (!p j)

omit [Fintype S] [DecidableEq S] in
private theorem packet_destination (e : S → ℝ) (ω : J → ℝ) (j : J)
    (A : Mat S) (x y : S) (p : J → Bool) :
    (∑ q : J → Bool, ‖contact e ω j A (y,q) (x,p)‖^2) =
      ‖contact e ω j A (y,flipped j p) (x,p)‖^2 := by
  apply Finset.sum_eq_single (flipped j p)
  · intro q _ ne
    have vanishes : contact e ω j A (y,q) (x,p)=0 := by
      by_contra nz
      obtain ⟨changed,rest⟩ := contact_private_flip e ω j A (y,q) (x,p) nz
      apply ne
      funext k
      by_cases h : k=j
      · subst k
        have eq : q j= !p j := by
          cases hq : q j <;> cases hp : p j <;> simp_all
        simpa [flipped] using eq
      · simpa [flipped,Function.update_of_ne h] using rest k h
    simp [vanishes]
  · simp

omit [Fintype S] [DecidableEq S] in
private theorem positive_flip_amplitude (e : S → ℝ) (ω : J → ℝ) (j : J)
    (A : Mat S) (hω : 0 < ω j) (x y : S) (p : J → Bool) :
    contact e ω j A (y,flipped j p) (x,p) =
      if p j then (lowering e (ω j) A)ᴴ y x else lowering e (ω j) A y x := by
  have off : ∀ k, k≠j → flipped j p k=p k := fun k ne => by simp [flipped,ne]
  rw [positive_contact e ω j A hω]
  simp only [Matrix.add_apply,Matrix.kronecker_apply]
  rw [local_entry j raising,if_pos off,local_entry j raisingᴴ,if_pos off]
  cases hp : p j <;> simp [flipped,hp,raising,Matrix.conjTranspose_apply]

omit [Fintype S] [DecidableEq S] in
private theorem zero_flip_amplitude (e : S → ℝ) (ω : J → ℝ) (j : J)
    (A : Mat S) (hω : ω j=0) (herm : Aᴴ=A) (x y : S) (p : J → Bool) :
    contact e ω j A (y,flipped j p) (x,p) = (Real.sqrt 2:ℂ)⁻¹ * lowering e 0 A y x := by
  have off : ∀ k, k≠j → flipped j p k=p k := fun k ne => by simp [flipped,ne]
  rw [zero_contact e ω j A hω herm]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply]
  rw [local_entry j flip,if_pos off]
  cases hp : p j <;> simp [flipped,hp,flip]

omit [Fintype S] [DecidableEq S] in
/-- Summing all private packet output states and Gibbs occupations gives
the exact rate for a pair of chip states. For zero gap the two equally
weighted occupations combine with the squared one-over-root-two factor. -/
theorem logistic_contact_rate (e : S → ℝ) (ω : J → ℝ) (j : J)
    (A : Mat S) (herm : Aᴴ=A) (gap : 0 ≤ ω j) (β : ℝ) (x y : S) :
    (∑ p : J → Bool, (∏ k, probability (spinEnergy (ω k)) β (p k)) *
      ∑ q : J → Bool, ‖contact e ω j A (y,q) (x,p)‖^2) =
      if |e y-e x|=ω j then logistic β (e y-e x)*‖A y x‖^2 else 0 := by
  simp_rw [packet_destination e ω j A x y]
  rcases gap.eq_or_lt with zero|pos
  · have hω : ω j=0 := zero.symm
    simp_rw [zero_flip_amplitude e ω j A hω herm x y]
    rw [packet_marginal ω β j (fun _ => ‖(Real.sqrt 2:ℂ)⁻¹*lowering e 0 A y x‖^2),
      ← sum_mul,probabilities_sum,hω,one_mul]
    have hnorm : ‖(Real.sqrt 2:ℂ)⁻¹‖^2=(1/2:ℝ) := by
      rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),inv_pow,
        Real.sq_sqrt (by norm_num),one_div]
    rw [norm_mul,mul_pow,hnorm]
    by_cases eq : e y=e x
    · simp [lowering,eq,logistic,one_div,show (1:ℝ)+1=2 by norm_num]
    · simp [lowering,sub_eq_zero,eq,Ne.symm eq]
  · simp_rw [positive_flip_amplitude e ω j A pos x y]
    rw [packet_marginal ω β j (fun b => ‖if b then (lowering e (ω j) A)ᴴ y x
      else lowering e (ω j) A y x‖^2),Fintype.univ_bool]
    have ha := congrFun (congrFun herm y) x
    have n : ‖A x y‖=‖A y x‖ := by
      rw [← ha,Matrix.conjTranspose_apply,norm_star]
    simp only [sum_insert (by decide : true ∉ ({false} : Finset Bool)),
      sum_singleton,if_true,if_false,Bool.false_eq_true,Matrix.conjTranspose_apply,norm_star,
      lowering,n,(gibbs_weights (ω j) β).1,(gibbs_weights (ω j) β).2]
    by_cases up : e y-e x=ω j
    · have notDown : e x-e y≠ω j := by linarith
      have absUp : |e y-e x|=ω j := by rw [up,abs_of_pos pos]
      simp [up,notDown,absUp,logistic,pos.le,n,(gibbs_weights (ω j) β).1]
    · by_cases down : e x-e y=ω j
      · have eq : e y-e x= -ω j := by linarith
        have absDown : |e y-e x|=ω j := by rw [eq,abs_neg,abs_of_pos pos]
        have neg : -ω j ≠ ω j := by linarith
        simp [up,down,eq,absDown,logistic,pos.le,neg,(gibbs_weights (ω j) β).2]
      · have no : |e y-e x|≠ω j := by
          intro h
          rcases le_total 0 (e y-e x) with nn|np
          · exact up ((abs_of_nonneg nn).symm.trans h)
          · rw [abs_of_nonpos np] at h
            exact down (by linarith)
        simp [up,down,no]

/-- The linear Heisenberg coefficient vanishes after Gibbs compression:
every contact flips a private bit, and the packet Gibbs state is diagonal. -/
theorem thermal_linear_zero (e : S → ℝ) (ω : J → ℝ) (A : J → Mat S)
    (β : ℝ) (f : S → ℝ) :
    let K := ∑ j, contact e ω j (A j)
    let F := Diagonal.realDiag (fun i : S × (J → Bool) => f i.1)
    PacketThermalReturn.thermalCompress (energy ω) β (K*F-F*K)=0 := by
  dsimp only
  ext x y
  simp only [PacketThermalReturn.thermalCompress,Matrix.zero_apply,Matrix.sub_apply,
    Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.sum_apply]
  apply sum_eq_zero
  intro p _
  have zero (j : J) : contact e ω j (A j) (x,p) (y,p)=0 := by
    by_contra nonzero
    exact (contact_private_flip e ω j (A j) (x,p) (y,p) nonzero).1 rfl
  simp [zero]

/-- Gibbs compression of the physical quadratic Heisenberg coefficient
gives the finite clock with the actual per-label frequency selection. -/
theorem thermal_clock_coefficient (e : S → ℝ) (ω : J → ℝ) (A : J → Mat S)
    (herm : ∀ j, (A j)ᴴ=A j) (gaps : ∀ j, 0 ≤ ω j)
    (β : ℝ) (f : S → ℝ) (x : S) :
    let K := ∑ j, contact e ω j (A j)
    let F := Diagonal.realDiag (fun i : S × (J → Bool) => f i.1)
    let Q := K*F*K-(1/2:ℂ) • (K*K*F+F*(K*K))
    (PacketThermalReturn.thermalCompress (energy ω) β Q x x).re =
      ∑ j, ∑ y : S, (if |e y-e x|=ω j then logistic β (e y-e x)*‖A j y x‖^2 else 0)*(f y-f x) := by
  dsimp only
  rw [thermal_quadratic_row e ω A β f x]
  let weight (p : J → Bool) := ∏ j, probability (spinEnergy (ω j)) β (p j)
  let amp (j : J) (y : S) (p q : J → Bool) := ‖contact e ω j (A j) (y,q) (x,p)‖^2
  calc
    _ = ∑ j, ∑ y : S, (∑ p : J → Bool, weight p*∑ q : J → Bool, amp j y p q)*(f y-f x) := by
      simp only [weight,amp,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro y _
      rw [show (∑ p : J → Bool, weight p*∑ q : J → Bool, amp j y p q) =
        if |e y-e x|=ω j then logistic β (e y-e x)*‖A j y x‖^2 else 0 from
          logistic_contact_rate e ω j (A j) (herm j) (gaps j) β x y]

/-- A signed Pauli permutation contributes exactly one logistic jump for
each seed. The frequency list contains that gap once for each source. -/
theorem sharp_syndrome_clock {P : Type*} [Fintype P] [DecidableEq P]
    (e : S → ℝ) (ω : J → ℝ) (owner : J → P) (A : P → Mat S) (dest : P → S → S)
    (herm : ∀ p, (A p)ᴴ=A p) (gaps : ∀ j, 0 ≤ ω j)
    (seed : ∀ p x y, ‖A p y x‖^2 = if y=dest p x then 1 else 0)
    (present : ∀ p x, ∃! j, owner j=p ∧ |e (dest p x)-e x|=ω j)
    (β : ℝ) (f : S → ℝ) (x : S) :
    let K := ∑ j, contact e ω j (A (owner j))
    let F := Diagonal.realDiag (fun i : S × (J → Bool) => f i.1)
    let Q := K*F*K-(1/2:ℂ) • (K*K*F+F*(K*K))
    (PacketThermalReturn.thermalCompress (energy ω) β Q x x).re =
      ∑ p, logistic β (e (dest p x)-e x)*(f (dest p x)-f x) := by
  dsimp only
  rw [thermal_clock_coefficient e ω (fun j => A (owner j)) (fun j => herm (owner j)) gaps β f x]
  let q (p : P) := |e (dest p x)-e x|
  let L (p : P) := logistic β (e (dest p x)-e x)*(f (dest p x)-f x)
  have each (j : J) :
      (∑ y : S, (if |e y-e x|=ω j then logistic β (e y-e x)*‖A (owner j) y x‖^2 else 0)*
        (f y-f x)) = if q (owner j)=ω j then L (owner j) else 0 := by
    apply (Finset.sum_eq_single (dest (owner j) x) ?_ (by simp)).trans
    · by_cases h : q (owner j)=ω j <;> simp [q,L,seed] at h ⊢
    · intro y _ hy
      simp [seed,hy]
  change (∑ j, ∑ y : S, (if |e y-e x|=ω j then logistic β (e y-e x)*‖A (owner j) y x‖^2 else 0)*
    (f y-f x)) = ∑ p, L p
  simp_rw [each]
  calc
    _ = ∑ j, ∑ p, if owner j=p ∧ q p=ω j then L p else 0 := by
      apply sum_congr rfl
      intro j _
      symm
      simp only [ite_and,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    _ = ∑ p, L p := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro p _
      obtain ⟨j,hj,unique⟩ := present p x
      rw [Finset.sum_eq_single j]
      · simp [q,hj.1,hj.2]
      · intro k _ ne
        exact if_neg (fun hk => ne (unique k hk))
      · simp

end
end MemoryProofs.PrivatePacket

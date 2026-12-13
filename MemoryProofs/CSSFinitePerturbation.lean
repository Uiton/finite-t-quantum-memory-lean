import Mathlib.Tactic
import Mathlib.Algebra.GeomSum
import Mathlib.Data.Matrix.CharP

namespace MemoryProofs.CSSFinitePerturbation

open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {R : Type*} [Ring R] [CharP R 2]

private theorem add_twice (a : R) : a+a=0 := by
  rw [← two_mul,show (2:R)=0 from CharP.cast_eq_zero R 2,zero_mul]

private theorem same_neg (a : R) : -a=a := neg_eq_of_add_eq_zero_right (add_twice a)

/-- Finite form of the inverse in the characteristic-two perturbation
lemma. For the four-dimensional flag complex five terms suffice when
the fifth power of the degree-shifting operator vanishes. -/
theorem finite_inverse (a : R) (n : ℕ) (nil : a^n=0) :
    let S := ∑ j ∈ range n, a^j
    (1+a)*S=1 ∧ S*(1+a)=1 := by
  intro S
  have lhs : (a-1)*S=1 := by
    have q := mul_geom_sum a n
    rw [nil,zero_sub,same_neg] at q
    exact q
  have rhs : S*(a-1)=1 := by
    have q := geom_sum_mul a n
    rw [nil,zero_sub,same_neg] at q
    exact q
  rw [sub_eq_add_neg,same_neg,add_comm] at lhs rhs
  exact ⟨lhs,rhs⟩

/-- The projected characteristic-two form of GJ v2 Lemma 9.4.
The projection J is the original inclusion followed by retraction in
the ambient complex. The new projection and homotopy are finite sums. -/
theorem perturb_contraction (d₀ δ h J : R) (n : ℕ)
    (d2 : d₀*d₀=0) (r2 : δ*δ=0) (dr : d₀*δ=δ*d₀)
    (side : h*J=0) (preserve : δ*J=J*(δ*J))
    (contract : d₀*h+h*d₀=1+J) (nil : (δ*h)^n=0) :
    let D := d₀+δ
    let S := ∑ j ∈ range n, (δ*h)^j
    let H := h*S
    D*D=0 ∧ S*J=J ∧ D*H+H*D=1+J*S ∧ Commute D (J*S) := by
  intro D S H
  let q := δ*h
  have inv := finite_inverse q n nil
  have LS : (1+q)*S=1 := inv.1
  have RS : S*(1+q)=1 := inv.2
  have pJ : (1+q)*J=J := by
    unfold q
    rw [add_mul,one_mul,mul_assoc,side,mul_zero,add_zero]
  have pδ : δ*(1+q)=δ := by
    unfold q
    rw [mul_add,mul_one,← mul_assoc,r2,zero_mul,add_zero]
  have sj : S*J=J := by
    calc
      _=S*((1+q)*J) := by rw [pJ]
      _=J := by rw [← mul_assoc,RS,one_mul]
  have sd : δ*S=δ := by
    calc
      _=(δ*(1+q))*S := by rw [pδ]
      _=δ := by rw [mul_assoc,LS,mul_one]
  have square : D*D=0 := by
    change (d₀+δ)*(d₀+δ)=0
    rw [add_mul,mul_add,mul_add,d2,r2,zero_add,add_zero,dr,add_twice]
  have middle : (1+q)*d₀+d₀*(1+q)=δ*(1+J) := by
    rw [← contract]
    unfold q
    rw [add_mul,mul_add,mul_add,mul_assoc δ h d₀,← mul_assoc d₀ δ h,dr,mul_assoc δ d₀ h]
    rw [one_mul,mul_one]
    rw [show d₀+δ*(h*d₀)+(d₀+δ*(d₀*h))=(d₀+d₀)+(δ*(d₀*h)+δ*(h*d₀)) by abel]
    rw [add_twice,zero_add]
  have push : d₀*S+S*d₀=S*(δ*(1+J))*S := by
    rw [← middle,mul_add,add_mul]
    simp only [mul_assoc]
    rw [← mul_assoc S (1+q),RS,one_mul,← mul_assoc d₀ (1+q),mul_assoc d₀ (1+q),LS,mul_one]
  have vanishing : h*(d₀*S+S*d₀+S*δ)=0 := by
    rw [push,mul_add δ,mul_one,mul_add S,add_mul (S*δ)]
    have one : (S*δ)*S=S*δ := by rw [mul_assoc,sd]
    have zero : h*((S*(δ*J))*S)=0 := by
      rw [preserve,← mul_assoc S J,sj]
      simp only [← mul_assoc,side,zero_mul]
    rw [one,add_right_comm,add_twice,zero_add,zero]
  have retract : D*H+H*D=1+J*S := by
    have eq : D*H+H*D=
        ((d₀*h+h*d₀)+q)*S+h*(d₀*S+S*d₀+S*δ) := by
      change (d₀+δ)*(h*S)+(h*S)*(d₀+δ)=_
      unfold q
      have cancel := add_twice (h*d₀*S)
      calc
        _=(((d₀*h+h*d₀)+δ*h)*S+h*(d₀*S+S*d₀+S*δ))-(h*d₀*S+h*d₀*S) := by noncomm_ring
        _=_ := by rw [cancel,sub_zero]
    rw [eq,contract,vanishing,add_zero]
    calc
      _=((1+q)+J)*S := by rw [add_right_comm]
      _=_ := by rw [add_mul,LS]
  have comm : Commute D (D*H+H*D) := by
    change D*(D*H+H*D)=(D*H+H*D)*D
    simp only [mul_add D, add_mul (D*H) (H*D), ← mul_assoc D D H,
      mul_assoc H D D,square,zero_mul,mul_zero,zero_add,add_zero,mul_assoc]
  rw [retract] at comm
  have final : Commute D (J*S) := by
    change D*(1+J*S)=(1+J*S)*D at comm
    simp only [mul_add D 1,add_mul 1 (J*S),mul_one,one_mul] at comm
    exact add_left_cancel comm
  exact ⟨square,sj,retract,final⟩

section MatrixMaps
open Matrix
variable {K A B : Type*} [Ring K] [CharP K 2] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Nonempty A]

omit [CharP K 2] [Nonempty A] in
/-- Strict lowering in a bounded grading gives the nilpotence needed for
the finite perturbation sum. -/
theorem nilpotent_by_grading (q : Matrix A A K) (rank : A → ℕ)
    (lower : ∀ i j, q i j≠0 → rank i<rank j) (n : ℕ) (rankBound : ∀ i, rank i<n) :
    q^n=0 := by
  have support (k : ℕ) (i j : A) (gap : rank j<rank i+k) : (q^k) i j=0 := by
    induction k generalizing i j with
    | zero =>
      rw [pow_zero,Matrix.one_apply_ne]
      exact fun e => by simp [e] at gap
    | succ k ih =>
      rw [pow_succ,Matrix.mul_apply]
      apply sum_eq_zero
      intro v _
      by_cases z : q v j=0
      · rw [z,mul_zero]
      · have r := lower v j z
        rw [ih i v (by omega),zero_mul]
  ext i j
  exact support n i j (by have hj := rankBound j; omega)

omit [DecidableEq A] [CharP K 2] [Nonempty A] in
private theorem left_cancel_inc (inc : Matrix A B K) (proj : Matrix B A K)
    (retr : proj*inc=1) {X Y : Matrix B A K} (eq : inc*X=inc*Y) : X=Y := by
  have h := congrArg (fun M : Matrix A A K => proj*M) eq
  simpa only [← Matrix.mul_assoc,retr,Matrix.one_mul] using h

/-- Rectangular inclusion and retraction version of the finite
perturbation lemma. The parameter n can be obtained directly from the
flag grading by nilpotent_by_grading. -/
theorem chain_maps_from_contraction (d₀ δ h : Matrix A A K)
    (inc : Matrix A B K) (proj : Matrix B A K) (b : Matrix B B K) (n : ℕ)
    (d2 : d₀*d₀=0) (r2 : δ*δ=0) (dr : d₀*δ=δ*d₀)
    (retr : proj*inc=1) (i0 : d₀*inc=0) (h0 : h*inc=0) (control : δ*inc=inc*b)
    (contract : d₀*h+h*d₀=1+inc*proj) (nil : (δ*h)^n=0) :
    let D := d₀+δ
    let S := ∑ j ∈ range n, (δ*h)^j
    let P := proj*S
    let H := h*S
    b*b=0 ∧ P*inc=1 ∧ D*inc=inc*b ∧ P*D=b*P ∧ D*H+H*D=1+inc*P := by
  intro D S P H
  let J := inc*proj
  have side : h*J=0 := by
    change h*(inc*proj)=0
    rw [← Matrix.mul_assoc,h0,Matrix.zero_mul]
  have preserve : δ*J=J*(δ*J) := by
    simp only [J,← Matrix.mul_assoc δ inc,control,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc proj inc,retr,Matrix.one_mul]
  obtain ⟨D2,_,eq,comm⟩ := perturb_contraction d₀ δ h J n d2 r2 dr side preserve contract nil
  change D*D=0 at D2
  change D*H+H*D=1+J*S at eq
  change D*(J*S)=(J*S)*D at comm
  have Dinc : D*inc=inc*b := by
    change (d₀+δ)*inc=_
    rw [Matrix.add_mul,i0,zero_add,control]
  have sinc : S*inc=inc := by
    have pInc : (1+δ*h)*inc=inc := by
      rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,h0,Matrix.mul_zero,add_zero]
    have RS : S*(1+δ*h)=1 := (finite_inverse (δ*h) n nil).2
    rw [← pInc,← Matrix.mul_assoc,RS,Matrix.one_mul,pInc]
  have Pi : P*inc=1 := by
    change (proj*S)*inc=1
    rw [Matrix.mul_assoc,sinc,retr]
  have Dh : D*H+H*D=1+inc*P := by simpa only [P,J,Matrix.mul_assoc] using eq
  have Pd : P*D=b*P := by
    apply left_cancel_inc inc proj retr
    calc
      _=(J*S)*D := by simp only [P,J,Matrix.mul_assoc]
      _=D*(J*S) := comm.symm
      _=_ := by
        change D*((inc*proj)*S)=_
        rw [Matrix.mul_assoc inc proj S,← Matrix.mul_assoc D inc,Dinc,Matrix.mul_assoc]
  have b2 : b*b=0 := by
    have z : inc*(b*b)=0 := by
      rw [← Matrix.mul_assoc,← Dinc,Matrix.mul_assoc,← Dinc,← Matrix.mul_assoc,D2,Matrix.zero_mul]
    have px := congrArg (fun W : Matrix A B K => proj*W) z
    simpa only [← Matrix.mul_assoc,retr,Matrix.one_mul,Matrix.mul_zero] using px
  exact ⟨b2,Pi,Dinc,Pd,Dh⟩

variable {C : Type*} [Fintype C]

omit [CharP K 2] [Nonempty A] in
/-- Project a common flag homotopy to either endpoint. The order of the
two rectangular maps is the one used by the stabilized cylinder. -/
theorem transfer_flag_homotopy (d : Matrix A A K) (b : Matrix B B K)
    (iB : Matrix A B K) (pB : Matrix B A K) (iC : Matrix A C K) (pC : Matrix C A K)
    (hC : Matrix A A K) (left : b*pB=pB*d) (right : d*iB=iB*b)
    (retr : pB*iB=1) (flag : d*hC+hC*d=1+iC*pC) :
    let H := pB*hC*iB
    b*H+H*b=1+(pB*iC)*(pC*iB) := by
  intro H
  change b*(pB*hC*iB)+(pB*hC*iB)*b=_
  calc
    _ = pB*(d*hC+hC*d)*iB := by
      simp only [Matrix.mul_add,Matrix.add_mul]
      repeat' rw [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc b pB,left,Matrix.mul_assoc,right]
    _ = pB*(1+iC*pC)*iB := by rw [flag]
    _ = _ := by
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,retr,Matrix.mul_assoc]

end MatrixMaps
end MemoryProofs.CSSFinitePerturbation

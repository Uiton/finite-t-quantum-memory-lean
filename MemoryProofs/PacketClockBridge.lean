import MemoryProofs.PacketRemainder
import MemoryProofs.PacketClock

namespace MemoryProofs.PacketClockBridge
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs
open MemoryProofs.ResonantPackets MemoryProofs.PrivatePacket MemoryProofs.PacketRemainder
open scoped BigOperators Matrix.L2OpNorm ComplexConjugate Kronecker
noncomputable section
set_option maxHeartbeats 2500000

variable {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

/-- Transition weights of the chip diagonal induced by loading the actual
Gibbs packet, propagating jointly, and summing over the outgoing packet. -/
def collisionWeight (U : Mat (S × B)) (b : B → ℝ) (β : ℝ) (x y : S) : ℝ :=
  ∑ p, probability b β p * ∑ q, ‖U (y,q) (x,p)‖^2

omit [Fintype S] [DecidableEq S] [DecidableEq B] in
theorem collision_weight_nonneg (U : Mat (S × B)) (b : B → ℝ) (β : ℝ) (x y : S) :
    0 ≤ collisionWeight U b β x y := by
  apply sum_nonneg
  intro p _
  exact mul_nonneg (div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le))
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem collision_weight_sum [Nonempty B] (U : Mat (S × B)) (unit : Uᴴ*U=1)
    (b : B → ℝ) (β : ℝ) (x : S) :
    ∑ y, collisionWeight U b β x y = 1 := by
  have col (p : B) : (∑ y : S, ∑ q : B, ‖U (y,q) (x,p)‖^2)=1 := by
    have h := congrFun (congrFun unit (x,p)) (x,p)
    apply Complex.ofReal_injective
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum,Matrix.one_apply_eq,Fintype.sum_prod_type] at h
    simpa only [Complex.ofReal_one] using h
  simp only [collisionWeight]
  rw [sum_comm]
  simp only [← mul_sum,col,mul_one,probabilities_sum]

/-- The actual thermal Heisenberg diagonal is the stochastic weighted
average of the output chip values. -/
theorem compressed_readout (U : Mat (S × B)) (b : B → ℝ) (β : ℝ) (f : S → ℝ) (x : S) :
    (PacketThermalReturn.thermalCompress b β
      (pull U (Diagonal.realDiag fun i : S × B => f i.1)) x x).re =
      ∑ y, collisionWeight U b β x y*f y := by
  let F := Diagonal.realDiag (fun i : S × B => f i.1)
  have entry (p : B) : (pull U F (x,p) (x,p)).re =
      ∑ y : S, ∑ q : B, ‖U (y,q) (x,p)‖^2*f y := by
    unfold pull
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [F,Diagonal.realDiag,Matrix.mul_diagonal,Matrix.conjTranspose_apply,
      Complex.star_def,Complex.re_sum]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro q _
    rw [mul_right_comm,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  change (PacketThermalReturn.thermalCompress b β (pull U F) x x).re = _
  simp only [PacketThermalReturn.thermalCompress,Complex.re_sum,Complex.re_ofReal_mul,entry,
    collisionWeight,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]

def collision (U : Mat (S × B)) (b : B → ℝ) (β : ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f x => ∑ y, collisionWeight U b β x y*f y
      map_add' := fun f g => by funext x; simp only [Pi.add_apply,mul_add,sum_add_distrib]
      map_smul' := fun a f => by
        funext x
        simp only [Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply]
        apply sum_congr rfl
        intro y _
        ring }

omit [DecidableEq S] [DecidableEq B] in
theorem collision_apply (U : Mat (S × B)) (b : B → ℝ) (β : ℝ) (f : S → ℝ) (x : S) :
    collision U b β f x = ∑ y, collisionWeight U b β x y*f y := rfl

/-- Positivity and unit column mass give the sup-norm contraction needed
by the collision clock telescope. -/
theorem collision_contract [Nonempty B] (U : Mat (S × B)) (unit : Uᴴ*U=1)
    (b : B → ℝ) (β : ℝ) (f g : S → ℝ) :
    ‖collision U b β f-collision U b β g‖ ≤ ‖f-g‖ := by
  rw [← map_sub]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro x
  rw [collision_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y, collisionWeight U b β x y*‖f-g‖ := by
      apply sum_le_sum
      intro y _
      have pos := collision_weight_nonneg U b β x y
      rw [norm_mul,Real.norm_of_nonneg pos]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (f-g) y) pos
    _ = _ := by rw [← sum_mul,collision_weight_sum U unit,one_mul]

/-- Iteration describes the physical repeated fresh-packet readout when
the clean channel leaves the specified diagonal algebra invariant. -/
theorem diagonal_iteration (U : Mat (S × B)) (b : B → ℝ) (β : ℝ)
    (closed : ∀ f : S → ℝ, ∃ h : S → ℝ, PacketThermalReturn.thermalCompress b β
      (pull U (Diagonal.realDiag fun i : S × B => f i.1)) = Diagonal.realDiag h)
    (n : ℕ) (f : S → ℝ) :
    (fun Z => PacketThermalReturn.thermalCompress b β (pull U (Z ⊗ₖ (1:Mat B))))^[n]
        (Diagonal.realDiag f) =
      Diagonal.realDiag ((collision U b β)^[n] f) := by
  have embed (g : S → ℝ) : Diagonal.realDiag g ⊗ₖ (1:Mat B) =
      Diagonal.realDiag (fun i : S × B => g i.1) := by
    rw [← Matrix.diagonal_one,Diagonal.realDiag,Matrix.diagonal_kronecker_diagonal]
    simp [Diagonal.realDiag]
  have one (g : S → ℝ) : PacketThermalReturn.thermalCompress b β
      (pull U (Diagonal.realDiag g ⊗ₖ (1:Mat B)))=Diagonal.realDiag (collision U b β g) := by
    rw [embed]
    obtain ⟨h,eq⟩ := closed g
    rw [eq]
    apply congrArg Diagonal.realDiag
    funext x
    have hₓ := compressed_readout U b β g x
    rw [eq,← collision_apply] at hₓ
    simpa [Diagonal.realDiag] using hₓ
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,one]

section Reference
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A contractive reference clock has a quadratic one-step error after
subtracting its Euler term, with a constant measured on the observable. -/
theorem reference_euler (R : ℝ → E →L[ℝ] E) (K : E →L[ℝ] E)
    (start : ∀ f, R 0 f=f) (contract : ∀ t, 0 ≤ t → ∀ f, ‖R t f‖ ≤ ‖f‖)
    (derivative : ∀ f s, HasDerivAt (fun t => R t f) (R s (K f)) s)
    (f : E) {z : ℝ} (hz : 0 ≤ z) :
    ‖R z f-(f+z • K f)‖ ≤ ‖K (K f)‖*z^2 := by
  have first (t : ℝ) (ht : 0 ≤ t) : ‖R t (K f)-K f‖ ≤ ‖K (K f)‖*t := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s _ => (derivative (K f) s).hasDerivWithinAt)
      (fun s (hs : s ∈ Set.Ico (0:ℝ) t) => contract s hs.1 (K (K f))) t
      (show t ∈ Set.Icc (0:ℝ) t from ⟨ht,le_rfl⟩)
    simpa [start] using h
  let w (s : ℝ) := R s f-(f+s • K f)
  have diff (s : ℝ) : HasDerivAt w (R s (K f)-K f) s := by
    simpa only [w,id_eq,one_smul,zero_add] using
      ((derivative f s).sub ((hasDerivAt_const s f).add ((hasDerivAt_id s).smul_const (K f))))
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (diff s).hasDerivWithinAt)
    (fun s (hs : s ∈ Set.Ico (0:ℝ) z) =>
      (first s hs.1).trans (mul_le_mul_of_nonneg_left hs.2.le (norm_nonneg _))) z
    (show z ∈ Set.Icc (0:ℝ) z from ⟨hz,le_rfl⟩)
  simpa [w,start,pow_two,mul_assoc] using h

/-- This comparison only uses local estimates on shells of the
reference observable. The endpoint speed follows from the generator. -/
theorem local_reference_clock (U : E →L[ℝ] E) (R : ℝ → E →L[ℝ] E) (K : E →L[ℝ] E)
    (contractU : ∀ a b, ‖U a-U b‖ ≤ ‖a-b‖)
    (start : ∀ f, R 0 f=f) (contract : ∀ t, 0 ≤ t → ∀ f, ‖R t f‖ ≤ ‖f‖)
    (add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, R s (R t f)=R (s+t) f)
    (derivative : ∀ f s, HasDerivAt (fun t => R t f) (R s (K f)) s)
    (f : E) {t α C B d H η : ℝ} (ht : 0 ≤ t) (ha : 0 < α) (ha1 : α ≤ 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 ≤ d) (hH : 0 ≤ H) (hη : 0 ≤ η) (ratio : d^3*η < 1)
    (shell : ℕ → ℕ → E)
    (expand : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → HasSum (shell i) (R (i*α^2) f))
    (decay : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ‖shell i k‖ ≤ H*η^k)
    (collisionError : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k,
      ‖U (shell i k)-(shell i k+α^2 • K (shell i k))‖ ≤ C*(B*d^k)^3*‖shell i k‖*α^3)
    (refError : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k,
      ‖K (K (shell i k))‖ ≤ C*(B*d^k)^3*‖shell i k‖) :
    ‖U^[⌈t/α^2⌉₊] f-R t f‖ ≤ (2*(t+1)*(C*B^3*H*(1-d^3*η)⁻¹)+‖K f‖)*α := by
  have step (i : ℕ) (_ : i < ⌈t/α^2⌉₊) :
      R (α^2) (R (i*α^2) f) = R (((i+1:ℕ):ℝ)*α^2) f := by
    rw [add _ _ (by positivity) (by positivity)]
    congr 2
    push_cast
    ring
  have err (i : ℕ) (hi : i < ⌈t/α^2⌉₊) (k : ℕ) :
      ‖(U-R (α^2)) (shell i k)‖ ≤ (C*(α^3+α^4))*(B*d^k)^3*‖shell i k‖ := by
    let x := shell i k
    have r := reference_euler R K start contract derivative x (z := α^2) (sq_nonneg α)
    change ‖U x-R (α^2) x‖ ≤ _
    calc
      _ ≤ ‖U x-(x+α^2 • K x)‖+‖R (α^2) x-(x+α^2 • K x)‖ := by
        simpa [dist_eq_norm,norm_sub_rev] using dist_triangle (U x) (x+α^2 • K x) (R (α^2) x)
      _ ≤ _ := (add_le_add (collisionError i hi k)
        (r.trans (mul_le_mul_of_nonneg_right (refError i hi k) (by positivity)))).trans_eq (by ring)
  have speed (s : ℝ) (hs : t ≤ s) (_ : s ≤ t+α^2) : ‖R s f-R t f‖ ≤ ‖K f‖*(s-t) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ => (derivative f u).hasDerivWithinAt)
      (fun u (hu : u ∈ Set.Ico t s) => contract u (ht.trans hu.1) (K f)) s
      (show s ∈ Set.Icc t s from ⟨hs,le_rfl⟩)
  simpa only [start] using PacketClock.local_endpoint U (R (α^2)) (fun s => R s f) contractU
    ht ha ha1 hC hB hd hH hη ratio (norm_nonneg _) shell expand decay err step speed

end Reference

section PhysicalClock
variable {J P : Type*} [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]

/-- With closure of the diagonal algebra, the fresh-packet observable
after the rounded number of physical collisions is uniformly close to the
classical reference clock. The two shell budgets are the third quantum
commutator and the square of the classical generator, respectively. -/
theorem repeated_clean_clock
    (e : S → ℝ) (ω : J → ℝ) (owner : J → P) (A : P → Mat S) (dest : P → S → S)
    (herm : ∀ p, (A p)ᴴ=A p) (gaps : ∀ j, 0 ≤ ω j)
    (seed : ∀ p x y, ‖A p y x‖^2=if y=dest p x then 1 else 0)
    (present : ∀ p x, ∃! j, owner j=p ∧ |e (dest p x)-e x|=ω j)
    (β g dt : ℝ) (α : ℝ) (angle : α=g*dt) (ha : 0 < α) (ha1 : α ≤ 1)
    (R : ℝ → (S → ℝ) →L[ℝ] (S → ℝ)) (K : (S → ℝ) →L[ℝ] (S → ℝ))
    (rate : ∀ f x, K f x=∑ p, logistic β (e (dest p x)-e x)*(f (dest p x)-f x))
    (start : ∀ f, R 0 f=f) (contract : ∀ t, 0 ≤ t → ∀ f, ‖R t f‖ ≤ ‖f‖)
    (add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, R s (R t f)=R (s+t) f)
    (derivative : ∀ f s, HasDerivAt (fun t => R t f) (R s (K f)) s)
    (f : S → ℝ) {t C b d H η : ℝ} (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hd : 0 ≤ d) (hH : 0 ≤ H) (hη : 0 ≤ η) (ratio : d^3*η<1)
    (shell : ℕ → ℕ → S → ℝ)
    (expand : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → HasSum (shell i) (R (i*α^2) f))
    (decay : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k, ‖shell i k‖ ≤ H*η^k)
    (refError : ∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k,
      ‖K (K (shell i k))‖ ≤ C*(b*d^k)^3*‖shell i k‖) :
    let V := ∑ j, contact e ω j (A (owner j))
    let U := evolution (Diagonal.realDiag (bare e (energy ω))+(g:ℂ) • V) dt
    let W := Complex.I • V
    let F (a : S → ℝ) := Diagonal.realDiag (fun i : S × (J → Bool) => a i.1)
    (∀ a : S → ℝ, ∃ u : S → ℝ,
      PacketThermalReturn.thermalCompress (energy ω) β (pull U (F a))=Diagonal.realDiag u) →
    (∀ i : ℕ, i < ⌈t/α^2⌉₊ → ∀ k,
      ‖commutator W (commutator W (commutator W (F (shell i k))))‖ ≤ C*(b*d^k)^3*‖shell i k‖) →
    ∀ x : S, |((fun Z =>
        PacketThermalReturn.thermalCompress (energy ω) β (pull U (Z ⊗ₖ (1:Mat (J → Bool)))))^[⌈t/α^2⌉₊]
          (Diagonal.realDiag f) x x).re-R t f x| ≤
      (2*(t+1)*(C*b^3*H*(1-d^3*η)⁻¹)+‖K f‖)*α := by
  dsimp only
  intro closed localBound x
  let V := ∑ j, contact e ω j (A (owner j))
  let Z := Diagonal.realDiag (bare e (energy ω))+(g:ℂ) • V
  let U := evolution Z dt
  let Q := collision U (energy ω) β
  have hZ : Zᴴ=Z := by
    simp [Z,V,Diagonal.realDiag,Matrix.diagonal_conjTranspose,Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,contact_hermitian]
  have unit : Uᴴ*U=1 := mul_eq_one_comm.mp (evolution_unitary Z hZ dt)
  have err (i : ℕ) (hi : i<⌈t/α^2⌉₊) (k : ℕ) :
      ‖Q (shell i k)-(shell i k+α^2 • K (shell i k))‖ ≤ C*(b*d^k)^3*‖shell i k‖*α^3 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro z
    have one := clean_collision_clock e ω owner A dest herm gaps seed present β (shell i k) z
      (g := g) (t := dt) (angle ▸ ha.le)
    dsimp only at one
    rw [← angle,compressed_readout,← collision_apply,← rate] at one
    exact one.trans (mul_le_mul_of_nonneg_right (localBound i hi k) (by positivity))
  have h := local_reference_clock Q R K (collision_contract U unit _ β) start contract add derivative f
    ht ha ha1 hC hb hd hH hη ratio shell expand decay err refError
  rw [diagonal_iteration U (energy ω) β closed]
  have pt := norm_le_pi_norm (Q^[⌈t/α^2⌉₊] f-R t f) x
  simpa [Diagonal.realDiag,Real.norm_eq_abs] using pt.trans h

/-- A separating family of chip charges proves diagonal closure for the
full clean collision. Each charge uses its own matching packet signs. -/
theorem clean_diagonal_closed {D : Type*} (charge : D → S → ℝ)
    (separates : ∀ x y, x≠y → ∃ d, charge d x≠charge d y)
    (e : S → ℝ) (ω : J → ℝ) (A : J → Mat S) (odd : D → J → Bool)
    (sign : ∀ d j, Diagonal.realDiag (charge d)*A j =
      (PacketCharge.contactSign (odd d) j:ℂ) • (A j*Diagonal.realDiag (charge d)))
    (β g dt : ℝ) :
    let K := ∑ j, contact e ω j (A j)
    let U := evolution (Diagonal.realDiag (bare e (energy ω))+(g:ℂ) • K) dt
    ∀ f : S → ℝ, ∃ v : S → ℝ, PacketThermalReturn.thermalCompress (energy ω) β
      (pull U (Diagonal.realDiag fun i : S × (J → Bool) => f i.1))=Diagonal.realDiag v := by
  dsimp only
  intro f
  let Z := evolution (Diagonal.realDiag (bare e (energy ω))+(g:ℂ) • ∑ j, contact e ω j (A j)) dt
  let F := Diagonal.realDiag (fun i : S × (J → Bool) => f i.1)
  let M := pull Z F
  let C := PacketThermalReturn.thermalCompress (energy ω) β M
  have herm : Mᴴ=M := by
    have h : Fᴴ=F := by simp [F,Diagonal.realDiag,Matrix.diagonal_conjTranspose]
    unfold M pull
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,h,Matrix.mul_assoc]
  have diagComm (x y : S × (J → Bool) → ℝ) : Commute (Diagonal.realDiag x) (Diagonal.realDiag y) := by
    show _*_=_*_
    simp only [Diagonal.realDiag,Matrix.diagonal_mul_diagonal,mul_comm]
  have co (d : D) : Commute (Diagonal.realDiag (charge d)) C := by
    let signB := PacketCharge.packetSign (odd d)
    let Q := Diagonal.realDiag (charge d) ⊗ₖ Diagonal.realDiag signB
    have qDiag : Q=Diagonal.realDiag (fun i => charge d i.1*signB i.2) := by
      change (Diagonal.realDiag (charge d) ⊗ₖ Diagonal.realDiag signB) = _
      rw [Diagonal.realDiag,Diagonal.realDiag,Matrix.diagonal_kronecker_diagonal]
      exact congrArg Matrix.diagonal (funext fun i => (Complex.ofReal_mul _ _).symm)
    have contactCo (j : J) : Commute Q (contact e ω j (A j)) := by
      refine contact_charge e ω j _ (A j) (odd d) ?_ ?_ (sign d j)
      · simp [Diagonal.realDiag,Matrix.diagonal_conjTranspose]
      · show _*_=_*_
        simp only [Diagonal.realDiag,Matrix.diagonal_mul_diagonal,mul_comm]
    have free : Commute Q (Diagonal.realDiag (bare e (energy ω))) := qDiag ▸
      diagComm (fun i => charge d i.1*signB i.2) _
    have zCo : Commute Q Z := by
      have gen := free.add_right ((Commute.sum_right univ _ Q (fun j _ => contactCo j)).smul_right (g:ℂ))
      exact (gen.smul_right _).exp_right ℂ
    have Qh : Qᴴ=Q := by rw [qDiag]; simp [Diagonal.realDiag,Matrix.diagonal_conjTranspose]
    have zAdj : Commute Q Zᴴ := by
      show _*_=_*_
      simpa only [Matrix.conjTranspose_mul,Qh] using (congrArg Matrix.conjTranspose zCo.eq).symm
    have fCo : Commute Q F := qDiag ▸ diagComm (fun i => charge d i.1*signB i.2) _
    exact PacketCharge.compress_centralizer _ β _ M signB
      (PacketCharge.packet_sign_ne_zero (odd d)) ((zAdj.mul_right fCo).mul_right zCo)
  refine ⟨fun x => (C x x).re,?_⟩
  change C=_
  ext x y
  by_cases eq : x=y
  · subst y
    rw [Diagonal.realDiag,Matrix.diagonal_apply_eq]
    symm
    apply Complex.conj_eq_iff_re.mp
    have each (p : J → Bool) : conj (M (x,p) (x,p)) = M (x,p) (x,p) :=
      congrFun (congrFun herm (x,p)) (x,p)
    simp only [C,PacketThermalReturn.thermalCompress,map_sum,map_mul,Complex.conj_ofReal,each]
  · rw [Diagonal.realDiag,Matrix.diagonal_apply,if_neg eq]
    obtain ⟨d,hd⟩ := separates x y eq
    by_contra nz
    have h := congrFun (congrFun (co d).eq x) y
    simp only [Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal] at h
    exact hd (by exact_mod_cast (mul_right_cancel₀ nz (h.trans (mul_comm _ _))))

end PhysicalClock

end
end MemoryProofs.PacketClockBridge

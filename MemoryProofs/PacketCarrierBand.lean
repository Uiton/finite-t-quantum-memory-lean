import MemoryProofs.PacketProbability

namespace MemoryProofs.PacketCarrierBand
open Matrix Finset MemoryProofs.Thermal MemoryProofs.CarrierSwap MemoryProofs.DecodedHold
open MemoryProofs.PacketProbability
open MemoryProofs.PacketOrbitReturn (upperBand pureDensity born born_upper_band)
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {L S T B : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
local notation "N" => (L × (S × T))
local notation "P" => (L × (L × Gauge S T B))

def slice (v : EuclideanSpace ℂ P) (a : L × B) : EuclideanSpace ℂ N :=
  (WithLp.equiv 2 _).symm (fun i => v (a.1,i.1,i.2,a.2))

private def reorder : P ≃ (L × B) × N where
  toFun x := ((x.1,x.2.2.2),(x.2.1,x.2.2.1))
  invFun x := (x.1.1,x.2.1,x.2.2,x.1.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The bare pulse acts on each fixed spectator and packet coordinate
by the same decoded spin propagator. A high-energy probability sums
the unnormalized spin slice probabilities without a dimension factor. -/
theorem band_probability (R : Mat N) (v : EuclideanSpace ℂ P)
    (E : S × T → ℝ) (cut : ℝ) :
    Thermal.expect (push (lift L (siteTensor R (1:Mat B))) (pureDensity v))
      (upperBand (fun i : P => E i.2.2.1) cut) =
    ∑ a : L × B, Thermal.expect (push R (pureDensity (slice v a))) (upperBand (fun i : N => E i.2) cut) := by
  simp_rw [born_upper_band]
  rw [← Fintype.sum_prod_type (fun a : (L × B) × N =>
    if cut < E a.2.2 then born R (slice v a.1) a.2 else 0)]
  apply Fintype.sum_equiv reorder
  intro i
  let a := (reorder (L := L) (S := S) (T := T) (B := B) i).1
  let k := (reorder (L := L) (S := S) (T := T) (B := B) i).2
  have row : ((lift L (siteTensor R (1:Mat B))) *ᵥ (fun j => v j)) i=
      (R *ᵥ (fun j => slice v a j)) k := by
    change (∑ j : P, lift L (siteTensor R (1:Mat B)) i j * v j) =
      ∑ j : N, R k j*v (a.1,j.1,j.2,a.2)
    let f (u : (L × B) × N) :=
      ((1:Mat L) i.1 u.1.1 * (R k u.2 * (1:Mat B) i.2.2.2 u.1.2))*v (u.1.1,u.2.1,u.2.2,u.1.2)
    have eq := Fintype.sum_equiv reorder (fun j : P => lift L (siteTensor R (1:Mat B)) i j*v j) f (fun _ => rfl)
    rw [eq,Fintype.sum_prod_type,← Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [Fintype.sum_prod_type,Matrix.one_apply,ite_mul,one_mul,zero_mul,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,a,reorder,f]
    rfl
  change (if cut<E i.2.2.1 then ‖((lift L (siteTensor R (1:Mat B))) *ᵥ (fun j => v j)) i‖^2 else 0) =
      if cut<E i.2.2.1 then ‖(R *ᵥ (fun j => slice v a j)) k‖^2 else 0
  rw [row]

omit [DecidableEq L] [DecidableEq S] [DecidableEq T] [DecidableEq B] in
/-- The spin slices contain precisely the full carrier mass. -/
theorem slice_mass (v : EuclideanSpace ℂ P) :
    ∑ a : L × B, ‖slice v a‖^2=‖v‖^2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [← Fintype.sum_prod_type (fun a : (L × B) × N => ‖slice v a.1 a.2‖^2)]
  exact (Fintype.sum_equiv reorder _ _ (fun _ => rfl)).symm

/-- Uniform subnormalized spin tails directly control the extended
decoder-frame column, with both the logical spectator and all idle
packet coordinates retained. -/
theorem band_amplitude (R : Mat N) (C : Matrix P L ℂ)
    (E : S × T → ℝ) (entry cut p : ℝ) (hp : 0≤p) (normC : ‖C‖≤1)
    (bandC : ∀ i j, entry<E i.2.2.1 → C i j=0)
    (tail : ∀ ψ : EuclideanSpace ℂ N, (∀ i, entry<E i.2 → ψ i=0) →
      Thermal.expect (push R (pureDensity ψ)) (upperBand (fun i : N => E i.2) cut)≤p*‖ψ‖^2) :
    ‖upperBand (fun i : P => E i.2.2.1) cut*(lift L (siteTensor R (1:Mat B))*C)‖≤Real.sqrt p := by
  apply upper_band_amplitude _ C _ cut p hp
  intro u unit
  let v : EuclideanSpace ℂ P := (WithLp.equiv 2 _).symm (C *ᵥ (fun i => u i))
  change Thermal.expect (push (lift L (siteTensor R (1:Mat B))) (pureDensity v)) _ ≤ p
  rw [band_probability]
  have bound (a : L × B) : Thermal.expect (push R (pureDensity (slice v a)))
      (upperBand (fun i : N => E i.2) cut)≤p*‖slice v a‖^2 := by
    apply tail
    intro i hi
    change (C *ᵥ (fun j => u j)) (a.1,i.1,i.2,a.2)=0
    simp [Matrix.mulVec,dotProduct,fun j => bandC (a.1,i.1,i.2,a.2) j hi]
  have massv : ‖v‖≤1 :=
    (Matrix.l2_opNorm_mulVec C u).trans (by rw [unit,mul_one]; exact normC)
  calc
    _ ≤ ∑ a : L × B, p*‖slice v a‖^2 := sum_le_sum (fun a _ => bound a)
    _ = p*‖v‖^2 := by rw [← Finset.mul_sum,slice_mass]
    _ ≤ p := (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) massv) hp).trans_eq (mul_one p)

end
end MemoryProofs.PacketCarrierBand

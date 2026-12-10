import MemoryProofs.ForwardSamples
import Mathlib.Analysis.ODE.Gronwall

namespace MemoryProofs.ReverseSpin
open Matrix MemoryProofs.Thermal MemoryProofs.Dyson MemoryProofs.BranchExpansion
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S]
local instance : NormedAlgebra ℝ (Mat S) := NormedAlgebra.restrictScalars ℝ ℂ (Mat S)

theorem prop_heat (H : Mat S) (t : ℝ) : Dyson.prop H t=heat H (t:ℂ) := by
  simpa only [one_smul,mul_one] using scaled_prop H 1 t

theorem neg_heat (H : Mat S) (t : ℝ) : Dyson.prop (-H) t=heat H (-(t:ℂ)) := by
  simpa only [neg_one_smul,mul_neg_one] using scaled_prop H (-1) t

theorem sub_prop (H : Mat S) (t a : ℝ) : Dyson.prop H (t-a)=Dyson.prop H t*Dyson.prop (-H) a := by
  unfold Dyson.prop
  rw [smul_neg,← NormedSpace.exp_add_of_commute ((Commute.refl H).smul_left t |>.smul_right a |>.neg_right),sub_smul,sub_eq_add_neg]

def letter (H A : Mat S) (t : ℝ) := Dyson.prop (-H) t*A*Dyson.prop H t
def segment (H V : Mat S) (a t : ℝ) := Dyson.prop (-H) t*Dyson.prop (H+V) (t-a)*Dyson.prop H a

theorem start (H V : Mat S) (a : ℝ) : segment H V a a=1 := by
  unfold segment
  rw [sub_self,show Dyson.prop (H+V) 0=1 by simp [Dyson.prop],Matrix.mul_one]
  simpa only [neg_neg] using cancel_prop (-H) a

theorem derivative (H V : Mat S) (a t : ℝ) :
    HasDerivAt (segment H V a) (letter H V t*segment H V a t) t := by
  have flow : HasDerivAt (fun u : ℝ => Dyson.prop (H+V) (u-a)) ((H+V)*Dyson.prop (H+V) (t-a)) t := by
    have du : HasDerivAt (fun u : ℝ => u-a) 1 t := (hasDerivAt_id t).sub_const a
    have dh : HasDerivAt (Dyson.prop (H+V)) ((H+V)*Dyson.prop (H+V) (t-a)) ((fun u : ℝ => u-a) t) :=
      hasDerivAt_exp_smul_const' (H+V) (t-a)
    simpa only [Function.comp_def,one_smul] using dh.scomp t du
  have eq : letter H V t*segment H V a t =
      (Dyson.prop (-H) t*(-H)*Dyson.prop (H+V) (t-a)+Dyson.prop (-H) t*((H+V)*Dyson.prop (H+V) (t-a)))*Dyson.prop H a := by
    unfold letter segment
    rw [Matrix.mul_assoc (Dyson.prop (-H) t*V),← Matrix.mul_assoc (Dyson.prop H t) _ _,
      ← Matrix.mul_assoc (Dyson.prop H t) _ _,cancel_prop,Matrix.one_mul]
    noncomm_ring
  rw [eq]
  exact ((hasDerivAt_exp_smul_const (-H) t).mul flow).mul_const (Dyson.prop H a)

/-- The spin drift is charged only for the length of this interval. Its
initial value is the identity even when H and V do not commute. -/
theorem segment_bound (H V : Mat S) {a t d : ℝ} (leq : a≤t)
    (cap : ∀ s∈Set.Icc a t, ‖letter H V s‖≤d) :
    ‖segment H V a t‖≤Real.exp (d*(t-a)) := by
  have all (s : ℝ) := derivative H V a s
  have init : ‖segment H V a a‖≤1 := by rw [start]; exact Diagonal.norm_unitary_le (G := (1:Mat S)) (by simp)
  have growth (s : ℝ) (hs : s∈Set.Ico a t) :
      ‖letter H V s*segment H V a s‖≤d*‖segment H V a s‖+0 := by
    rw [add_zero]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (cap s ⟨hs.1,hs.2.le⟩) (norm_nonneg _))
  have est := norm_le_gronwallBound_of_norm_deriv_right_le
    ((continuous_iff_continuousAt.mpr (fun s => (all s).continuousAt)).continuousOn)
    (fun s _ => (all s).hasDerivWithinAt) init growth t ⟨leq,le_rfl⟩
  simpa only [gronwallBound_ε0,one_mul] using est

def word (K : Mat S) (A : J → Mat S) {n : ℕ} (w : Fin n → J) (s : Fin n → ℝ) :=
  (List.ofFn (fun i => letter K (A (w i)) (s i))).prod

def dressed (H V : Mat S) (A : J → Mat S) {n : ℕ} (T : ℝ) (w : Fin n → J) (s : Fin n → ℝ) :=
  Dyson.prop (-H) T*Dyson.prop (H+V) T*word (H+V) A w s

theorem split (H V : Mat S) (A : J → Mat S) {n : ℕ} (T : ℝ) (w : Fin (n+1) → J) (s : Fin (n+1) → ℝ) :
    dressed H V A T w s =
      segment H V (s 0) T * letter H (A (w 0)) (s 0) *
        dressed H V A (s 0) (Fin.tail w) (Fin.tail s) := by
  unfold dressed word segment letter
  rw [List.ofFn_succ,List.prod_cons,sub_prop]
  simp only [Fin.tail,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Dyson.prop H (s 0)) (Dyson.prop (-H) (s 0)) _,cancel_prop,Matrix.one_mul,
      ← Matrix.mul_assoc (Dyson.prop H (s 0)) (Dyson.prop (-H) (s 0)) _,cancel_prop,Matrix.one_mul]

/-- Exact-background reverse word. Grönwall on the gaps charges the total
disorder activity once across T, independent of the number of field insertions. -/
theorem dressed_bound (H V : Mat S) (A : J → Mat S) {β d a : ℝ} (ha : 0≤a)
    (drift : ∀ t∈Set.Icc 0 β, ‖letter H V t‖≤d)
    (fields : ∀ j t, t∈Set.Icc 0 β → ‖letter H (A j) t‖≤a) :
    ∀ n (w : Fin n → J) (s : Fin n → ℝ) T, 0≤T → T≤β → Antitone s →
    (∀ i, s i∈Set.Icc 0 T) → ‖dressed H V A T w s‖≤Real.exp (d*T)*a^n
  | 0,w,s,T,hT,hβ,_,_ => by
    have b := segment_bound H V hT (fun t ht => drift t ⟨ht.1,ht.2.trans hβ⟩)
    simpa [dressed,word,segment,Dyson.prop] using b
  | n+1,w,s,T,hT,hβ,mono,range => by
    let u := s 0
    have us : u∈Set.Icc 0 T := range 0
    have seg := segment_bound H V us.2 (fun t h => drift t ⟨us.1.trans h.1,h.2.trans hβ⟩)
    have left := (norm_mul_le ..).trans (mul_le_mul seg (fields (w 0) u ⟨us.1,us.2.trans hβ⟩)
      (norm_nonneg _) (Real.exp_pos _).le)
    have tail := dressed_bound H V A ha drift fields n (Fin.tail w) (Fin.tail s) u us.1 (us.2.trans hβ)
      (fun i j h => mono (Fin.succ_le_succ_iff.mpr h)) (fun i => ⟨(range i.succ).1,mono (Fin.zero_le _)⟩)
    rw [split]
    apply (norm_mul_le ..).trans ((mul_le_mul left tail (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le ha)).trans_eq _)
    rw [pow_succ,show d*T=d*(T-u)+d*u by ring,Real.exp_add]; ring

theorem ground_heat (H Q : Mat S) (ground : Q*H=0) (t : ℝ) : Q*Dyson.prop H t=Q := by
  have der (u : ℝ) : HasDerivAt (fun v : ℝ => Q*Dyson.prop H v) 0 u := by
    have h := (hasDerivAt_exp_smul_const' H u).const_mul Q
    simpa only [← Matrix.mul_assoc,ground,Matrix.zero_mul] using h
  have e := is_const_of_deriv_eq_zero (fun u => (der u).differentiableAt) (fun u => (der u).deriv) t 0
  simpa [Dyson.prop] using e

end
end MemoryProofs.ReverseSpin

import MemoryProofs.ProtocolSwapBound
import MemoryProofs.ChannelExhaustion
namespace MemoryProofs.ReducedLimits
open Matrix Finset Filter MemoryProofs.ReducedChannel MemoryProofs.CarrierSwap MemoryProofs.ChannelExhaustion
open MemoryProofs.OperationalLimit MemoryProofs.DecodedProtocol
open scoped Matrix.L2OpNorm BigOperators Kronecker ComplexOrder ComplexConjugate Topology
noncomputable section
variable {I O B : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype B]

def kraus (V : Dilation I O B) (e : B) : Matrix O I ℂ := fun a i => V (a,e) i

omit [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem amplify_reduced (V : Dilation I O B) {r : ℕ} (X : Matrix (I×Fin r) (I×Fin r) ℂ) :
    amplify (reduced V) X=∑ e, (kraus V e ⊗ₖ (1:Thermal.Mat (Fin r)))*X*(kraus V e ⊗ₖ (1:Thermal.Mat (Fin r)))ᴴ := by
  ext ⟨a,t⟩ ⟨b,s⟩
  simp only [amplify,reduced,cross,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,kraus,Complex.star_def,map_mul,
    apply_ite,mul_ite,ite_mul,one_mul,zero_mul,mul_zero,mul_one,map_one,map_zero,
    sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq',mem_univ,if_true,Finset.sum_mul]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]; apply sum_congr rfl; intro e _
  rw [sum_comm]; apply sum_congr rfl; intro j _
  simp only [sum_const_zero,sum_ite_eq,mem_univ,if_true]
  apply sum_congr rfl; intro i _
  ring

omit [DecidableEq I] [DecidableEq O] in
theorem cp (V : Dilation I O B) : CP (reduced V) := by
  intro r X hx; rw [amplify_reduced]
  classical
  induction (univ : Finset B) using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Matrix.PosSemidef.zero (n := O×Fin r) (R := ℂ))
  | @insert e s he ih => rw [sum_insert he]; exact (hx.mul_mul_conjTranspose_same _).add ih

omit [Fintype I] [DecidableEq O] in
theorem tp (V : Dilation I O B) (h : Vᴴ*V=1) : TP (reduced V) := by
  intro i j
  have eq := congrFun (congrFun h j) i
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply] at eq
  change (∑ a, ∑ e, V (a,e) i*conj (V (a,e) j))=_
  simpa only [mul_comm,eq_comm] using eq

theorem diameter (V W : Dilation I O B) (v : ‖V‖≤1) (w : ‖W‖≤1) : diamond (reduced V-reduced W)≤2 := by
  apply csSup_le ⟨_,Set.mem_insert _ _⟩; rintro x (rfl|⟨T,rfl⟩)
  · norm_num
  · have sub : evaluate (reduced V-reduced W) T=evaluate (reduced V) T-evaluate (reduced W) T := by
      unfold evaluate; simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
    have s (Y : Dilation I O B) (hy : ‖Y‖≤1) : ‖evaluate (reduced Y) T‖≤1 :=
      (cross_bound Y Y T).trans ((mul_le_mul hy hy (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    change ‖evaluate (reduced V-reduced W) T‖≤2
    rw [sub]; linarith [norm_sub_le (evaluate (reduced V) T) (evaluate (reduced W) T),s V v,s W w]

/-- Inherit the clipped finite diamond bound for the two successive reservoir
limits. The environment dimension can change at every mesh and occupation cutoff. -/
theorem exhaustion {B' : ℕ → ℕ → Type*} [∀ m k, Fintype (B' m k)]
    (N : I → I → O → O → Limit) (Z : Limit) (target : Channel I O)
    (V W : (m k : ℕ) → Dilation I O (B' m k)) {δ E : ℝ} (hp : 0<δ) (he : 0≤E)
    (lower : ∀ m k, δ≤(Z.box m (k+1)).re) (cost : ℕ → ℕ → ℝ) (lim : ∀ m, Tendsto (cost m) atTop (𝓝 E))
    (gram : ∀ m k, (V m k)ᴴ*V m k=1) (ideal : ∀ m k, reduced (W m k)=target) (contract : ∀ m k, ‖W m k‖≤1)
    (finite : ∀ m k, diamond (reduced (V m k)-target)≤cost m (k+1))
    (entries : ∀ m k i j a b, (N i j a b).box m (k+1)/Z.box m (k+1)=reduced (V m k) i j a b) :
    let T := fun i j a b => (N i j a b).continuum/Z.continuum
    CP T ∧ TP T ∧ diamond (T-target)≤min 2 E := by
  have res := ChannelExhaustion.protocol N Z target hp (le_min (by norm_num) he) lower (fun m k => min 2 (cost m k))
    (fun m => tendsto_const_nhds.min (lim m)) (fun m k => by
      have eq := funext (fun i => funext (fun j => funext (fun a => funext (entries m k i j a))))
      dsimp only; rw [eq]
      refine ⟨cp _,tp _ (gram m k),le_min ?_ (finite m k)⟩
      rw [← ideal m k]; exact diameter _ _ (opnorm_of_gram _ (gram m k)) (contract m k))
  exact ⟨res.2.1,res.2.2.1,res.2.2.2.1⟩

end
end MemoryProofs.ReducedLimits

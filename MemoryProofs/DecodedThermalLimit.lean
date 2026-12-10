import MemoryProofs.GaussianBath

namespace MemoryProofs.DecodedThermalLimit
open Matrix Filter Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.OperationalLimit
open MemoryProofs.RealProgram MemoryProofs.ThermalHistories MemoryProofs.SpinInstruments MemoryProofs.ReservoirChannels
open scoped Topology Matrix.L2OpNorm BigOperators
noncomputable section
variable {I S O R J : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype R] [Fintype J] [DecidableEq J]

/-- Any finite spin-side encoding isometry can insert the external logical message
into a chip with an existing thermal carrier. The discarded Kraus label is R. -/
def encoder (U : Matrix (S×R) (I×S) ℂ) (h : Uᴴ*U=1) : Input R I S where
  op r i a c := U (a,r) (i,c)
  gram i j := by
    ext a c
    have e := congrFun (congrFun h (j,a)) (i,c)
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Matrix.one_apply] at e
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
    rw [sum_comm,e]
    by_cases hi : i=j
    · subst j; simp [Matrix.one_apply,Prod.ext_iff]
    · simp [hi,Ne.symm hi,Prod.ext_iff]

def post (D : Channel S O) (T : Channel I S) : Channel I O :=
  fun i j a c => ∑ k, ∑ l, T i j k l*D k l a c

omit [DecidableEq I] [DecidableEq S] [Fintype O] [DecidableEq O] in
theorem amplify_post (D : Channel S O) (T : Channel I S) {r : ℕ} (X : Mat (I×Fin r)) :
    amplify (post D T) X=amplify D (amplify T X) := by
  ext a c; simp only [amplify,post,Finset.sum_mul,Finset.mul_sum]
  let f (p : I×I) (q : S×S) := T p.1 p.2 q.1 q.2*D q.1 q.2 a.1 c.1*X (p.1,a.2) (p.2,c.2)
  calc _ = ∑ p : I×I, ∑ q : S×S, f p q := by simp only [Fintype.sum_prod_type,f]
       _ = ∑ q : S×S, ∑ p : I×I, f p q := sum_comm
       _ = _ := by
          simp only [Fintype.sum_prod_type,f]
          iterate 4
            apply sum_congr rfl
            intro _ _
          ring

omit [DecidableEq O] in
theorem post_cptp (D : Channel S O) (T : Channel I S) (hd : CP D ∧ TP D) (ht : CP T ∧ TP T) :
    CP (post D T) ∧ TP (post D T) := by
  refine ⟨fun r X hx => ?_,?_⟩
  · rw [amplify_post]; exact hd.1 r _ (ht.1 r _ hx)
  · intro i j; unfold post
    rw [sum_comm]; simp_rw [sum_comm (s := (univ : Finset O)) (t := (univ : Finset S))]
    have e (k l : S) : (∑ a, D k l a a)=if k=l then 1 else 0 := hd.2 k l
    simp only [← Finset.mul_sum,e,mul_ite,mul_one,mul_zero,sum_ite_eq,sum_ite_eq',mem_univ,if_true]; exact ht.2 i j

theorem transfer (D : Channel S O) (hd : CP D ∧ TP D) (F : Cut → Channel I S) (T : Channel I S)
    (h : ∀ i j a c, Tendsto (fun d => F d i j a c) atTop (𝓝 (T i j a c)))
    (cp : ∀ d, CP (F d) ∧ TP (F d)) :
    CP (post D T) ∧ TP (post D T) ∧ Tendsto (fun d => diamond (post D (F d)-post D T)) atTop (𝓝 0) :=
  limit_of_entries _ _ (fun i j a c => tendsto_finset_sum _ (fun k _ =>
    tendsto_finset_sum _ fun l _ => (h i j k l).mul_const (D k l a c))) (fun d => post_cptp D _ hd (cp d))

omit [DecidableEq I] [DecidableEq S] in
theorem inherited (D : Channel S O) (F : Cut → Channel I S) (T : Channel I S) (target : Channel I O)
    (h : ∀ i j a c, Tendsto (fun d => F d i j a c) atTop (𝓝 (T i j a c)))
    {E : ℝ} (he : 0≤E) (cost : ∀ d, diamond (post D (F d)-target)≤E) : diamond (post D T-target)≤E := by
  have diag : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id
  apply closed_uniform_bound (fun n : ℕ => post D (F (n,n))-target) _ he _ (fun n => cost (n,n))
  intro i j a c
  exact (tendsto_finset_sum _ (fun k _ => tendsto_finset_sum _ (fun l _ => ((h i j k l).comp diag).mul_const (D k l a c)))).sub_const (target i j a c)

theorem decoded (D : Channel S O) (hd : CP D ∧ TP D) (F : Cut → Channel I S) (T : Channel I S)
    (ct : CP T ∧ TP T) (h : ∀ i j a c, Tendsto (fun d => F d i j a c) atTop (𝓝 (T i j a c))) :
    CP (post D T) ∧ TP (post D T) ∧ Tendsto (fun d => diamond (post D (F d)-post D T)) atTop (𝓝 0) := by
  have z := post_cptp D T hd ct
  refine ⟨z.1,z.2,tendsto_iff_seq_tendsto.mpr ?_⟩
  intro u hu; apply diamond_converges
  intro i j a c; exact tendsto_finset_sum _ (fun k _ => tendsto_finset_sum _ fun l _ =>
    ((h i j k l).comp hu).mul_const (D k l a c))

theorem clean_protocol (b : Bath J) (K : Input R I S) (l : List (Stage S J)) (L : Mat S)
    (tr : (L*Lᴴ).trace=1) (D : Channel S O) (hd : CP D ∧ TP D) :
    let T := post D (ObservableProtocols.measured b l K (GaussianVectors.bra b (L*Lᴴ) []))
    CP T ∧ TP T ∧ Tendsto (fun d => diamond (post D (finite b K l d (cleanRoot b L d))-T)) atTop (𝓝 0) := by
  dsimp only; rw [ObservableProtocols.clean_eq]
  have c := clean_diamond b K l L tr
  exact decoded D hd _ _ ⟨c.1,c.2.1⟩ (clean_entries b K l L)

theorem gibbs_protocol [Nonempty S] (b : Bath J) (K : Input R I S) (l : List (Stage S J)) (H : Device S J)
    (mom : ∀ j, Integrable (fun w => Real.exp ((2*b.β)*w)) (b.μ j)) (D : Channel S O) (hd : CP D ∧ TP D) :
    let Z := GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum b.μ b.β) b.β
    let T := post D (fun i j a c => ObservableProtocols.measured b l K (ThermalFunctional.riesz b H mom) i j a c/Z)
    CP T ∧ TP T ∧ Tendsto (fun d => diamond (post D (finite b K l d (interactingRoot b H d))-T)) atTop (𝓝 0) := by
  dsimp only; rw [ObservableProtocols.gibbs_eq]
  have c := interacting_diamond b K l H
  exact decoded D hd _ _ ⟨c.1,c.2.1⟩ (interacting_entries b K l H)

end
end MemoryProofs.DecodedThermalLimit

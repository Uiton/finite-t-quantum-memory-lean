import MemoryProofs.GJPolynomial
namespace MemoryProofs.GJReal
open Polynomial Finset Filter MemoryProofs.GJPolynomial
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def model (n : ℕ) (x : ℝ) := ∏ i ∈ range n, (x-6*i)

def scaled (n : ℕ) (z : ℕ → ℤ) (t : ℕ) (x : ℝ) :=
  model n x+∑ i ∈ range n, z i*x^i*((t:ℝ)⁻¹)^(n-i)

theorem rescale (n t : ℕ) (z : ℕ → ℤ) (ht : 0<t) (x : ℝ) :
    (poly n t z).eval₂ (Int.castRingHom ℝ) (t*x)=(t:ℝ)^n*scaled n z t x := by
  rw [← eval_map,poly,Polynomial.map_add,eval_add,scaled,mul_add]
  congr 1
  · rw [base,Polynomial.map_prod,eval_prod,model,show (t:ℝ)^n=∏ _i ∈ range n, (t:ℝ) by simp,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
    simp; ring
  · rw [adjust,Polynomial.map_sum,eval_finset_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      eval_mul,eval_C,eval_pow,eval_X]
    rw [show (t:ℝ)^n=(t:ℝ)^i*t^(n-i) from
      by rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hi).le]]
    simp only [Int.coe_castRingHom,inv_pow,mul_pow]
    field_simp
    ring

theorem tends (n : ℕ) (z : ℕ → ℤ) (x : ℝ) :
    Tendsto (fun t => scaled n z t x) atTop (𝓝 (model n x)) := by
  have step (i : ℕ) (hi : i ∈ range n) :
      Tendsto (fun t : ℕ => z i*x^i*((t:ℝ)⁻¹)^(n-i)) atTop (𝓝 0) := by
    have u : Tendsto (fun t : ℕ => (t:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [zero_pow (Nat.sub_pos_of_lt (mem_range.mp hi)).ne'] using
      (u.pow (n-i)).const_mul ((z i:ℝ)*x^i)
  simpa [scaled] using (tendsto_finset_sum _ step).const_add (model n x)

def lo (i : ℕ) : ℝ := 6*i-1
def hi (i : ℕ) : ℝ := 6*i+1

theorem opposite (n i : ℕ) (h : i ∈ range n) :
    model n (lo i)*model n (hi i)<0 := by
  unfold model
  rw [← prod_mul_distrib,← mul_prod_erase _ _ h]
  apply mul_neg_of_neg_of_pos
  · unfold lo hi
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · apply prod_pos
    intro j hj
    have e := (mem_erase.mp hj).1
    unfold lo hi
    rcases lt_or_gt_of_ne e with lt|lt
    · have a : (j:ℝ)+1 ≤ i := by exact_mod_cast lt
      exact mul_pos (by linarith) (by linarith)
    · have a : (i:ℝ)+1 ≤ j := by exact_mod_cast lt
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)


theorem roots (n : ℕ) (z : ℕ → ℤ) :
    ∃ t : ℕ, ∃ f : Fin n → ℝ, Function.Injective f ∧
      ∀ i, (poly n t z).eval₂ (Int.castRingHom ℝ) (f i)=0 := by
  have step (i : Fin n) : ∀ᶠ t : ℕ in atTop,
      scaled n z t (lo i)*scaled n z t (hi i)<0 :=
    ((tends n z (lo i)).mul (tends n z (hi i))).eventually
      (gt_mem_nhds (opposite n _ (mem_range.mpr i.isLt)))
  obtain ⟨t,ht,e⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr step)).exists
  have root (i : Fin n) : ∃ x ∈ Set.Ioo (lo i) (hi i), scaled n z t x=0 := by
    have cont : Continuous (scaled n z t) := by unfold scaled model; fun_prop
    have le : lo i ≤ hi i := by unfold lo hi; linarith
    rcases mul_neg_iff.mp (e i) with a|a
    · exact intermediate_value_Ioo' le cont.continuousOn ⟨a.2,a.1⟩
    · exact intermediate_value_Ioo le cont.continuousOn a
  choose f bounds eq using root
  have mono : StrictMono f := by
    intro i j hij
    have le : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1≤j.val from hij)
    have a := (bounds i).2
    have b := (bounds j).1
    unfold hi at a
    unfold lo at b
    linarith
  refine ⟨t,fun i => t*f i,fun i j h => mono.injective (mul_left_cancel₀ (by positivity) h),?_⟩
  intro i
  rw [rescale _ _ _ ht,eq,mul_zero]


open NumberField NumberField.InfinitePlace

theorem real_field (p : ℚ[X]) [Fact (Irreducible p)] (n : ℕ) (deg : p.natDegree=n)
    (f : Fin n → ℝ) (inj : Function.Injective f) (eq : ∀ i, aeval (f i) p=0) :
    letI : NumberField (AdjoinRoot p) := NumberField.of_module_finite ℚ _
    Module.finrank ℚ (AdjoinRoot p)=n ∧ IsTotallyReal (AdjoinRoot p) := by
  letI : NumberField (AdjoinRoot p) := NumberField.of_module_finite ℚ _
  have rank : Module.finrank ℚ (AdjoinRoot p)=n := by
    have nz := (Fact.out : Irreducible p).ne_zero
    rw [(AdjoinRoot.powerBasis nz).finrank,AdjoinRoot.powerBasis_dim,deg]
  let e (i) := Complex.ofRealHom.comp (AdjoinRoot.liftHom p (f i) (eq i)).toRingHom
  have real (i) : ComplexEmbedding.IsReal (e i) := by
    rw [ComplexEmbedding.isReal_iff]
    ext x
    change star (Complex.ofReal _) = Complex.ofReal _
    simp
  have one : Function.Injective (fun i => (⟨e i,real i⟩ :
      {g : AdjoinRoot p →+* ℂ // ComplexEmbedding.IsReal g})) := by
    intro i j h
    have a : e i=e j := congrArg Subtype.val h
    have b := DFunLike.congr_fun a (AdjoinRoot.root p)
    apply inj
    simpa [e,AdjoinRoot.liftHom_root] using b
  classical
  have le := Fintype.card_le_of_injective _ one
  rw [Fintype.card_fin,card_real_embeddings] at le
  refine ⟨rank,nrComplexPlaces_eq_zero_iff.mp ?_⟩
  have count := card_add_two_mul_card_eq_rank (AdjoinRoot p)
  omega


/-- Prescribe the two reductions, and build an actual totally real
extension of the requested degree by adjoining a root. -/
theorem lift_field {n : ℕ} (hn : n≠0) (u : (ZMod 2)[X]) (mu : u.Monic)
    (du : u.natDegree=n) :
    ∃ p : ℤ[X], p.Monic ∧ p.natDegree=n ∧ p.map (Int.castRingHom (ZMod 2))=u ∧
      Irreducible (p.map (Int.castRingHom (ZMod 3))) ∧
      ∃ hi : Irreducible (p.map (algebraMap ℤ ℚ)),
        letI := Fact.mk hi
        let T := AdjoinRoot (p.map (algebraMap ℤ ℚ))
        letI : NumberField T := NumberField.of_module_finite ℚ _
        Module.finrank ℚ T=n ∧ IsTotallyReal T := by
  obtain ⟨v,mv,iv,dv⟩ := prime_poly 3 n hn
  obtain ⟨z,hz⟩ := prescribe u mu du v mv dv
  obtain ⟨t,f,inj,hf⟩ := roots n z
  obtain ⟨m,d⟩ := shape n t z
  obtain ⟨at2,at3⟩ := hz t
  have irr := at3.symm ▸ iv
  have hi : Irreducible ((poly n t z).map (algebraMap ℤ ℚ)) :=
    m.irreducible_iff_irreducible_map_fraction_map.mp
      (m.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ irr)
  letI := Fact.mk hi
  refine ⟨_,m,d,at2,irr,hi,real_field _ n ((m.natDegree_map _).trans d) f inj ?_⟩
  intro i
  rw [aeval_def,eval₂_map]
  exact hf i

end
end MemoryProofs.GJReal

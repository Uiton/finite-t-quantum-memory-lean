import MemoryProofs.BranchLimit
namespace MemoryProofs.VectorSimplex
open MeasureTheory Filter MemoryProofs.OrderedIntegrals MemoryProofs.MomentEstimates
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def value : (n : ℕ) → ((Fin n → ℝ) → E) → ℝ → E
  | 0,f,_ => f Fin.elim0
  | n+1,f,t => ∫ u in (0:ℝ)..t, value n (fun s => f (Fin.cons u s)) u

omit [CompleteSpace E] in
theorem continuous {Q : Type*} [TopologicalSpace Q] (n : ℕ) (f : Q → (Fin n → ℝ) → E) (t : Q → ℝ)
    (hc : Continuous f.uncurry) (ht : Continuous t) : Continuous fun q => value n (f q) (t q) := by
  induction n generalizing Q with
  | zero => exact hc.comp (continuous_id.prodMk continuous_const)
  | succ n ih =>
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (s := t) _ ht
    apply ih (fun x : Q×ℝ => fun s => f x.1 (Fin.cons x.2 s)) Prod.snd _ continuous_snd
    exact hc.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).finCons (π := fun _ : Fin (n+1) => ℝ) continuous_snd))

omit [CompleteSpace E] in
theorem bound : ∀ n (f : (Fin n → ℝ) → E) {T C : ℝ}, 0≤T → Continuous f →
    (∀ s, Ordered T s → ‖f s‖≤C) → ‖value n f T‖≤coeff T n*C
  | 0,f,T,C,hT,hf,cap => by
    simpa only [value,coeff,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
      using cap Fin.elim0 ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | n+1,f,T,C,hT,hf,cap => by
    have hc := continuous n (fun u s => f (Fin.cons u s)) id
      (hf.comp (continuous_fst.finCons (π := fun _ : Fin (n+1) => ℝ) continuous_snd)) continuous_id
    unfold value
    apply (intervalIntegral.norm_integral_le_integral_norm hT).trans
    calc _ ≤ ∫ u in (0:ℝ)..T, coeff u n*C := by
              apply intervalIntegral.integral_mono_on hT (hc.norm.intervalIntegrable ..)
                ((by unfold coeff; fun_prop : Continuous (fun u : ℝ => coeff u n*C)).intervalIntegrable ..)
              intro u hu
              exact bound n _ hu.1 (hf.comp (continuous_const.finCons (π := fun _ : Fin (n+1) => ℝ) continuous_id))
                (fun s hs => cap _ (cons hu hs))
         _ = _ := by
              unfold coeff; rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,integral_pow]
              simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
                Nat.cast_succ,div_eq_mul_inv,_root_.mul_inv_rev]; ring

theorem scalar (L : E →L[ℝ] ℂ) : ∀ n (f : (Fin n → ℝ) → E) (t : ℝ), Continuous f →
    L (value n f t)=simplex n (fun s => L (f s)) t
  | 0,_,_,_ => rfl
  | n+1,f,t,hf => by
    have hc := continuous n (fun u s => f (Fin.cons u s)) id
      (hf.comp (continuous_fst.finCons (π := fun _ : Fin (n+1) => ℝ) continuous_snd)) continuous_id
    have hi : IntervalIntegrable (fun u => value n (fun s => f (Fin.cons u s)) u) volume 0 t := hc.intervalIntegrable ..
    rw [value,simplex,← L.intervalIntegral_comp_comm hi]
    apply intervalIntegral.integral_congr; intro u _
    exact scalar L n _ _ (hf.comp (continuous_const.finCons (π := fun _ : Fin (n+1) => ℝ) continuous_id))

theorem map {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] (L : E →L[ℝ] D) :
    ∀ n (f : (Fin n → ℝ) → E) (t : ℝ), Continuous f → L (value n f t)=value n (fun s => L (f s)) t
  | 0,_,_,_ => rfl
  | n+1,f,t,hf => by
    have hc := continuous n (fun u s => f (Fin.cons u s)) id
      (hf.comp (continuous_fst.finCons (π := fun _ : Fin (n+1) => ℝ) continuous_snd)) continuous_id
    have hi : IntervalIntegrable (fun u => value n (fun s => f (Fin.cons u s)) u) volume 0 t := hc.intervalIntegrable ..
    rw [value,value,← L.intervalIntegral_comp_comm hi]
    apply intervalIntegral.integral_congr; intro u _
    exact map L n _ _ (hf.comp (continuous_const.finCons (π := fun _ : Fin (n+1) => ℝ) continuous_id))

end
end MemoryProofs.VectorSimplex

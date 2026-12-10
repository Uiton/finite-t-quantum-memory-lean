import MemoryProofs.WickLists
import MemoryProofs.NumberCutoff
import MemoryProofs.ContourLimit

namespace MemoryProofs.Modes
open MemoryProofs.NumberCore MemoryProofs.FreeOscillator MemoryProofs.NumberCutoff
open MemoryProofs.SpectralQuadrature MemoryProofs.ThermalSpectrum
open MemoryProofs.WickLists MemoryProofs.ContourLimit Finset Filter
open scoped Topology BigOperators
noncomputable section

def timed (w : ℝ) (z : ℂ) : Field := (Complex.exp (-z*(w:ℂ)), Complex.exp (z*(w:ℂ)))

theorem timed_contraction {β w : ℝ} (hβ : 0<β) (hw : 0<w) (z t : ℂ) :
    contraction (Real.exp (-β*w)) (timed w z) (timed w t) = bare β (z-t) w := by
  let r := Real.exp (-β*w)
  have hr : r<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have diff : 1-(r:ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr hr.ne'
  have a : Complex.exp (-z*(w:ℂ))*Complex.exp (t*(w:ℂ))=Complex.exp (-(z-t)*(w:ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have b : Complex.exp (z*(w:ℂ))*Complex.exp (-t*(w:ℂ))=Complex.exp ((z-t)*(w:ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  unfold contraction timed bare occupation
  change (_+(r:ℂ)*_*_)/(1-(r:ℂ))=(((r/(1-r)+1:ℝ):ℂ))*_+((r/(1-r):ℝ):ℂ)*_
  rw [a,mul_assoc,b]; push_cast; field_simp

def cellField (β w mass : ℝ) (z : ℂ) : Field := (Real.sqrt (mass/(2*occupation β w+1)):ℂ) • timed w z

theorem cell_covariance {β w m : ℝ} (hβ : 0<β) (hw : 0<w) (hm : 0≤m) (z t : ℂ) :
    contraction (Real.exp (-β*w)) (cellField β w m z) (cellField β w m t) =
      (m:ℂ)*kernel β (z-t) w := by
  let r := Real.exp (-β*w)
  let v := 2*occupation β w+1
  have hr : r<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have ho : 0≤occupation β w := div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hr.le)
  have hv : 0<v := by dsimp [v]; linarith
  let f : ℂ := Real.sqrt (m/v)
  have scale (a b : Field) : contraction r (f • a) (f • b)=f^2*contraction r a b := by
    simp only [contraction,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  change contraction r (f • timed w z) (f • timed w t)=_
  rw [scale,timed_contraction hβ hw,bose_normalization hβ hw,← mul_assoc]
  congr 1
  change ((Real.sqrt (m/v):ℝ):ℂ)^2 * (v:ℂ)=(m:ℂ)
  exact_mod_cast (show (Real.sqrt (m/v))^2*v=m by rw [Real.sq_sqrt (div_nonneg hm hv.le),div_mul_cancel₀ _ hv.ne'])

theorem word_congr_on {A : Type*} (C D : A → A → ℂ) : ∀ n (w : Fin n → A),
    (∀ i j, C (w i) (w j)=D (w i) (w j)) → Wick.word C n w=Wick.word D n w
  | 0,_,_ => rfl
  | 1,_,_ => rfl
  | n+2,w,h => by
    simp only [Wick.word]; apply sum_congr rfl; intro j _
    rw [h]; exact congrArg _ (word_congr_on C D n _ (fun _ _ => h _ _))

variable {J A : Type*} [Fintype J] [DecidableEq J]

/-- Sum every assignment of modes to slots. Each surviving pair has exactly one mode sum. -/
theorem sum_modes (C : J → A → A → ℂ) : ∀ n (w : Fin n → A),
    (∑ a : Fin n → J, Wick.word (independent C) n (fun i => (a i,w i))) =
      Wick.word (fun s t => ∑ j, C j s t) n w
  | 0,_ => by simp [Wick.word]
  | 1,_ => by simp [Wick.word]
  | n+2,w => by
    simp only [Wick.word]; rw [sum_comm]
    apply sum_congr rfl; intro j _
    let u : Fin n → A := fun i => w (j.succAbove i).succ
    let g := fun (a b : J) (t : Fin n → J) =>
      (if a=b then C a (w 0) (w j.succ) else 0)*Wick.word (independent C) n (fun i => (t i,u i))
    rw [show (∑ t : Fin (n+2) → J, independent C (t 0,w 0) (t j.succ,w j.succ) *
        Wick.word (independent C) n (fun i => (t (j.succAbove i).succ,w (j.succAbove i).succ)))=
        ∑ a, ∑ b, ∑ t, g a b t from Wick.pick_two j g]
    simp only [g,← mul_sum,sum_modes C n]
    simp [ite_mul,Finset.sum_ite_eq,Finset.sum_mul,u]

def oscillatorKernel (r : J → ℝ) (s : J → A → Field) :=
  independent (fun j a b => contraction (r j) (s j a) (s j b))

def letters (w : List (J × A)) (j : J) := w.filter (fun p => decide (p.1=j))

/-- Genuine tensor-product thermal words, with relative order kept within each mode. -/
theorem oscillator_product (r : J → ℝ) (hr : ∀ j, 0<r j) (hl : ∀ j, r j<1)
    (s : J → A → Field) (w : List (J × A)) :
    eval (oscillatorKernel r s) w =
    ∏ j, thermal (r j) (word (letters w j).length (fun i => s j ((letters w j).get i).2)) := by
  classical
  rw [independent_product _ Prod.fst (fun a b h => by simp [oscillatorKernel,independent,h])]
  apply prod_congr rfl; intro j _
  let u := letters w j
  have label (i : Fin u.length) : (u.get i).1=j := of_decide_eq_true (List.mem_filter.mp (List.get_mem u i)).2
  rw [oscillator_wick (hr j) (hl j)]
  change Wick.word _ u.length u.get = _
  have e := word_congr_on (oscillatorKernel r s) (fun a b : J × A => contraction (r j) (s j a.2) (s j b.2))
    u.length u.get (fun i k => by simp only [oscillatorKernel,independent,label i,label k,if_true])
  exact e.trans (Wick.naturality (contraction (r j)) (fun a : J × A => s j a.2) _ _)

def finiteTrace (r : ℝ) (k n : ℕ) (w : Fin n → Field) :=
  (∑' i : ℕ, (r:ℂ)^i*compressed k n w i i)/(partition r k:ℂ)

theorem rectangular_words (r : J → ℝ) (hr : ∀ j, 0<r j) (hl : ∀ j, r j<1)
    (s : J → A → Field) (w : List (J × A)) :
    Tendsto (fun k => ∏ j, finiteTrace (r j) k (letters w j).length
      (fun i => s j ((letters w j).get i).2)) atTop (𝓝 (eval (oscillatorKernel r s) w)) := by
  rw [oscillator_product r hr hl s w]
  apply tendsto_finset_prod; intro j _
  rw [oscillator_wick (hr j) (hl j)]
  exact normalized_cutoff (hr j) (hl j) _ _

end
end MemoryProofs.Modes

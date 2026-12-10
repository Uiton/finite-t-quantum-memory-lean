import MemoryProofs.GridBath
import MemoryProofs.GaussianMoments
namespace MemoryProofs.ReservoirSeries
open MemoryProofs.NumberCore MemoryProofs.NumberCutoff MemoryProofs.FreeOscillator
open MemoryProofs.WickLists MemoryProofs.Modes MemoryProofs.CutoffLimit MemoryProofs.GridBath
open MemoryProofs.ThermalSpectrum MemoryProofs.SpectralQuadrature MemoryProofs.PinnedWick
open MeasureTheory Finset Filter
open scoped Topology BigOperators
noncomputable section
variable {J A : Type*} [Fintype J] [DecidableEq J]

def absPair (r : ℝ) (s t : Field) := (‖s.1‖*‖t.2‖+r*‖s.2‖*‖t.1‖)/(1-r)
theorem abs_pair {r : ℝ} (s t : Field) :
    contraction r (absolute s) (absolute t)=(absPair r s t:ℂ) := by simp [contraction,absolute,absPair]
theorem abs_pair_nonneg {r : ℝ} (hr : 0≤r) (hl : r≤1) (s t : Field) : 0≤absPair r s t :=
  div_nonneg (by positivity) (sub_nonneg.mpr hl)

theorem real_word (C : A → A → ℝ) : ∀ n (w : Fin n → A),
    Wick.word (fun a b => (C a b:ℂ)) n w=((Wick.word C n w:ℝ):ℂ)
  | 0,_ => by simp [Wick.word]
  | 1,_ => by simp [Wick.word]
  | n+2,w => by
    simp only [Wick.word,Complex.ofReal_sum,Complex.ofReal_mul,real_word C n]

theorem positive_word (C : A → A → ℝ) (pos : ∀ a b, 0≤C a b) : ∀ n w, 0≤Wick.word C n w
  | 0,_ => by simp [Wick.word]
  | 1,_ => by simp [Wick.word]
  | n+2,w => Finset.sum_nonneg (fun j _ => mul_nonneg (pos ..) (positive_word C pos n _))

/-- This bound sees only ordered pairs that can appear in a contraction. -/
theorem word_bound (C : A → A → ℝ) (pos : ∀ a b, 0≤C a b) {v : ℝ} (hv : 0≤v) :
    ∀ n (w : Fin n → A), (∀ i j, i<j → C (w i) (w j)≤v) → Wick.word C n w≤Wick.moment v n
  | 0,_,_ => le_rfl
  | 1,_,_ => le_rfl
  | n+2,w,h => by
    rw [Wick.word,Wick.moment]
    calc _ ≤ ∑ _ : Fin (n+1), v*Wick.moment v n := by
              exact sum_le_sum (fun j _ => mul_le_mul (h 0 j.succ (Fin.succ_pos _))
                (word_bound C pos hv n _ (fun a b l => h _ _ (Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove j l))))
                (positive_word C pos n _) hv)
         _ = _ := by simp [mul_assoc]

def sumRaw (r : J → ℝ) (s : J → A → Field) (k n : ℕ) (w : Fin n → A) :=
  ∑ a : Fin n → J, rect r s k (List.ofFn fun i => (a i,w i))

theorem sum_raw_bound (r : J → ℝ) (hr : ∀ j, 0<r j) (hl : ∀ j, r j<1)
    (s : J → A → Field) (k n : ℕ) (w : Fin n → A) :
    ‖sumRaw r s k n w‖ ≤ Wick.word (fun a b => ∑ j, absPair (r j) (s j a) (s j b)) n w := by
  let D := fun j a b => absPair (r j) (s j a) (s j b)
  let R := fun (a b : J × A) => if a.1=b.1 then D a.1 a.2 b.2 else 0
  have hR a b : 0≤R a b := by dsimp [R,D]; split_ifs <;> simp [abs_pair_nonneg (hr _).le (hl _).le]
  have ck : oscillatorKernel r (fun j => absolute ∘ s j) = fun a b => (R a b:ℂ) := by
    funext a b; dsimp [oscillatorKernel,ContourLimit.independent,R,D]; split_ifs <;> simp [abs_pair]
  have co : ContourLimit.independent (fun j a b => (D j a b:ℂ)) = fun a b => (R a b:ℂ) := by
    funext a b; dsimp [ContourLimit.independent,R]; split_ifs <;> simp
  have sum := sum_modes (fun j a b => (D j a b:ℂ)) n w
  rw [co] at sum; simp only [real_word,← Complex.ofReal_sum] at sum
  have eq := congrArg Complex.re sum
  simp only [Complex.ofReal_re] at eq
  unfold sumRaw; apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun a _ => rect_bound r hr hl s k (List.ofFn fun i => (a i,w i)))).trans
  simp only [ck,eval_ofFn,real_word,Complex.norm_real,Real.norm_of_nonneg (positive_word R hR ..)]
  exact eq.le

theorem normalized_relation (r : J → ℝ) (hl : ∀ j, r j<1) (s : J → A → Field) (k : ℕ)
    (w : List (J × A)) :
    (∏ j, ((1-r j)⁻¹/partition (r j) k:ℝ)) • rect r s k w =
      ∏ j, finiteTrace (r j) k (letters w j).length (fun i => s j ((letters w j).get i).2) := by
  rw [Complex.real_smul,Complex.ofReal_prod,rect,← prod_mul_distrib]
  apply prod_congr rfl; intro j _
  unfold raw finiteTrace
  have d : ((1-r j:ℝ):ℂ)≠0 := by exact_mod_cast (sub_ne_zero.mpr (hl j).ne')
  push_cast at d ⊢
  rw [div_eq_mul_inv,div_eq_mul_inv]
  rw [mul_assoc, mul_left_comm ((partition (r j) k:ℂ)⁻¹),← mul_assoc,inv_mul_cancel₀ d,one_mul,mul_comm]

theorem raw_grid_relation (ν : Measure ℝ) (β : ℝ) (hβ : 0<β) (m k n : ℕ) (w : Fin n → ℂ) :
    (∏ j, ((1-boltz β m j)⁻¹/partition (boltz β m j) k:ℝ)) •
      sumRaw (boltz β m) (source ν β m) k n w = traceWord ν β m k n w := by
  unfold sumRaw traceWord; rw [Finset.smul_sum]
  exact sum_congr rfl (fun a _ => normalized_relation _ (fun j => Real.exp_lt_one_iff.mpr (by
    have h := freq_pos m j; nlinarith)) _ _ _)

theorem raw_grid_limit (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) (hβ : 0<β) (m n : ℕ) (w : Fin n → ℂ) :
    Tendsto (fun k => sumRaw (boltz β m) (source ν β m) k n w) atTop
      (𝓝 (Wick.word (fun a b => quadrature ν β (a-b) m) n w)) := by
  let r := boltz β m
  let s := source ν β m
  have hr (j : ModesAt m) : 0<r j := Real.exp_pos _
  have hl (j : ModesAt m) : r j<1 := Real.exp_lt_one_iff.mpr (by have h := freq_pos m j; nlinarith)
  have h : (fun a b => quadrature ν β (a-b) m) = (fun a b => ∑ j, contraction (r j) (s j a) (s j b)) :=
    funext fun a => funext fun b => (grid_kernel ν β hβ m a b).symm
  rw [h,← sum_modes]; apply tendsto_finset_sum; intro a _
  have t := rect_limit r hr hl s (List.ofFn (fun i => (a i,w i)))
  rwa [eval_ofFn] at t

theorem abs_source (ν : Measure ℝ) (β : ℝ) (m : ℕ) (j : ModesAt m) (z : ℂ) :
    absolute (source ν β m j z)=source ν β m j (z.re:ℂ) := by
  have hneg : -((z.re:ℝ):ℂ)*(freq m j:ℂ)=((-z.re*freq m j:ℝ):ℂ) := by push_cast; rfl
  have hpos : ((z.re:ℝ):ℂ)*(freq m j:ℂ)=((z.re*freq m j:ℝ):ℂ) := by push_cast; rfl
  let f := Real.sqrt (ν.real (cell m (j.val+1))/(2*occupation β (freq m j)+1))
  have pos : 0≤f := Real.sqrt_nonneg _
  apply Prod.ext
  · change (‖(f:ℂ)*Complex.exp (-z*(freq m j:ℂ))‖:ℂ)=(f:ℂ)*Complex.exp (-((z.re:ℝ):ℂ)*(freq m j:ℂ))
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg pos,Complex.norm_exp,hneg,← Complex.ofReal_exp,← Complex.ofReal_mul]
    simp [Complex.mul_re]
  · change (‖(f:ℂ)*Complex.exp (z*(freq m j:ℂ))‖:ℂ)=(f:ℂ)*Complex.exp (((z.re:ℝ):ℂ)*(freq m j:ℂ))
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg pos,Complex.norm_exp,hpos,← Complex.ofReal_exp,← Complex.ofReal_mul]
    simp [Complex.mul_re]

theorem abs_grid (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) (hβ : 0<β) (m : ℕ) (z t : ℂ) :
    ∑ j, absPair (boltz β m j) (source ν β m j z) (source ν β m j t) =
      (quadrature ν β ((z.re:ℂ)-(t.re:ℂ)) m).re := by
  rw [← grid_kernel ν β hβ]
  simp only [← abs_source ν β m _ z,← abs_source ν β m _ t,abs_pair,Complex.re_sum,Complex.ofReal_re]

/-- p coincident pins and n ordinary insertions in one reservoir have p+n
slots. Their exponential majorant is the previously derived shifted moment. -/
theorem mixed_one (v : ℝ) : ∀ p n, mixed v v v p n=Wick.moment v (p+n)
  | 0,n => by simp [mixed]
  | 1,0 => rfl
  | 1,n+1 => by rw [mixed,show 1+(n+1)=n+2 by omega,Wick.moment]
  | p+2,0 => by simp [mixed,mixed_one v p 0,Wick.moment]
  | p+2,n+1 => by
    rw [mixed,mixed_one v p (n+1),mixed_one v (p+1) n,show p+2+(n+1)=(p+n+1)+2 by omega,Wick.moment]
    rw [show p+(n+1)=p+n+1 by omega,show p+1+n=p+n+1 by omega]; push_cast; ring

end
end MemoryProofs.ReservoirSeries

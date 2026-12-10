import MemoryProofs.FieldBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
namespace MemoryProofs.GaussianUV
open MeasureTheory MemoryProofs.SpectralQuadrature
open scoped BigOperators
noncomputable section

def profile (a c D w : ℝ) := Real.exp (D*w-a*(w-c)^2)
def scale (a c D : ℝ) := Real.exp (D*c+D^2/(4*a))*Real.sqrt (Real.pi/a)

private theorem square {a : ℝ} (ha : 0<a) (c D w : ℝ) :
    profile a c D w = Real.exp (D*c+D^2/(4*a))*Real.exp (-a*(w-(c+D/(2*a)))^2) := by
  unfold profile; rw [← Real.exp_add]; congr 1; field_simp; ring

theorem whole_line {a : ℝ} (ha : 0<a) (c D : ℝ) :
    Integrable (profile a c D) ∧ (∫ w, profile a c D w)=scale a c D := by
  have e := funext (square ha c D)
  rw [e]
  exact ⟨((integrable_exp_neg_mul_sq ha).comp_sub_right _).const_mul _,by
    rw [integral_const_mul,integral_sub_right_eq_self (fun x : ℝ => Real.exp (-a*x^2)),integral_gaussian]; rfl⟩

theorem half_line {a : ℝ} (ha : 0<a) (c D : ℝ) :
    IntegrableOn (profile a c D) (Set.Ioi 0) ∧ (∫ w in Set.Ioi 0, profile a c D w)≤scale a c D := by
  obtain ⟨integr,exactValue⟩ := whole_line ha c D
  exact ⟨integr.integrableOn,(setIntegral_le_integral integr (ae_of_all _ fun _ => (Real.exp_pos _).le)).trans_eq exactValue⟩

theorem bose_upper {β w : ℝ} (hβ : 0<β) (hw : 0<w) :
    0≤occupation β w ∧ occupation β w≤1/(β*w) := by
  let r := Real.exp (-β*w)
  have hl : r<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine ⟨div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hl.le),?_⟩
  change r/(1-r)≤1/(β*w)
  rw [div_le_div_iff₀ (sub_pos.mpr hl) (mul_pos hβ hw)]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (β*w)) (Real.exp_pos (-β*w)).le
  rw [← Real.exp_add,show β*w + -β*w = 0 by ring,Real.exp_zero] at h
  dsimp [r]; nlinarith

def hardware (j a w : ℝ) := j*w*Real.exp (-a*w^2)
def calibrated (β₀ a c w : ℝ) := (1-Real.exp (-β₀*w))*Real.exp (-a*(w-c)^2)/(2*Real.pi)
def weighted (β D : ℝ) (J : ℝ → ℝ) (w : ℝ) := Real.exp (D*w)*(2*occupation β w+1)*J w

private theorem on_half_line {f g : ℝ → ℝ} (m : Measurable f) (hg : IntegrableOn g (Set.Ioi 0))
    (h : ∀ w, 0<w → 0≤f w ∧ f w≤g w) :
    IntegrableOn f (Set.Ioi 0) ∧ (∫ w in Set.Ioi 0, f w)≤∫ w in Set.Ioi 0, g w := by
  have b := (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))).mono (fun w hw => h w hw)
  have int := hg.mono' m.aestronglyMeasurable (b.mono fun w hw => by simpa [Real.norm_of_nonneg hw.1] using hw.2)
  exact ⟨int,integral_mono_ae int hg (b.mono fun _ hw => hw.2)⟩

/-- The fixed Ohmic hardware spectrum; a=1/(2Λ²). The bound applies at every
operating inverse temperature, including reverse widths D=β and D=2β. -/
theorem fixed_hardware {a β j : ℝ} (ha : 0<a) (hβ : 0<β) (hj : 0≤j) (D : ℝ) :
    IntegrableOn (weighted β D (hardware j a)) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi 0, weighted β D (hardware j a) w)≤
      j*(scale a 0 (D+1)+(2/β)*scale a 0 D) := by
  have p := half_line ha 0 (D+1)
  have q := half_line ha 0 D
  let f := weighted β D (hardware j a)
  have bound w (hw : 0<w) : 0≤f w ∧ f w≤j*(profile a 0 (D+1) w+(2/β)*profile a 0 D w) := by
    obtain ⟨ho,up⟩ := bose_upper hβ hw
    have b := mul_le_mul_of_nonneg_right up hw.le
    rw [one_div, mul_inv_rev, mul_comm _ (β⁻¹), mul_assoc,inv_mul_cancel₀ hw.ne',mul_one] at b
    have ew : w≤Real.exp w := by linarith [Real.add_one_le_exp w]
    have eq : profile a 0 (D+1) w=Real.exp w*profile a 0 D w := by
      unfold profile; rw [← Real.exp_add]; congr 1; ring
    have eq' : f w=j*profile a 0 D w*((2*occupation β w+1)*w) := by
      simp [f,weighted,hardware,profile,Real.exp_sub,Real.exp_neg]; ring
    rw [eq,eq']; have hpos : 0≤profile a 0 D w := (Real.exp_pos _).le
    constructor
    · positivity
    · calc _ ≤ j*profile a 0 D w*(Real.exp w+2/β) := mul_le_mul_of_nonneg_left (by simp only [div_eq_mul_inv]; nlinarith [b,ew]) (mul_nonneg hj hpos)
           _ = _ := by ring
  have int := (p.1.add (q.1.const_mul (2/β))).const_mul j
  have out := on_half_line (f := f) (by unfold f weighted hardware occupation; fun_prop) int bound
  refine ⟨out.1,out.2.trans ?_⟩
  simp only [Pi.add_apply]; rw [integral_const_mul,integral_add p.1 (q.1.const_mul (2/β)),integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add p.2 (mul_le_mul_of_nonneg_left q.2 (by positivity))) hj

/-- The displaced-Gaussian spectral density calibrated at β₀ and operated at β.
The two temperatures may differ. -/
theorem calibrated_hardware {a β β₀ : ℝ} (ha : 0<a) (hβ : 0<β) (h₀ : 0≤β₀) (c D : ℝ) :
    IntegrableOn (weighted β D (calibrated β₀ a c)) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi 0, weighted β D (calibrated β₀ a c) w)≤
      ((1+2*β₀/β)/(2*Real.pi))*scale a c D := by
  let k := (1+2*β₀/β)/(2*Real.pi)
  have hk : 0≤k := by dsimp [k]; positivity
  let f := weighted β D (calibrated β₀ a c)
  have bound w (hw : 0<w) : 0≤f w ∧ f w≤k*profile a c D w := by
    obtain ⟨ho,up⟩ := bose_upper hβ hw
    let y := 1-Real.exp (-β₀*w)
    have yp : 0≤y := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have yl : y≤1 := by dsimp [y]; linarith [Real.exp_pos (-β₀*w)]
    have small : y≤β₀*w := by dsimp [y]; linarith [Real.add_one_le_exp (-β₀*w)]
    have charge := mul_le_mul up small yp (by positivity : 0≤1/(β*w))
    have eq : 1/(β*w)*(β₀*w)=β₀/β := by field_simp; ring
    rw [eq] at charge
    have eq' : f w=((2*occupation β w+1)*y/(2*Real.pi))*profile a c D w := by
      simp only [f,weighted,calibrated,profile,y,sub_eq_add_neg,Real.exp_add]; ring_nf
    rw [eq']; constructor
    · have pos : 0≤profile a c D w := (Real.exp_pos _).le; positivity
    · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc (2*occupation β w+1)*y = 2*(occupation β w*y)+y := by ring
           _ ≤ 2*(β₀/β)+1 := add_le_add (mul_le_mul_of_nonneg_left charge (by norm_num)) yl
           _ = _ := by ring
  have q := half_line ha c D
  have out := on_half_line (f := f) (by unfold f weighted calibrated occupation; fun_prop) (q.1.const_mul k) bound
  refine ⟨out.1,out.2.trans ?_⟩
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left q.2 hk

end
end MemoryProofs.GaussianUV

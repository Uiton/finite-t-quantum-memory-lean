import MemoryProofs.NumberCore
import MemoryProofs.Wick
import MemoryProofs.SpectralQuadrature

namespace MemoryProofs.FreeOscillator
open MemoryProofs.NumberCore Finset Polynomial
open scoped BigOperators
noncomputable section

def bracket (B U : Op) := B*U-U*B
private theorem bracket_mul (B U V : Op) :
    bracket B (U*V)=bracket B U*V+U*bracket B V := by simp only [bracket,mul_sub,sub_mul,mul_assoc]; abel

theorem lower_field (s : Field) : bracket lower (field s)=s.2 • (1:Op) := by
  unfold bracket field
  rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,← ccr,smul_sub]
  abel
theorem raise_field (s : Field) : bracket raise (field s)=(-s.1) • (1:Op) := by
  unfold bracket field
  rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,← ccr,smul_sub,neg_smul,neg_smul]
  abel

theorem delete_successor {n : ℕ} (w : Fin (n+2) → Field) (j : Fin (n+1)) :
    word (n+1) (j.succ.removeNth w) = field (w 0)*word n (j.removeNth (Fin.tail w)) := by
  rw [word]
  have tails : Fin.tail (j.succ.removeNth w) = j.removeNth (Fin.tail w) := by
    funext i; change w (j.succ.succAbove i.succ) = w (j.succAbove i).succ
    rw [Fin.succ_succAbove_succ]
  simp [tails,Fin.removeNth,Fin.succ_succAbove_zero]

theorem commute_word (B : Op) (c : Field → ℂ) (hc : ∀ s, bracket B (field s)=c s • 1) :
    ∀ n (w : Fin (n+1) → Field),
    bracket B (word (n+1) w) = ∑ j, c (w j) • word n (j.removeNth w)
  | 0,w => by simpa [word] using hc (w 0)
  | n+1,w => by
    rw [word,bracket_mul,hc,commute_word B c hc,smul_mul_assoc,one_mul,Fin.sum_univ_succ (f := fun j => c (w j) • word (n+1) (j.removeNth w))]
    rw [Fin.removeNth_zero,mul_sum]
    apply congrArg (fun a : Op => c (w 0) • word (n+1) (Fin.tail w) + a)
    apply sum_congr rfl; intro j _
    rw [delete_successor,mul_smul_comm]; rfl

private theorem weight_scale (r : ℝ) (a : ℂ) (U : Op) (n : ℕ) :
    diagWeight r (a • U) n=a*diagWeight r U n := by simp [diagWeight,entry_scale,mul_left_comm]
private theorem weight_sum {ι : Type*} (r : ℝ) (s : Finset ι) (f : ι → Op) (n : ℕ) :
    diagWeight r (∑ i ∈ s, f i) n=∑ i ∈ s, diagWeight r (f i) n := by
  simp [diagWeight,entry,LinearMap.sum_apply,Polynomial.finset_sum_coeff,mul_sum]

private theorem sum_linear {ι : Type*} (r : ℝ) (s : Finset ι) (f : ι → Op)
    (h : ∀ j, Summable (diagWeight r (f j))) :
    Summable (diagWeight r (∑ i ∈ s, f i)) ∧
    thermal r (∑ i ∈ s, f i) = ∑ i ∈ s, thermal r (f i) := by
  have hs := hasSum_sum (s := s) (fun j _ => (h j).hasSum)
  constructor
  · simpa only [funext (weight_sum r s f)] using hs.summable
  · simp only [thermal,weight_sum,hs.tsum_eq,mul_sum]

private theorem lower_eq : field (1,0)=lower := by simp [field]
private theorem raise_eq : field (0,1)=raise := by simp [field]

private theorem both_summable {r : ℝ} (hr : 0<r) (hlt : r<1) (s : Field)
    (n : ℕ) (w : Fin n → Field) :
    Summable (diagWeight r (field s*word n w)) ∧ Summable (diagWeight r (word n w*field s)) := by
  have hs : Growth (field s) := by simpa using growth_append growth_id s
  exact ⟨sum_weight hr hlt (growth_prefix n w _ hs),sum_weight hr hlt (growth_append (growth_word n w) s)⟩

private theorem trace_bracket {r : ℝ} (hr : 0<r) (hlt : r<1) (n : ℕ) (w : Fin (n+1) → Field)
    (B : Op) (c : Field → ℂ) (hc : ∀ s, bracket B (field s)=c s • 1)
    (hs : Summable (diagWeight r (word (n+1) w*B))) :
    thermal r (B*word (n+1) w)-thermal r (word (n+1) w*B) =
      ∑ j, c (w j) * thermal r (word n (j.removeNth w)) := by
  let f := fun j : Fin (n+1) => c (w j) • word n (j.removeNth w)
  have eq := commute_word B c hc n w
  change _-_ = ∑ j, f j at eq
  have sf (j : Fin (n+1)) : Summable (diagWeight r (f j)) := by
    simpa only [f,funext (weight_scale r (c (w j)) (word n (j.removeNth w)))] using
      (sum_weight hr hlt (growth_word n (j.removeNth w))).mul_left (c (w j))
  obtain ⟨ss,tr⟩ := sum_linear r univ f sf
  rw [(sub_eq_iff_eq_add.mp eq),trace_plus ss hs,tr,add_sub_cancel_right]
  simp only [f,trace_scale]

def contraction (r : ℝ) (s t : Field) : ℂ := (s.1*t.2+(r:ℂ)*s.2*t.1)/(1-(r:ℂ))

/-- Exact free thermal expectation on the number core, derived by commuting
one annihilator/creator through the word and cycling its geometric number trace. -/
theorem oscillator_wick {r : ℝ} (hr : 0<r) (hlt : r<1) :
    ∀ n (w : Fin n → Field), thermal r (word n w) = Wick.word (contraction r) n w
  | 0,_ => thermal_id hr hlt
  | 1,w => by
    have z (s : Field) : Summable (diagWeight r (field s)) := by simpa [word] using (both_summable hr hlt s 0 (Fin.elim0)).1
    have a := cycle_lower (r := r) 1 (by simpa [← lower_eq] using z (1,0))
    have b := cycle_raise (r := r) 1 (by simpa [← raise_eq] using z (0,1))
    simp only [one_mul,mul_one] at a b
    have diff : (1:ℂ)-(r:ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr hlt.ne'
    have kill (t : ℂ) (h : t=(r:ℂ)*t) : t=0 := (mul_eq_zero.mp (show (1-(r:ℂ))*t=0 by linear_combination h)).resolve_left diff
    simp only [word,mul_one,Wick.word,field]
    rw [trace_plus (by simpa only [lower_eq,funext (weight_scale r (w 0).1 lower)] using (z (1,0)).mul_left (w 0).1)
      (by simpa only [raise_eq,funext (weight_scale r (w 0).2 raise)] using (z (0,1)).mul_left (w 0).2),trace_scale,trace_scale,kill _ a,kill _ b]
    ring
  | n+2,w => by
    let u := Fin.tail w
    let U := word (n+1) u
    have al := both_summable hr hlt (1,0) (n+1) u
    have cr := both_summable hr hlt (0,1) (n+1) u
    rw [lower_eq] at al
    rw [raise_eq] at cr
    have h₁ := trace_bracket hr hlt n u lower Prod.snd lower_field al.2
    have h₂ := trace_bracket hr hlt n u raise (fun t => -t.1) raise_field cr.2
    rw [cycle_lower _ al.2] at h₁
    have rc := cycle_raise _ cr.1
    have h₃ : (1-(r:ℂ))*thermal r (raise*U) = (r:ℂ)*∑ j, (u j).1*thermal r (word n (j.removeNth u)) := by
      simp only [neg_mul,sum_neg_distrib] at h₂
      change thermal r (raise*U) - thermal r (U*raise) = _ at h₂
      change thermal r (raise*U) = _ at rc
      linear_combination rc - (r:ℂ)*h₂
    change thermal r (field (w 0)*U)=_
    rw [field,add_mul,smul_mul_assoc,smul_mul_assoc]
    have sc (a : ℂ) (D : Op) (sD : Summable (diagWeight r D)) : Summable (diagWeight r (a • D)) := by
      simpa only [funext (weight_scale r a D)] using sD.mul_left a
    rw [trace_plus (sc _ _ al.1) (sc _ _ cr.1),trace_scale,trace_scale,Wick.word]
    have diff : (1:ℂ)-(r:ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr hlt.ne'
    apply (mul_right_inj' diff).mp
    have iden : (1-(r:ℂ))*thermal r (lower*U) = ∑ j, (u j).2*thermal r (word n (j.removeNth u)) := by
      change thermal r (lower*U) - _ = _ at h₁; linear_combination h₁
    calc _ = (w 0).1*((1-(r:ℂ))*thermal r (lower*U))+(w 0).2*((1-(r:ℂ))*thermal r (raise*U)) := by ring
         _ = _ := by
          rw [iden,h₃,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
          apply sum_congr rfl; intro j _
          rw [oscillator_wick hr hlt n (j.removeNth u)]
          let D := Wick.word (contraction r) n (j.removeNth u)
          change (w 0).1 * ((u j).2 * D) + (w 0).2 * ((r:ℂ)*((u j).1*D)) =
            (1-(r:ℂ))*(((w 0).1*(u j).2+(r:ℂ)*(w 0).2*(u j).1)/(1-(r:ℂ))*D)
          field_simp; ring

end
end MemoryProofs.FreeOscillator

import MemoryProofs.OccupationMajorant

namespace MemoryProofs.OccupationLoss
open Finset Filter MemoryProofs.NumberCore MemoryProofs.NumberCutoff MemoryProofs.FreeOscillator
open MemoryProofs.Modes MemoryProofs.OccupationMajorant MemoryProofs.ReservoirSeries
open scoped Topology BigOperators
noncomputable section

theorem wick_mono {A : Type*} (C D : A → A → ℝ) (pos : ∀ i j, 0≤C i j) (cap : ∀ i j, C i j≤D i j) :
    ∀ n w, Wick.word C n w≤Wick.word D n w
  | 0,_ => le_rfl
  | 1,_ => le_rfl
  | n+2,w => by
    simp only [Wick.word]; apply sum_le_sum; intro i _
    exact mul_le_mul (cap ..) (wick_mono C D pos cap n _) (positive_word C pos n _) ((pos ..).trans (cap ..))

theorem wick_scale {A : Type*} (C : A → A → ℝ) (x : ℝ) : ∀ n w,
    Wick.word (fun a b => x^2*C a b) n w=x^n*Wick.word C n w
  | 0,w => by simp [Wick.word]
  | 1,w => by simp [Wick.word]
  | n+2,w => by
    simp only [Wick.word,wick_scale C x n,mul_sum]
    apply sum_congr rfl; intro j _; rw [pow_add]; ring

theorem mass_wick {r : ℝ} (hr : 0<r) (hl : r<1) (n : ℕ) (w : Fin n → Field) :
    mass r n w=Wick.word (absPair r) n w := by
  apply Complex.ofReal_injective
  rw [← abs_full hr hl,← Wick.naturality (contraction r) absolute,← real_word]
  simp only [abs_pair]

private theorem hotter {p : ℝ} (hp : 0<p) (hl : p<1) (s t : Field) :
    absPair p s t≤(2/p)^2*absPair (p*p) s t := by
  let x := ‖s.1‖*‖t.2‖
  let y := ‖s.2‖*‖t.1‖
  have px : 0≤x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have py : 0≤y := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have near : (1+p)*p≤2 := by nlinarith [sq_nonneg (1-p),mul_self_lt_mul_self hp.le hl]
  have smaller : (1+p)*p≤2*p := by nlinarith [mul_lt_mul_of_pos_right hl hp]
  have d : 0<1-p*p := by nlinarith [mul_self_lt_mul_self hp.le hl]
  change (x+p*‖s.2‖*‖t.1‖)/(1-p)≤_ 
  simp only [mul_assoc p ‖s.2‖,absPair,mul_assoc (p*p) ‖s.2‖]
  change (x+p*y)/(1-p)≤(2/p)^2*((x+p*p*y)/(1-p*p))
  have mid : (x+p*y)/(1-p)≤(2/p)*((x+p*p*y)/(1-p*p)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (sub_pos.mpr hl) d]
    rw [show 1-p*p=(1+p)*(1-p) by ring,←mul_assoc (x+p*y)]
    apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hl)).2
    have xy : (x+p*y)*((1+p)*p)≤2*(x+p*p*y) := by
      nlinarith [mul_le_mul_of_nonneg_left near px,mul_le_mul_of_nonneg_left smaller (mul_nonneg hp.le py)]
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    simpa only [mul_assoc] using xy
  apply mid.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) d.le)
  have one : 1≤2/p := (le_div_iff₀ hp).2 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr one) (by positivity : 0≤2/p)]

theorem hotter_mass {p : ℝ} (hp : 0<p) (hl : p<1) (n : ℕ) (w : Fin n → Field) :
    mass p n w≤(2/p)^n*mass (p*p) n w := by
  have lt : p*p<1 := by nlinarith [mul_self_lt_mul_self hp.le hl]
  rw [mass_wick hp hl,mass_wick (mul_pos hp hp) lt,←wick_scale]
  exact wick_mono _ _ (fun _ _ => abs_pair_nonneg hp.le hl.le ..) (hotter hp hl) n w

/-- One-mode relative loss. Only modes carrying an insertion will be charged.
The upper cap permits dominated convergence at small positive frequencies. -/
def loss (n : ℕ) (r : ℝ) (k : ℕ) :=
  min 2 (r^k+4*(2/Real.sqrt r)^n*(Real.sqrt r)^(k-n))

theorem loss_nonneg (n k : ℕ) {r : ℝ} (hr : 0≤r) : 0≤loss n r k := by
  unfold loss; apply le_min (by norm_num); positivity

theorem loss_le_two (n : ℕ) (r : ℝ) (k : ℕ) : loss n r k≤2 := min_le_left _ _

theorem sqrt_range {r : ℝ} (hr : 0<r) (hl : r<1) :
    0<Real.sqrt r ∧ Real.sqrt r<1 ∧ Real.sqrt r*Real.sqrt r=r :=
  ⟨Real.sqrt_pos.mpr hr,by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hr.le hl,Real.mul_self_sqrt hr.le⟩

private theorem raw_tail {p : ℝ} (hp : 0<p) (lt : p<1) (k n : ℕ) (w : Fin n → Field) :
    ‖full (p*p) n w-CutoffLimit.raw (p*p) k n w‖≤4*(2/p)^n*p^(k-n)*mass (p*p) n w := by
  let r := p*p
  have hr : 0<r := mul_pos hp hp
  have hl : r<1 := by dsimp [r]; nlinarith [mul_self_lt_mul_self hp.le lt]
  let a i := diagWeight r (word n w) i
  let c i := (r:ℂ)^i*compressed k n w i i
  let g i := p^i*paths n w i i
  have sg : Summable g := summable_paths hp lt n w
  have sc : Summable c := summable_of_ne_finset_zero (s := range k) (fun i hi => by
    dsimp [c]; rw [outside k n w (by simpa using hi),mul_zero])
  have point (i : ℕ) : ‖a i-c i‖≤(2*p^(k-n))*g i := by
    by_cases h : i+n<k
    · simp only [a,c,inside_exact n w i i k h,diagWeight,sub_self,norm_zero]
      dsimp [g]; have hn := paths_nonneg n w i i; positivity
    · have ord : k-n ≤ i := by omega
      have speed : p^i≤p^(k-n) := pow_le_pow_of_le_one hp.le lt.le ord
      have bound := (norm_sub_le (entry (word n w) i i) (compressed k n w i i)).trans
        (add_le_add (entry_bound n w i i) (path_domination k n w i i))
      change ‖(r:ℂ)^i*entry (word n w) i i-(r:ℂ)^i*compressed k n w i i‖≤_
      rw [← mul_sub,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
      have speed' := mul_le_mul_of_nonneg_left speed (pow_nonneg hp.le i)
      apply (mul_le_mul_of_nonneg_left bound (pow_nonneg hr.le _)).trans
      dsimp only [r,g]; rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right speed' (paths_nonneg n w i i)]
  have sa : Summable a := sum_weight hr hl (growth_word n w)
  have abs := (sa.sub sc).norm
  have estimate := (norm_tsum_le_tsum_norm abs).trans (abs.tsum_le_tsum point (sg.mul_left _))
  rw [tsum_mul_left] at estimate
  change ‖((1-r:ℝ):ℂ)*(∑' i,a i)-((1-r:ℝ):ℂ)*(∑' i,c i)‖≤_
  rw [←mul_sub,← sa.tsum_sub sc,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hl.le)]
  apply (mul_le_mul_of_nonneg_left estimate (sub_nonneg.mpr hl.le)).trans
  have eq : (1-r)*(2*p^(k-n)*∑' i,g i)=2*(1+p)*p^(k-n)*mass p n w := by
    dsimp only [mass,g,r]; ring
  rw [eq]
  have step : 2*(1+p)*p^(k-n)≤4*p^(k-n) :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hp.le _)
  exact (mul_le_mul step (hotter_mass hp lt n w) (mass_nonneg hp.le lt.le n w) (by positivity)).trans_eq (by ring)

theorem difference {r : ℝ} (hr : 0<r) (hl : r<1) {k : ℕ} (hk : 0<k) (n : ℕ) (w : Fin n → Field) :
    ‖finiteTrace r k n w-full r n w‖≤loss n r k*mass r n w := by
  let T := finiteTrace r k n w
  let U := full r n w
  let B := mass r n w
  let p := Real.sqrt r
  obtain ⟨hp,lp,pp⟩ := sqrt_range hr hl
  have t : ‖T‖≤B := finite_bound hr hl hk n w
  have u : ‖U‖≤B := full_bound hr hl n w
  have b : 0≤B := mass_nonneg hr.le hl.le n w
  have raw : CutoffLimit.raw r k n w=((1-r^k:ℝ):ℂ)*T := by
    rw [← partition_eq r k]
    dsimp [T,finiteTrace,CutoffLimit.raw]; push_cast
    have ne : (partition r k:ℂ)≠0 := by exact_mod_cast (partition_pos hr.le hk).ne'
    field_simp
    ring
  have tail := raw_tail hp lp k n w
  rw [pp,raw] at tail
  change ‖T-U‖≤min 2 _*B
  rw [min_mul_of_nonneg _ _ b]
  apply le_min
  · exact (norm_sub_le T U).trans (by linarith)
  · rw [norm_sub_rev] at tail
    have eq : T-U= (r:ℂ)^k*T+(((1-r^k:ℝ):ℂ)*T-U) := by push_cast; ring
    rw [eq]; apply (norm_add_le ..).trans
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    have h := add_le_add (mul_le_mul_of_nonneg_left t (pow_nonneg hr.le k)) tail
    exact h.trans_eq (by dsimp only [p,B]; ring)

theorem loss_mono {r : ℝ} (hr : 0<r) (hl : r<1) (k : ℕ) {n N : ℕ} (len : n≤N) :
    loss n r k≤loss N r k := by
  obtain ⟨p,lt,_⟩ := sqrt_range hr hl
  have d : 1≤2/Real.sqrt r := (le_div_iff₀ p).2 (by linarith)
  unfold loss; apply min_le_min_left; apply add_le_add_left
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d len) (by norm_num))
    (pow_le_pow_of_le_one p.le lt.le (Nat.sub_le_sub_left len k)) (by positivity) (by positivity)

private theorem variable_power {u : ℕ → ℝ} {r : ℝ} {k : ℕ → ℕ} (lim : Tendsto u atTop (𝓝 r))
    (hr : 0<r) (hl : r<1) (cut : Tendsto k atTop atTop) :
    Tendsto (fun i => (u i)^(k i)) atTop (𝓝 0) := by
  let R := (r+1)/2
  have pos : 0<R := by dsimp [R]; linarith
  have small : R<1 := by dsimp [R]; linarith
  have upper := (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le small).comp cut
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [lim.eventually (lt_mem_nhds hr)] with i hi using pow_nonneg hi.le _
  · filter_upwards [lim.eventually (gt_mem_nhds (show r<R by dsimp [R]; linarith)),
        lim.eventually (lt_mem_nhds hr)] with i hi lo using pow_le_pow_left₀ lo.le hi.le _

theorem vanishes (n : ℕ) {u : ℕ → ℝ} {r : ℝ} {k : ℕ → ℕ} (lim : Tendsto u atTop (𝓝 r))
    (hr : 0<r) (hl : r<1) (cut : Tendsto k atTop atTop) :
    Tendsto (fun i => loss n (u i) (k i)) atTop (𝓝 0) := by
  obtain ⟨p,lt,_⟩ := sqrt_range hr hl
  have root := Real.continuous_sqrt.continuousAt.tendsto.comp lim
  have tail : Tendsto (fun i => k i-n) atTop atTop := (tendsto_sub_atTop_nat n).comp cut
  have small := variable_power lim hr hl cut
  have sm := variable_power root p lt tail
  have scale := ((tendsto_const_nhds (x := (4:ℝ))).mul (((tendsto_const_nhds (x := (2:ℝ))).div root p.ne').pow n)).mul sm
  have h := (tendsto_const_nhds (x := (2:ℝ))).min (small.add scale)
  simpa only [mul_zero,add_zero,min_eq_right (by norm_num : (0:ℝ)≤2)] using h

end
end MemoryProofs.OccupationLoss

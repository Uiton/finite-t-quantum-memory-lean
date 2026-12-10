import MemoryProofs.VectorSimplex
import MemoryProofs.ThermalUnitary
import MemoryProofs.DoubledSpectrum

namespace MemoryProofs.GaussianVectors
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.RealProgram
open MemoryProofs.ThermalHistories MemoryProofs.ThermalRepresentation MemoryProofs.EntireWeights
open MemoryProofs.TensorReservoir MemoryProofs.ContourLimit MemoryProofs.WickLists
open scoped Matrix.L2OpNorm Topology InnerProductSpace BigOperators Kronecker
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
abbrev RWord (J : Type*) := List (J×ℝ)
def complexWord (w : RWord J) : Word J := w.map fun x => (x.1,phase x.2)
def pureOps (X : Mat S) (w : RWord J) : List (Op S J) := .spin X::w.map (fun x => .field x.1 x.2)
def bra (b : Bath J) (X : Mat S) (w : RWord J) : Space S b := ket b (dagger (pureOps X w))

omit [Fintype J] [DecidableEq J] in
theorem dagger_invol (p : List (Op S J)) : dagger (dagger p)=p := by
  have h : Function.Involutive (adjOp (S := S) (J := J)) := fun x => by cases x <;> simp [adjOp]
  simp [dagger,List.map_reverse,List.map_map,Function.comp_def,h]

omit [Fintype J] [DecidableEq J] in
theorem pure_length (X : Mat S) (w : RWord J) : RealProgram.length (pureOps X w)=0 := by
  have e : ∀ v : RWord J, ((v.map (fun x => Op.field (S := S) x.1 x.2)).map shift).sum=0 := by
    intro v; induction v with
    | nil => rfl
    | cons _ _ h => simpa only [List.map_cons,List.sum_cons,shift,zero_add] using h
  simp only [pureOps,RealProgram.length,List.map_cons,List.sum_cons,shift,zero_add,e]

variable (b : Bath J)
theorem test (X : Mat S) (w : RWord J) (p : List (Op S J)) :
    inner (𝕜 := ℂ) (bra b X w) (ket b p)=value b.μ b.β 0 p X (complexWord w) := by
  have f (w : RWord J) (u : Word J) :
      value b.μ b.β 0 (w.map (fun x => Op.field (S := S) x.1 x.2)++p) X u=value b.μ b.β 0 p X (u++complexWord w) := by
    induction w generalizing u with
    | nil => simp [complexWord]
    | cons x w ih =>
      simp only [List.map_cons,List.cons_append,value,shift,add_zero,stepValue,prependTest,Matrix.mul_one,zero_add,ih,
        complexWord,List.append_assoc,List.cons_append,List.nil_append]
  rw [bra,overlap,MemoryProofs.ThermalRepresentation.kernel,reversed_length,pure_length,neg_zero,dagger_invol]
  simp only [pureOps,List.cons_append,value,stepValue,shift,zero_add,prependTest,Matrix.one_mul,List.nil_append,f]

def times {Q : Type*} [TopologicalSpace Q] (v : List (J×C(Q,ℝ))) (x : Q) : RWord J := v.map fun z => (z.1,z.2 x)

omit [Fintype J] in
theorem free_word_cont {Q : Type*} [TopologicalSpace Q] (v : List (J×C(Q,ℝ))) :
    Continuous fun x => eval (independent (TensorReservoir.kernel b.μ b.β id)) (complexWord (times v x)) := by
  let F := fun (i j : J×C(Q,ℝ)) (x : Q) =>
    independent (TensorReservoir.kernel b.μ b.β id) (i.1,phase (i.2 x)) (j.1,phase (j.2 x))
  have pair (i j : J×C(Q,ℝ)) : Continuous (F i j) := by
    by_cases h : i.1=j.1
    · simp only [F,independent,h,if_true,TensorReservoir.kernel,id_eq]
      have sub (s t : ℝ) : phase (s-t)=phase s-phase t := by simp [phase,sub_mul]
      simp_rw [← sub]
      exact (DoubledSpectrum.continuous_time (b.μ j.1) b.beta_pos.le (b.support j.1)).comp (i.2.continuous.sub j.2.continuous)
    · simp only [F,independent,h,if_false,autoParam]; exact continuous_const
  let rec recu : ∀ n (a : Fin n → J×C(Q,ℝ)), Continuous (fun x => Wick.word (fun i j => F i j x) n a)
    | 0,_ => continuous_const
    | 1,_ => continuous_const
    | n+2,a => continuous_finset_sum _ fun i _ => (pair _ _).mul (recu n (fun k => a (i.succAbove k).succ))
  have eq (x : Q) : eval (independent (TensorReservoir.kernel b.μ b.β id)) (complexWord (times v x))=
      Wick.word (fun i j => F i j x) v.length v.get := by
    let f : J×C(Q,ℝ) → J × ℂ := fun i => (i.1,phase (i.2 x))
    have h : complexWord (times v x)=List.ofFn (f ∘ v.get) := by
      simp only [complexWord,times,List.map_map]; change v.map f=List.ofFn (f ∘ v.get)
      rw [← List.map_ofFn,List.ofFn_get]
    rw [h,eval_ofFn]; exact (Wick.naturality _ f _ _).symm
  simp_rw [eq]; exact recu _ _

theorem gram_pure (X Y : Mat S) (w u : RWord J) :
    inner (𝕜 := ℂ) (bra b X w) (bra b Y u)=(X*Yᴴ).trace*
      eval (independent (TensorReservoir.kernel b.μ b.β id)) (complexWord (w++u.reverse)) := by
  let f (v : RWord J) : List (Op S J) := v.map fun x => .field x.1 x.2
  have adj : dagger (pureOps Y u)=f u.reverse++[.spin Yᴴ] := by simp [dagger,pureOps,f,List.map_reverse,List.map_map,Function.comp_def,adjOp]
  rw [show bra b Y u=ket b (dagger (pureOps Y u)) from rfl,test,adj]
  have e (v : RWord J) (a : Word J) : value b.μ b.β 0 (f v++[.spin Yᴴ]) X a=
      (X*Yᴴ).trace*eval (independent (TensorReservoir.kernel b.μ b.β id)) (a++complexWord v) := by
    induction v generalizing a with
    | nil => simp [f,value,stepValue,prependTest,shift,complexWord,vacuum]
    | cons x v ih =>
      simp only [f,List.map_cons,List.cons_append,value,shift,stepValue,prependTest,Matrix.mul_one,zero_add,add_zero]
      rw [ih]; simp [complexWord]
  rw [e]; simp [complexWord]

theorem norm_bound (a : ℝ) (ha : 0<a) : ∃ C : ℝ, 0≤C ∧ ∀ X : Mat S, ∀ w : RWord J,
    ‖bra b X w‖≤‖X‖*C*weight a w.length := by
  obtain ⟨C,hC,cap⟩ := (ThermalTests.identity (S := S) b.μ b.beta_pos b.nonneg b.mass b.support b.anchor).bound (a/2) (by positivity)
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro X w
  let u := complexWord (w++w.reverse)
  have hw : strip b.β u := by
    apply RealProgram.append_real (w := []) b.beta_pos.le (by simp [strip])
    intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; simp [phase_re]
  have lim := (ThermalTests.identity (S := S) b.μ b.beta_pos b.nonneg b.mass b.support b.anchor).converges (X*Xᴴ) u hw
  have hb := le_of_tendsto lim.norm (Eventually.of_forall (fun d => cap d (X*Xᴴ) u hw))
  have hg := gram_pure b X X w w
  have eq : ‖bra b X w‖^2=‖vacuum b.μ b.β (X*Xᴴ) u‖ := by
    change _=‖(X*Xᴴ).trace*eval _ (complexWord (w++w.reverse))‖
    rw [← hg,inner_self_eq_norm_sq_to_K]; simp
  rw [← eq] at hb
  have m := EntireWeights.add (show 0≤a/2 by positivity) w.length w.length
  simp only [show 2*(a/2)=a by ring] at m
  have ln : u.length=w.length+w.length := by simp [u,complexWord]
  rw [ln] at hb
  have sp : ‖X*Xᴴ‖≤‖X‖^2 := by simpa [pow_two,Matrix.l2_opNorm_conjTranspose] using norm_mul_le X Xᴴ
  have h := hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right sp hC) m (EntireWeights.nonneg (by positivity) _) (by positivity))
  have p := Real.mul_self_sqrt hC
  have cap0 := EntireWeights.nonneg ha.le w.length
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (mul_nonneg (mul_nonneg (norm_nonneg X) (Real.sqrt_nonneg C)) cap0)
  exact h.trans_eq (calc
    _ = ‖X‖^2*(√C*√C)*(weight a w.length*weight a w.length) := by rw [p]
    _ = _ := by ring)

theorem bra_cont {Q : Type*} [TopologicalSpace Q] (X : C(Q,Mat S)) (w : List (J×C(Q,ℝ))) :
    Continuous fun x => bra b (X x) (times w x) := by
  rw [continuous_iff_continuousAt]; intro x
  apply (Metric.tendsto_nhds).mpr; intro ε hε
  let Y : C(Q,Mat S) := ContinuousMap.const Q (X x)
  let constw : List (J×C(Q,ℝ)) := w.map fun z => (z.1,ContinuousMap.const Q (z.2 x))
  have cw (t : Q) : times constw t=times w x := by simp [constw,times,List.map_map,Function.comp_def]
  have h (U V : C(Q,Mat S)) (v z : List (J×C(Q,ℝ))) :
      Continuous (fun t => inner (𝕜 := ℂ) (bra b (U t) (times v t)) (bra b (V t) (times z t))) := by
    simp only [gram_pure]
    have cc := free_word_cont b (v++z.reverse)
    simp only [times,List.map_append,List.map_reverse] at cc
    exact (U.continuous.mul V.continuous.matrix_conjTranspose).matrix_trace.mul cc
  have cc := ((h X X w w).sub (h X Y w constw)).sub ((h Y X constw w).sub (h Y Y constw constw))
  have c := Complex.continuous_re.comp cc
  simp only [Function.comp_def,cw,ContinuousMap.const_apply,Y,← inner_sub_right,← inner_sub_left,← norm_sq_eq_re_inner] at c
  let d (q : Q) := bra b (X q) (times w q)-bra b (X x) (times w x)
  change Continuous (fun q => (inner (𝕜 := ℂ) (d q) (d q)).re) at c
  have exactNorm (q : Q) : (inner (𝕜 := ℂ) (d q) (d q)).re=‖d q‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  simp_rw [exactNorm] at c
  have atx := c.continuousAt (x := x)
  have ev := atx.tendsto.eventually (gt_mem_nhds (show ‖bra b (X x) (times w x)-bra b (X x) (times w x)‖^2<ε^2 by simpa using sq_pos_of_pos hε))
  filter_upwards [ev] with q hq
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le hq

end
end MemoryProofs.GaussianVectors

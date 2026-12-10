import MemoryProofs.ThermalSynthesis

namespace MemoryProofs.ContinuumDynamics
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.RealProgram
open MemoryProofs.ThermalRepresentation MemoryProofs.ThermalHistories MemoryProofs.ThermalSynthesis
open MemoryProofs.GaussianVectors MemoryProofs.VectorBranch MemoryProofs.ContourBranch MemoryProofs.BathFrames
open scoped Matrix.L2OpNorm InnerProductSpace Topology BigOperators
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable {P : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
variable (b : Bath J)

def probe (y : Space S b) : polynomial S b →L[ℝ] ℂ :=
  (Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ y).restrictScalars ℝ)).comp
    (((polynomial S b).restrictScalars ℝ).subtypeL)

theorem probe_apply (y : Space S b) (v : polynomial S b) : probe b y v=inner (𝕜 := ℂ) (v:Space S b) y := by
  change star (inner (𝕜 := ℂ) y (v:Space S b))=_; exact inner_conj_symm _ _

omit [CompactSpace P] [Nonempty P] in
theorem act_probe (D : Driver P S J) (F : Model P S J (polynomial S b)) (h : Regular F)
    (p : P) (y : Space S b) (v : Value S J) (matchF : ∀ X w, probe b y (F p X w)=v X (complexWord w))
    (realTime : ∀ t, ((D.branch p).time t).re=0) (X : Mat S) (w : RWord J) :
    probe b y (act D F p X w)=integrate (D.branch p) v X (complexWord w) := by
  have eqw {n : ℕ} (l : Fin n → J) (s : Fin n → ℝ) :
      complexWord (w++extra D p l s)=complexWord w++fields (D.branch p) l s := by
    unfold complexWord; rw [List.map_append]; congr 1
    simp only [extra,List.map_ofFn,Function.comp_def,phase_im _ (realTime _),fields]
  rw [act,(probe b y).map_tsum (sums D F h p X w),integrate, D.duration]
  apply tsum_congr; intro n
  rw [grade,map_sum]; apply sum_congr rfl; intro l _
  rw [VectorSimplex.scalar _ _ _ _ (constant_sample D F h p X w l)]
  simp only [integrand,matchF,eqw]

/-- A finite succession of interaction-picture Dyson operators has a norm-convergent
vector in the closure of the Gaussian polynomials. Every real probe of this vector
is the microscopic contour already obtained from the joint finite-volume limit. -/
theorem agreement (l : List (Piece P S J)) (p : P) (q : List (Op S J)) (a : C(P,ℝ))
    (endTime : phase (a p)+RealProgram.length (l.map (inst p))=0) (X : Mat S) (w : RWord J) :
    probe b (ket b q) (run (seed b) a l p X w)=value b.μ b.β (phase (a p)) (l.map (inst p)++q) X (complexWord w) := by
  induction l generalizing a X w with
  | nil =>
    simp only [List.map_nil,RealProgram.length,List.sum_nil,add_zero] at endTime
    simp only [List.map_nil,List.nil_append,endTime,run,probe_apply,seed,test]
  | cons o l ih =>
    have deltaEq : phase (delta o p)=shift (inst p o) := by cases o <;> simp [delta,inst,shift,phase_neg,phase]
    have nxt : phase ((a+delta o) p)+RealProgram.length (l.map (inst p))=0 := by
      change (phase (a p+delta o p))+_=0; rw [phase_add,deltaEq,add_assoc]
      exact endTime
    have layer := ih (a+delta o) nxt
    have reg := run_regular (seed b) (seed_regular b) (a+delta o) l
    simp only [List.map_cons,List.cons_append,value,run]
    cases o with
    | spin Y =>
      simpa only [ThermalSynthesis.insert,prepend,inst,stepValue,prependTest,delta,shift,add_zero,times,List.map_nil,List.append_nil] using layer (X*Y p) w
    | field j t =>
      have e := layer (X*1) (w++[(j,(a+t) p)])
      simpa only [ThermalSynthesis.insert,prepend,inst,stepValue,prependTest,delta,shift,add_zero,times,List.map_nil,List.map_cons,
        ContinuousMap.const_apply,ContinuousMap.add_apply,complexWord,List.map_append,phase_add] using e
    | hold H t =>
      let D := makeDriver a t H
      let F := run (seed b) (a+delta (Piece.hold H t)) l
      let v := value b.μ b.β (phase ((a+delta (Piece.hold H t)) p)) (l.map (inst p)++q)
      have realTime (s : ℝ) : ((D.branch p).time s).re=0 := by
        simp [D,makeDriver,rotated,phase,Complex.mul_re]
      have pr := act_probe b D F reg p (ket b q) v layer realTime (X*spinHeat t H p) w
      have sh : phase ((a+delta (Piece.hold H t)) p)=phase (a p)+shift (inst p (Piece.hold H t)) := by
        change phase (a p + -t p)=_; rw [phase_add,phase_neg]; rfl
      simpa only [ThermalSynthesis.insert,prepend,times,List.map_nil,List.append_nil,inst,stepValue,prependTest,D,F,v,sh,spinHeat,
        ContinuousMap.coe_mk,makeDriver] using pr

def synthesize (l : List (Piece P S J)) (p : P) : polynomial S b :=
  run (seed b) (offset l) (mirror l) p 1 []

theorem realization (l : List (Piece P S J)) (p : P) :
    ((synthesize b l p : polynomial S b):Space S b)=ket b (l.map (inst p)) := by
  let v : Space S b := synthesize b l p
  let z := ket b (l.map (inst p))
  have eq (q : List (Op S J)) : inner (𝕜 := ℂ) v (ket b q)=inner (𝕜 := ℂ) z (ket b q) := by
    have endTime : phase (offset l p)+RealProgram.length ((mirror l).map (inst p))=0 := by
      rw [offset_phase,mirror_inst,reversed_length,add_neg_cancel]
    have h := agreement b (mirror l) p q (offset l) endTime 1 []
    simpa only [v,z,synthesize,probe_apply,overlap,MemoryProofs.ThermalRepresentation.kernel,offset_phase,
      mirror_inst,complexWord,List.map_nil] using h
  have full : innerSL ℂ v=innerSL ℂ z := by
    apply CyclicActions.ext_ket (gram S b); exact eq
  exact ext_inner_right ℂ (fun y => congrArg (fun f : Space S b →L[ℂ] ℂ => f y) full)

theorem vector_cont (l : List (Piece P S J)) : Continuous fun p => ket b (l.map (inst p)) := by
  have c := (run_regular (seed b) (seed_regular b) (offset l) (mirror l)).varies P (ContinuousMap.id P) (ContinuousMap.const P 1) []
  have u := continuous_subtype_val.comp c
  change Continuous (fun p => (synthesize b l p : Space S b)) at u
  simpa only [realization] using u

theorem polynomial_total : polynomial S b=⊤ := by
  have k (q : List (Op S J)) : ket b q∈polynomial S b := by
    let l := q.map (freeze (P := Unit))
    have e : l.map (inst ())=q := by
      have z (o : Op S J) : inst () (freeze o)=o := by cases o <;> rfl
      simp [l,List.map_map,Function.comp_def,z]
    rw [← e,← realization]; exact (synthesize b l ()).property
  apply top_unique
  have d := CyclicHilbert.dense (gram S b)
  have c : IsClosed ((polynomial S b):Set (Space S b)) := Submodule.isClosed_topologicalClosure _
  intro x _
  refine d.induction_on (p := fun z => z∈polynomial S b) x c ?_
  intro v
  simp only [Finsupp.linearCombination_apply,Finsupp.sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (k i)

end
end MemoryProofs.ContinuumDynamics

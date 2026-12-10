import MemoryProofs.VectorBranch

namespace MemoryProofs.ThermalSynthesis
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.EntireWeights
open MemoryProofs.GaussianVectors MemoryProofs.VectorBranch MemoryProofs.RealProgram MemoryProofs.BathFrames
open MemoryProofs.ThermalRepresentation MemoryProofs.ThermalHistories MemoryProofs.ContourBranch MemoryProofs.BranchExpansion
open scoped Matrix.L2OpNorm InnerProductSpace Topology BigOperators
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable {P : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def polynomial (S : Type*) [Fintype S] [DecidableEq S] (b : Bath J) : Submodule ℂ (Space S b) :=
  (Submodule.span ℂ (Set.range (fun z : Mat S×RWord J => bra b z.1 z.2))).topologicalClosure
instance (b : Bath J) : CompleteSpace (polynomial S b) := Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe

def seed (b : Bath J) : Model P S J (polynomial S b) := fun _ X w =>
  ⟨bra b X w,Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(X,w),rfl⟩)⟩

omit [CompactSpace P] [Nonempty P] in
theorem seed_regular (b : Bath J) : Regular (seed (P := P) (S := S) b) where
  bound a ha := by obtain ⟨C,hC,q⟩ := norm_bound (S := S) b a ha; exact ⟨C,hC,fun _ => q⟩
  varies Q _ p X w := (bra_cont b X w).subtype_mk _

def prepend (Y : C(P,Mat S)) (v : List (J×C(P,ℝ))) (F : Model P S J E) : Model P S J E :=
  fun p X w => F p (X*Y p) (w++times v p)

omit [Fintype J] [DecidableEq J] [NormedSpace ℝ E] [CompleteSpace E] in
theorem prepend_regular (Y : C(P,Mat S)) (v : List (J×C(P,ℝ))) (F : Model P S J E)
    (h : Regular F) : Regular (prepend Y v F) := by
  obtain ⟨p₀,_,hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty Y.continuous.norm.continuousOn
  constructor
  · intro a ha; obtain ⟨C,hC,cap⟩ := h.bound (a/2) (by positivity)
    refine ⟨‖Y p₀‖*C*weight a v.length,mul_nonneg (mul_nonneg (norm_nonneg _) hC) (nonneg ha.le _),?_⟩
    intro p X w
    have s := cap p (X*Y p) (w++times v p)
    simp only [List.length_append,times,List.length_map] at s
    have sp := (norm_mul_le X (Y p)).trans (mul_le_mul_of_nonneg_left (hm (Set.mem_univ p)) (norm_nonneg X))
    have e := EntireWeights.add (show 0≤a/2 by positivity) w.length v.length
    rw [show 2*(a/2)=a by ring] at e
    exact s.trans ((mul_le_mul (mul_le_mul_of_nonneg_right sp hC) e (nonneg (by positivity) _) (by positivity)).trans_eq (by ring))
  · intro Q _ p X w
    let M : C(Q,Mat S) := ⟨_,X.continuous.mul (Y.continuous.comp p.continuous)⟩
    have cv := h.varies Q p M (w++pull v p)
    have eq (q : Q) : times (w++pull v p) q=times w q++times v (p q) := by
      change (w++pull v p).map _=_; rw [List.map_append]; exact congrArg (times w q++·) (pull_at v p q)
    simpa only [eq,M,ContinuousMap.coe_mk,prepend] using cv

inductive Piece (P S J : Type*) [TopologicalSpace P] [Fintype S] [DecidableEq S] where
  | spin (X : C(P,Mat S))
  | field (j : J) (t : C(P,ℝ))
  | hold (H : Device S J) (t : C(P,ℝ))
def inst (p : P) : Piece P S J → Op S J
  | .spin X => .spin (X p)
  | .field j t => .field j (t p)
  | .hold H t => .evolve H (t p)
def delta : Piece P S J → C(P,ℝ)
  | .hold _ t => -t
  | _ => 0
def offset (p : List (Piece P S J)) : C(P,ℝ) := (p.map delta).sum
def freeze : Op S J → Piece P S J
  | .spin X => .spin (ContinuousMap.const _ X)
  | .field j t => .field j (ContinuousMap.const _ t)
  | .evolve H t => .hold H (ContinuousMap.const _ t)
def adjointPiece : Piece P S J → Piece P S J
  | .spin X => .spin ⟨_,X.continuous.matrix_conjTranspose⟩
  | .field j t => .field j t
  | .hold H t => .hold H (-t)
def mirror (p : List (Piece P S J)) := (p.map adjointPiece).reverse

theorem phase_cont : Continuous phase := by unfold phase; fun_prop
theorem im_phase (t : ℝ) : (phase t).im=t := by simp [phase]
theorem phase_im (z : ℂ) (h : z.re=0) : phase z.im=z := by apply Complex.ext <;> simp [phase_re,h,im_phase]
omit [Fintype J] [DecidableEq J] [CompactSpace P] [Nonempty P] in
theorem offset_phase (q : P) (l : List (Piece P S J)) : phase (offset l q)=RealProgram.length (l.map (inst q)) := by
  induction l with
  | nil => simp [offset,RealProgram.length,phase]
  | cons o l ih =>
    have d : phase (delta o q)=shift (inst q o) := by cases o <;> simp [delta,inst,shift,phase_neg,phase]
    change phase (delta o q+offset l q)=shift (inst q o)+RealProgram.length (l.map (inst q)); rw [phase_add,d,ih]

omit [Fintype J] [DecidableEq J] [CompactSpace P] [Nonempty P] in
theorem mirror_inst (q : P) (l : List (Piece P S J)) : (mirror l).map (inst q)=dagger (l.map (inst q)) := by
  simp only [mirror,dagger,List.map_reverse,List.map_map]; congr 2; funext o
  cases o <;> rfl

def makeDriver (a t : C(P,ℝ)) (H : Device S J) : Driver P S J where
  branch q := rotated H.spin H.coupling (phase (a q)-phase (t q)) (-phase (t q)) 1 (by norm_num)
  duration _ := rfl
  spin j := by
    have h : Continuous (fun u : P×ℝ => (u.2:ℂ)*(-phase (t u.1))) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul ((phase_cont.comp (t.continuous.comp continuous_fst)).neg)
    exact (((heat_cont H.spin).comp h.neg).mul (((phase_cont.comp (t.continuous.comp continuous_fst)).neg).smul continuous_const)).mul ((heat_cont H.spin).comp h)
  time := by
    change Continuous (fun u : P×ℝ => (phase (a u.1)-phase (t u.1)-(u.2:ℂ)*(-phase (t u.1))).im)
    exact Complex.continuous_im.comp (((phase_cont.comp (a.continuous.comp continuous_fst)).sub (phase_cont.comp (t.continuous.comp continuous_fst))).sub
      ((Complex.continuous_ofReal.comp continuous_snd).mul (phase_cont.comp (t.continuous.comp continuous_fst)).neg))
  cap := by
    let B := fun q => rotated H.spin H.coupling (phase (a q)-phase (t q)) (-phase (t q)) 1 (by norm_num)
    have cont (j : J) : Continuous (fun u : P×ℝ => (B u.1).spin j u.2) := by
      have h : Continuous (fun u : P×ℝ => (u.2:ℂ)*(-phase (t u.1))) := (Complex.continuous_ofReal.comp continuous_snd).mul (phase_cont.comp (t.continuous.comp continuous_fst)).neg
      exact (((heat_cont H.spin).comp h.neg).mul ((phase_cont.comp (t.continuous.comp continuous_fst)).neg.smul continuous_const)).mul ((heat_cont H.spin).comp h)
    let A : Set (P×ℝ) := Set.univ ×ˢ Set.Icc 0 1
    have c : IsCompact A := isCompact_univ.prod isCompact_Icc
    have ne : A.Nonempty := Set.univ_nonempty.prod (Set.nonempty_Icc.mpr (by norm_num))
    choose z _ hz using fun j => c.exists_isMaxOn ne (cont j).norm.continuousOn
    refine ⟨∑ j, ‖(B (z j).1).spin j (z j).2‖,sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
    intro p j s hs
    exact (hz j (show (p,s)∈A from ⟨Set.mem_univ _,hs⟩)).trans (single_le_sum (fun i _ => norm_nonneg _) (mem_univ j))

def spinHeat (t : C(P,ℝ)) (H : Device S J) : C(P,Mat S) := ⟨_,(heat_cont H.spin).comp (phase_cont.comp t.continuous).neg⟩
def insert (a : C(P,ℝ)) (o : Piece P S J) (F : Model P S J E) : Model P S J E :=
  match o with
  | .spin X => prepend X [] F
  | .field j t => prepend (ContinuousMap.const _ 1) [(j,a+t)] F
  | .hold H t => prepend (spinHeat t H) [] (act (makeDriver a t H) F)

def run (F : Model P S J E) (a : C(P,ℝ)) : List (Piece P S J) → Model P S J E
  | [] => F
  | o::l => insert a o (run F (a+delta o) l)

omit [DecidableEq J] in
theorem run_regular (F : Model P S J E) (h : Regular F) (a : C(P,ℝ)) (l : List (Piece P S J)) :
    Regular (run F a l) := by
  induction l generalizing a with
  | nil => exact h
  | cons o l ih =>
    cases o with
    | spin _ => exact prepend_regular _ _ _ (ih _)
    | field _ _ => exact prepend_regular _ _ _ (ih _)
    | hold _ _ => exact prepend_regular _ _ _ (regular _ _ (ih _))

end
end MemoryProofs.ThermalSynthesis

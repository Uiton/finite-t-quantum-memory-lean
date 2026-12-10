import MemoryProofs.BathFrames
import MemoryProofs.BranchLimit

namespace MemoryProofs.RealProgram
open Matrix Finset MeasureTheory Filter MemoryProofs.Thermal MemoryProofs.ThermalTests MemoryProofs.BathFrames
open MemoryProofs.BranchExpansion MemoryProofs.ContourBranch MemoryProofs.TensorDynamics
open scoped Kronecker Matrix.L2OpNorm Topology BigOperators
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

def phase (t : ℝ) : ℂ := (t:ℂ)*Complex.I
theorem phase_re (t : ℝ) : (phase t).re=0 := by simp [phase]

structure Device (S J : Type*) [Fintype S] [DecidableEq S] where
  spin : Mat S
  coupling : J → Mat S
  spinHerm : spin.IsHermitian
  couplingHerm : ∀ j, (coupling j)ᴴ=coupling j

inductive Op (S J : Type*) [Fintype S] [DecidableEq S] where
  | spin (X : Mat S)
  | field (j : J) (t : ℝ)
  | evolve (H : Device S J) (t : ℝ)

def shift : Op S J → ℂ
  | .evolve _ t => -phase t
  | _ => 0
def length (l : List (Op S J)) := (l.map shift).sum
omit [Fintype J] [DecidableEq J] in
theorem shift_re (o : Op S J) : (shift o).re=0 := by cases o <;> simp [shift,phase_re]

variable (μ : J → Measure ℝ) (β : ℝ)
def matrix (d : Cut) : Op S J → Mat (S × Box J d)
  | .spin X => system _ X
  | .field j t => reservoir S (PhysicalBank.insertion μ β d.1 (d.2+1) j (phase t))
  | .evolve H t => heat (GibbsExhaustion.joint H.spin H.coupling μ β d.1 (d.2+1)) (-phase t)

def physical (d : Cut) (l : List (Op S J)) := (l.map (matrix μ β d)).prod

def step (a : ℂ) (d : Cut) : Op S J → Mat (S × Box J d)
  | .spin X => system _ X
  | .field j t => reservoir S (PhysicalBank.insertion μ β d.1 (d.2+1) j (a+phase t))
  | .evolve H t => frame H.spin H.coupling μ β d a (-phase t) 1

def dressed (d : Cut) (a : ℂ) : List (Op S J) → Mat (S × Box J d)
  | [] => 1
  | o::l => step μ β a d o*dressed d (a+shift o) l

theorem step_eq (a : ℂ) (d : Cut) (o : Op S J) : step μ β a d o=
    boost S J d a*matrix μ β d o*boost S J d (-(a+shift o)) := by
  cases o with
  | spin X =>
    change system _ X=boost S J d a*system _ X*boost S J d (-(a+0))
    have co : boost S J d a*system (Box J d) X=system (Box J d) X*boost S J d a :=
      (independent X (heat (PhysicalBank.free J d.1 (d.2+1)) a)).symm.eq
    rw [add_zero,co,
      Matrix.mul_assoc,boost_add,add_neg_cancel,boost_zero,Matrix.mul_one]
  | field j t =>
    simp only [step,shift,matrix,boost,add_zero,← map_mul,translate_field]
  | evolve H t => simp [step,shift,matrix,frame]

theorem telescope (d : Cut) (a : ℂ) (l : List (Op S J)) :
    dressed μ β d a l=boost S J d a*physical μ β d l*boost S J d (-(a+length l)) := by
  induction l generalizing a with
  | nil => simp [dressed,physical,length,boost_add,boost_zero]
  | cons o l ih =>
    simp only [dressed,step_eq,ih,physical,List.map_cons,List.prod_cons,length,List.sum_cons,add_assoc]
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (boost S J d (-(a+shift o))),
      ← Matrix.mul_assoc (boost S J d (-(a+shift o))),boost_add,neg_add_cancel,boost_zero,Matrix.one_mul]
    simp only [Matrix.mul_assoc,physical]

def prependTest (Y : Mat S) (u : Word J) (v : Value S J) : Value S J := fun X w => v (X*Y) (w++u)

def stepValue (a : ℂ) (o : Op S J) (v : Value S J) : Value S J :=
  match o with
  | .spin Y => prependTest Y [] v
  | .field j t => prependTest 1 [(j,a+phase t)] v
  | .evolve H t => prependTest (heat H.spin (-phase t)) []
      (integrate (rotated H.spin H.coupling (a-phase t) (-phase t) 1 (by norm_num)) v)

def value (a : ℂ) : List (Op S J) → Value S J
  | [] => vacuum μ β
  | o::l => stepValue a o (value (a+shift o) l)

omit [Fintype J] [DecidableEq J] in
theorem append_real {β : ℝ} (hb : 0≤β) {w u : Word J} (hw : strip β w) (hz : ∀ x∈u, x.2.re=0) : strip β (w++u) := by
  have ord : u.Pairwise (fun x y : J × ℂ => y.2.re≤x.2.re) := List.pairwise_iff_get.mpr (fun i j _ => by rw [hz _ (List.get_mem u j),hz _ (List.get_mem u i)])
  refine ⟨List.pairwise_append.mpr ⟨hw.1,ord,?_⟩,?_⟩
  · intro x hx y hy; rw [hz y hy]; exact (hw.2 x hx).1
  · intro x hx; rcases List.mem_append.mp hx with q|q
    · exact hw.2 x q
    · rw [hz x q]; exact ⟨le_rfl,hb⟩

theorem step_tracks {R : Family S J} {v : Value S J} (hb : 0≤β) (a : ℂ) (ha : a.re=0)
    (h : Tracks μ β (strip β) R v) (o : Op S J) :
    Tracks μ β (strip β) (fun d => step μ β a d o*R d) (stepValue a o v) := by
  cases o with
  | spin X =>
    simpa only [step,stepValue,prependTest,PhysicalBank.product,List.map_nil,List.prod_nil] using
      BranchLimit.fixed μ β h X ([] : Word J) (fun w (hw : strip β w) => by simpa using hw)
  | field j t =>
    have fits (w : Word J) (hw : strip β w) : strip β (w++[(j,a+phase t)]) := by
      apply append_real hb hw; intro x hx; have e := List.mem_singleton.mp hx; subst x; simp [ha,phase_re]
    change Tracks μ β (strip β) (fun d => ((1:Mat S) ⊗ₖ PhysicalBank.insertion μ β d.1 (d.2+1) j (a+phase t))*R d) (fun X w => v (X*1) (w++[(j,a+phase t)]))
    simpa only [step,stepValue,prependTest,PhysicalBank.product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Matrix.mul_one] using
      BranchLimit.fixed μ β h (1:Mat S) [(j,a+phase t)] fits
  | evolve H t =>
    let b := rotated H.spin H.coupling (a-phase t) (-phase t) 1 (by norm_num)
    have fits (w : Word J) (hw : strip β w) (n : ℕ) (l : Fin n → J) (s : Fin n → ℝ) (_ : OrderedIntegrals.Ordered b.duration s) :
        strip β (w++fields b l s) := by
      apply append_real hb hw; intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      simp [b,rotated,phase,Complex.mul_re,ha]
    have g := BranchLimit.branch μ β b h fits
    have f := BranchLimit.fixed μ β g (heat H.spin (-phase t)) ([] : Word J) (fun w (hw : strip β w) => by simpa using hw)
    simp only [PhysicalBank.product,List.map_nil,List.prod_nil] at f
    simpa only [step,stepValue,prependTest,framed_dyson H.spin H.coupling μ β _ a (-phase t) 1 (by norm_num),
      Complex.ofReal_one,one_mul,← sub_eq_add_neg,Matrix.mul_assoc,b] using f

/-- Exact finite matrices with arbitrarily many holds, pulses, observables
and real-time field probes have a jointly convergent thermal trace. -/
theorem tracks [∀ j, IsFiniteMeasure (μ j)] {v : ℝ} (hp : 0<β) (hv : 0≤v)
    (mass : ∀ j, (μ j).real Set.univ≤v) (pos : ∀ j, ∀ᵐ ω ∂μ j, 0<ω) (j₀ : J)
    (a : ℂ) (ha : a.re=0) (l : List (Op S J)) :
    Tracks μ β (strip β) (fun d => dressed μ β d a l) (value μ β a l) := by
  induction l generalizing a with
  | nil => exact ThermalTests.identity μ hp hv mass pos j₀
  | cons o l ih => exact step_tracks μ β hp.le a ha (ih (a+shift o) (by simp [ha,shift_re])) o

end
end MemoryProofs.RealProgram

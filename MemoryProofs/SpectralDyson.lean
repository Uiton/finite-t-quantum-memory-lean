import MemoryProofs.ThermalCCR
namespace MemoryProofs.SpectralDyson
open Matrix Finset MemoryProofs.Thermal MemoryProofs.RealProgram MemoryProofs.ThermalHistories
open MemoryProofs.ThermalRepresentation MemoryProofs.ThermalSynthesis MemoryProofs.ContinuumDynamics
open MemoryProofs.ThermalCCR MemoryProofs.GaussianVectors MemoryProofs.VectorBranch
open scoped Matrix.L2OpNorm InnerProductSpace Topology BigOperators
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable {P : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [DecidableEq J] [CompactSpace P] [Nonempty P] in
theorem map_branch (L : E →L[ℝ] V) (D : Driver P S J) (F : Model P S J E) (h : Regular F) (p : P) (X : Mat S) (w : RWord J) :
    L (act D F p X w)=act D (fun q A u => L (F q A u)) p X w := by
  simp only [act,L.map_tsum (sums D F h p X w)]
  apply tsum_congr; intro n; rw [grade,grade,map_sum]; apply sum_congr rfl; intro f _
  exact VectorSimplex.map L n _ _ (constant_sample D F h p X w f)

omit [DecidableEq J] in
theorem map_run (L : E →L[ℝ] V) (F : Model P S J E) (h : Regular F) (a : C(P,ℝ)) (l : List (Piece P S J)) :
    (fun q X w => L (run F a l q X w))=run (fun q X w => L (F q X w)) a l := by
  induction l generalizing a with
  | nil => rfl
  | cons o l ih =>
    have e := ih (a+delta o)
    have r := run_regular F h (a+delta o) l
    funext p X w; cases o with
    | spin Y => exact congrFun (congrFun (congrFun e p) (X*Y p)) (w++[])
    | field j t => exact congrFun (congrFun (congrFun e p) (X*1)) (w++[(j,(a+t) p)])
    | hold H t =>
      change L (act _ _ p (X*spinHeat t H p) (w++[]))=act _ _ p _ _
      rw [map_branch _ _ _ r,e]; rfl

variable (b : Bath J)

/-- Direct Gaussian vector Dyson series. Its seed consists of Wick polynomial
vectors of the doubled continuous-frequency spectrum. -/
def direct (l : List (Piece P S J)) (p : P) : Gaussian S b :=
  run (fun _ X w => CyclicHilbert.ket (gaussian b S) (X,w)) (offset l) (mirror l) p 1 []

theorem equals_history (l : List (Piece P S J)) (p : P) :
    identification b (direct b l p)=ket b (l.map (inst p)) := by
  letI : NormedSpace ℝ (polynomial S b) := Submodule.normedSpace (𝕜 := ℝ) (polynomial S b)
  let L : polynomial S b →L[ℝ] Gaussian S b := ((identification b).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    (((polynomial S b).restrictScalars ℝ).subtypeL)
  have eq (z : polynomial S b) : L z=(identification b).symm (z:Space S b) := rfl
  have k (q : P) (X : Mat S) (w : RWord J) : L (seed b q X w)=CyclicHilbert.ket (gaussian b S) (X,w) := by
    rw [eq]; apply (identification b).injective
    rw [LinearIsometryEquiv.apply_symm_apply,word_image]; rfl
  have h := map_run (P := P) (S := S) (J := J) (E := polynomial S b) (V := Gaussian S b) L (seed b) (seed_regular b) (offset l) (mirror l)
  simp_rw [k] at h
  have z := congrFun (congrFun (congrFun h p) (1:Mat S)) []
  change L (synthesize b l p)=direct b l p at z
  rw [← z,eq,LinearIsometryEquiv.apply_symm_apply,ContinuumDynamics.realization]

def series (q : List (Op S J)) : Gaussian S b := direct b (q.map (freeze (P := Unit))) ()
theorem series_image (q : List (Op S J)) : identification b (series b q)=ket b q := by
  rw [series,equals_history]
  have h (o : Op S J) : inst () (freeze o)=o := by cases o <;> rfl
  simp [List.map_map,Function.comp_def,h]

/-- The coupled group agrees on a total Gaussian polynomial family with
the independently evaluated norm-convergent spectral Dyson integrals. -/
theorem on_polynomial (H : Device S J) (t : ℝ) (X : Mat S) (w : RWord J) :
    coupled b H t (CyclicHilbert.ket (gaussian b S) (X,w))=
      series b (.evolve H t::dagger (pureOps X w)) := by
  apply (identification b).injective
  rw [intertwines,word_image,series_image]
  exact ThermalUnitary.on_ket b H t _

def unitary (H : Device S J) : UnitaryGenerator.Group (Gaussian S b) where
  op := coupled b H
  zero x := by apply (identification b).injective; rw [intertwines,ThermalUnitary.zero]; rfl
  mul s t x := by
    apply (identification b).injective; simp only [intertwines]
    exact congrArg (fun A : Space S b →L[ℂ] Space S b => A (identification b x)) (ThermalUnitary.group b H s t)
  norm t x := by rw [← (identification b).norm_map (coupled b H t x),intertwines,ThermalUnitary.isometric,LinearIsometryEquiv.norm_map]
  continuous x := (identification b).symm.continuous.comp (StrongThermalGroup.strong b H (identification b x))

theorem selfAdjoint (H : Device S J) : IsSelfAdjoint (unitary b H).generator := (unitary b H).selfAdjoint
theorem evolution_equation (H : Device S J) (x : (unitary b H).domain) (t : ℝ) :
    HasDerivAt (fun s => coupled b H s (x:Gaussian S b)) ((-Complex.I) • coupled b H t ((unitary b H).generator x)) t :=
  (unitary b H).schrodinger x t

end
end MemoryProofs.SpectralDyson

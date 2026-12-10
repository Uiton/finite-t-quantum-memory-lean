import MemoryProofs.ContinuumDynamics
import MemoryProofs.UnitaryGenerator

namespace MemoryProofs.StrongThermalGroup
open Matrix Finset Filter MemoryProofs.Thermal MemoryProofs.RealProgram MemoryProofs.ThermalHistories
open MemoryProofs.ThermalRepresentation MemoryProofs.ThermalSynthesis MemoryProofs.ThermalUnitary
open MemoryProofs.ContinuumDynamics
open scoped Topology InnerProductSpace
noncomputable section
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable (b : Bath J) (H : Device S J)

theorem orbit_ket (q : List (Op S J)) : Continuous fun t => evolution b H t (ket b q) := by
  simp only [on_ket]; apply continuous_iff_continuousAt.mpr; intro s
  let A := Set.Icc (s-1) (s+1)
  have hs : s∈A := ⟨by linarith,by linarith⟩
  haveI : Nonempty A := ⟨⟨s,hs⟩⟩
  let tm : C(A,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  let l : List (Piece A S J) := .hold H tm :: q.map freeze
  have eq (x : A) : l.map (inst x)=.evolve H (x:ℝ)::q := by
    have h (o : Op S J) : inst x (freeze o)=o := by cases o <;> rfl
    change (.evolve H (x:ℝ)::(q.map freeze).map (inst x))=(_::q)
    simp [List.map_map,Function.comp_def,h]
  have c := vector_cont b l
  simp_rw [eq] at c
  have c' : ContinuousOn (fun r : ℝ => ket b (.evolve H r::q)) A := by
    rw [continuousOn_iff_continuous_restrict]; exact c
  exact (c' s hs).continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem strong (x : Space S b) : Continuous fun t => evolution b H t x := by
  have isom (t : ℝ) (x y : Space S b) : dist (evolution b H t x) (evolution b H t y)=dist x y := by
    rw [dist_eq_norm,← map_sub,isometric,dist_eq_norm]
  let G := gram S b
  have c (v : List (Op S J) →₀ ℂ) : Continuous fun t => evolution b H t (Finsupp.linearCombination ℂ (ket b) v) := by
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    exact continuous_finset_sum _ fun i _ => continuous_const.smul (orbit_ket b H i)
  apply continuous_iff_continuousAt.mpr; intro s; apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨v,hv⟩ := Metric.denseRange_iff.mp (CyclicHilbert.dense G) x (ε/3) (by positivity)
  let y := Finsupp.linearCombination ℂ (ket b) v
  have hxy : dist x y<ε/3 := by simpa only [dist_comm] using hv
  have ev := (Metric.tendsto_nhds.mp ((c v).continuousAt (x := s))) (ε/3) (by positivity)
  filter_upwards [ev] with t ht
  calc dist (evolution b H t x) (evolution b H s x) ≤ dist (evolution b H t x) (evolution b H t y)+
      dist (evolution b H t y) (evolution b H s y)+dist (evolution b H s y) (evolution b H s x) := dist_triangle4 _ _ _ _
       _ < ε := by rw [isom,isom,dist_comm y x]; change dist x y+dist (evolution b H t y) (evolution b H s y)+dist x y<ε; linarith

/-- The group acts by the coupled chip Hamiltonian on the left and the free thermal
reservoir on the right. This retains physical phases in the cyclic representation. -/
def group : UnitaryGenerator.Group (Space S b) where
  op := evolution b H
  zero x := by rw [ThermalUnitary.zero]; rfl
  mul s t x := congrArg (fun L : Space S b →L[ℂ] Space S b => L x) (ThermalUnitary.group b H s t)
  norm := isometric b H
  continuous := strong b H

end
end MemoryProofs.StrongThermalGroup

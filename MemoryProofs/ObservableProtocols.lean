import MemoryProofs.ThermalFunctional
import MemoryProofs.StrongThermalGroup

namespace MemoryProofs.ObservableProtocols
open Matrix Finset Filter MeasureTheory MemoryProofs.Thermal MemoryProofs.RealProgram
open MemoryProofs.ThermalHistories MemoryProofs.ThermalRepresentation MemoryProofs.SpinInstruments
open MemoryProofs.ReservoirChannels MemoryProofs.ThermalTests
open scoped Matrix.L2OpNorm InnerProductSpace Topology BigOperators
noncomputable section
variable {S I D J : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype D] [Fintype J] [DecidableEq J]
variable (b : Bath J)

inductive Letter (S J : Type*) [Fintype S] [DecidableEq S] where
  | probe (X : Mat S)
  | hold (H : Device S J) (t : ℝ)

def event : Letter S J → Op S J
  | .probe X => .spin X
  | .hold H t => .evolve H t
def op : Letter S J → Space S b →L[ℂ] Space S b
  | .probe X => SpinRepresentation.spin b X
  | .hold H t => ThermalUnitary.evolution b H t

def product (l : List (Letter S J)) : Space S b →L[ℂ] Space S b := (l.map (op b)).prod

theorem acts (l : List (Letter S J)) (p : List (Op S J)) :
    product b l (ket b p)=ket b (l.map event++p) := by
  induction l with
  | nil => simp [product]
  | cons o l ih =>
    change op b o (product b l (ket b p))=_
    rw [ih]; cases o with
    | probe X => exact SpinRepresentation.on_ket b X (l.map event++p)
    | hold H t => exact ThermalUnitary.on_ket b H t (l.map event++p)

def implement : Stage S J → Letter S J
  | .pulse H t => .hold H t
  | .gate X _ => .probe X
def reverseLetter : Letter S J → Letter S J
  | .probe X => .probe Xᴴ
  | .hold H t => .hold H (-t)
def experiment (l : List (Stage S J)) (X Y O : Mat S) : List (Letter S J) :=
  let p := l.map implement
  [.probe Xᴴ]++(p.map reverseLetter).reverse++[.probe O]++p++[.probe Y]

omit [Fintype J] [DecidableEq J] in
theorem experiment_history (l : List (Stage S J)) (X Y O : Mat S) :
    (experiment l X Y O).map event=loop (fleet l) X Y O := by
  have h (v : Stage S J) : event (implement v)=stage v := by cases v <;> rfl
  have r (v : Stage S J) : event (reverseLetter (implement v))=adjOp (stage v) := by cases v <;> rfl
  simp only [experiment,loop,fleet,dagger,List.map_append,List.map_cons,List.map_nil,List.map_reverse,
    List.map_map,Function.comp_def,h,r]
  rfl

def measured (l : List (Stage S J)) (K : Input D I S) (ξ : Space S b) : OperationalLimit.Channel I S :=
  fun i j a c => ∑ m, inner (𝕜 := ℂ) ξ (product b (experiment l (K.op m j) (K.op m i) (unit c a)) (ket b []))

omit [Fintype I] in
/-- Each clean channel entry is an observable matrix coefficient of the explicit
strongly continuous coupled dynamics on the Gaussian thermal space. -/
theorem clean_eq (l : List (Stage S J)) (K : Input D I S) (L : Mat S) :
    measured b l K (GaussianVectors.bra b (L*Lᴴ) [])=clean b K l L := by
  funext i j a c; simp only [measured,acts,experiment_history,List.append_nil,GaussianVectors.test,
    GaussianVectors.complexWord,List.map_nil,clean]

omit [Fintype I] in
theorem gibbs_eq (l : List (Stage S J)) (K : Input D I S) (H : Device S J)
    (m : ∀ j, Integrable (fun w => Real.exp ((2*b.β)*w)) (b.μ j)) :
    let Z := GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum b.μ b.β) b.β
    (fun i j a c => measured b l K (ThermalFunctional.riesz b H m) i j a c/Z)=interacting b K l H := by
  funext i j a c
  simp only [measured,acts,experiment_history,List.append_nil,ThermalFunctional.pairing,Finset.sum_div,
    GibbsVectorBounds.response,interacting]

/-- No intermediate bath trace is taken for this store-pulse-store protocol. -/
def storeGateStore (H pulse : Device S J) (t₁ τ t₂ : ℝ) : List (Stage S J) :=
  [.pulse H t₂,.pulse pulse τ,.pulse H t₁]

def driven (H : Device S J) (C : Mat S) (hc : C.IsHermitian) : Device S J :=
  ⟨H.spin+C,H.coupling,H.spinHerm.add hc,H.couplingHerm⟩

theorem driven_joint (H : Device S J) (C : Mat S) (hc : C.IsHermitian) (d : Cut) :
    ReservoirChannels.joint b (driven H C hc) d=ReservoirChannels.joint b H d+TensorDynamics.system (Box J d) C := by
  simp only [ReservoirChannels.joint,driven,GibbsExhaustion.joint,ForwardGibbs.base,map_add]; abel

theorem storage_pulse (H : Device S J) (C : Mat S) (hc : C.IsHermitian) (d : Cut) (t₁ τ t₂ : ℝ) :
    let Q := ReservoirChannels.joint b H d
    physical b.μ b.β d (fleet (storeGateStore H (driven H C hc) t₁ τ t₂))=
      BranchExpansion.heat Q (-phase t₂)*(BranchExpansion.heat (Q+TensorDynamics.system (Box J d) C) (-phase τ)*BranchExpansion.heat Q (-phase t₁)) := by
  dsimp only; rw [← driven_joint b H C hc d]
  simp [storeGateStore,stage,fleet,physical,matrix,ReservoirChannels.joint]

theorem clean_limit (l : List (Stage S J)) (K : Input D I S) (L : Mat S) (tr : (L*Lᴴ).trace=1) :
    let C := measured b l K (GaussianVectors.bra b (L*Lᴴ) [])
    OperationalLimit.CP C ∧ OperationalLimit.TP C ∧
    Tendsto (fun d => OperationalLimit.diamond (finite b K l d (cleanRoot b L d)-C)) atTop (𝓝 0) := by
  dsimp only; rw [clean_eq]; exact clean_diamond b K l L tr

theorem gibbs_limit [Nonempty S] (l : List (Stage S J)) (K : Input D I S) (H : Device S J)
    (m : ∀ j, Integrable (fun w => Real.exp ((2*b.β)*w)) (b.μ j)) :
    let Z := GibbsExhaustion.series H.spin H.coupling (GibbsQuadrature.continuum b.μ b.β) b.β
    let C := fun i j a c => measured b l K (ThermalFunctional.riesz b H m) i j a c/Z
    OperationalLimit.CP C ∧ OperationalLimit.TP C ∧
    Tendsto (fun d => OperationalLimit.diamond (finite b K l d (interactingRoot b H d)-C)) atTop (𝓝 0) := by
  dsimp only; rw [gibbs_eq]; exact interacting_diamond b K l H

/-- Strong Schrödinger equation on the actual generator domain. -/
theorem generator (H : Device S J) :
    let G := StrongThermalGroup.group b H
    IsSelfAdjoint G.generator ∧ ∀ x : G.domain, ∀ s : ℝ,
      HasDerivAt (fun t => ThermalUnitary.evolution b H t (x:Space S b)) ((-Complex.I) • ThermalUnitary.evolution b H s (G.generator x)) s :=
  ⟨(StrongThermalGroup.group b H).selfAdjoint,(StrongThermalGroup.group b H).schrodinger⟩

end
end MemoryProofs.ObservableProtocols

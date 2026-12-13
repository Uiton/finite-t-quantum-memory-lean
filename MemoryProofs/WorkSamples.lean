import MemoryProofs.PulseBath
import MemoryProofs.ContourIntegrals
import MemoryProofs.ContourSpinCost

namespace MemoryProofs.WorkSamples
open Matrix Finset MeasureTheory MemoryProofs.Thermal MemoryProofs.DrivenContour
open MemoryProofs.LabelledDyson MemoryProofs.Dyson MemoryProofs.OrderedIntegrals
open MemoryProofs.BranchExpansion MemoryProofs.PhysicalBank
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
variable {I J C : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype C]

def letters {A : Type*} (K : A → ℝ → Mat I) (h : History A) (s : Fin h.1 → ℝ) :=
  (List.ofFn fun i => K (h.2 i) (s i)).prod

private def trLR (L R : Mat I) : Mat I →L[ℝ] ℂ := ContourIntegrals.traceMap.comp
  (((ContinuousLinearMap.mul ℝ (Mat I)).flip R).comp (ContinuousLinearMap.mul ℝ (Mat I) L))

private theorem integrate_letter {A : Type*} [Fintype A] (K : A → ℝ → Mat I) (hc : ∀ j, Continuous (K j))
    (h : History A) (t : ℝ) (L R : Mat I) :
    (L * term K h.1 h.2 t * R).trace = simplex h.1 (fun s => (L * letters K h s * R).trace) t :=
  tested K hc h.1 h.2 t (trLR L R)

private theorem integrate_adjoint {A : Type*} [Fintype A] (K : A → ℝ → Mat I) (hc : ∀ j, Continuous (K j))
    (h : History A) (t : ℝ) (L R : Mat I) :
    (L * (term K h.1 h.2 t)ᴴ * R).trace = simplex h.1 (fun s => (L * (letters K h s)ᴴ * R).trace) t :=
  tested K hc h.1 h.2 t ((trLR L R).comp ContourIntegrals.adjoint)

/-- Exact native four-simplex coefficient of the CNOT work trace for a fixed
tuple of labeled histories. The adjoint acts on the whole first real word.
Both the physical and moving endpoints are retained. -/
theorem coefficient (P : Chip I J C) (hd : P.driveFreeᴴ=P.driveFree) (phys : Bool)
    (β t : ℝ) (hp : 0 ≤ β) (ht : 0 ≤ t) (w : Chip.Quad J C) :
    let minus := translated ((-1:ℂ) • P.free) (fun j => (-1:ℂ) • P.perturbation j)
    let plus := translated ((1:ℂ) • P.free) (fun j => (1:ℂ) • P.perturbation j)
    let realK := translated (Chip.negI • P.driveFree) (fun j => Chip.negI • P.driveTerms j)
    let F := prop ((-1:ℂ) • P.free) (2*β)
    let G := prop ((1:ℂ) • P.free) β
    let E := P.endpoint phys t
    ((P.workExpansion hd phys β t hp ht).term w).trace =
      simplex w.1.1.1.1 (fun a => simplex w.1.1.2.1 (fun b =>
        simplex w.1.2.1 (fun c => simplex w.2.1 (fun d =>
          (F * letters minus w.1.1.1 a * (letters realK w.1.1.2 b)ᴴ *
            (Eᴴ*G) * letters plus w.1.2 c * E * letters realK w.2 d).trace) t) β) t) (2*β) := by
  let minus := translated ((-1:ℂ) • P.free) (fun j => (-1:ℂ) • P.perturbation j)
  let plus := translated ((1:ℂ) • P.free) (fun j => (1:ℂ) • P.perturbation j)
  let realK := translated (Chip.negI • P.driveFree) (fun j => Chip.negI • P.driveTerms j)
  let F := prop ((-1:ℂ) • P.free) (2*β)
  let G := prop ((1:ℂ) • P.free) β
  let E := P.endpoint phys t
  let X := term minus w.1.1.1.1 w.1.1.1.2 (2*β)
  let Y := term realK w.1.1.2.1 w.1.1.2.2 t
  let Z := term plus w.1.2.1 w.1.2.2 β
  let V := term realK w.2.1 w.2.2 t
  change (F*X*(E*Y)ᴴ*(G*Z)*(E*V)).trace = _
  rw [Matrix.conjTranspose_mul]
  have first := integrate_letter minus (fun j => translated_cont _ _ j) w.1.1.1 (2*β) F (Yᴴ*(Eᴴ*G)*Z*E*V)
  have second (a) := integrate_adjoint realK (fun j => translated_cont _ _ j) w.1.1.2 t (F*letters minus w.1.1.1 a) ((Eᴴ*G)*Z*E*V)
  have third (a b) := integrate_letter plus (fun j => translated_cont _ _ j) w.1.2 β
    (F*letters minus w.1.1.1 a*(letters realK w.1.1.2 b)ᴴ*(Eᴴ*G)) (E*V)
  have fourth (a b c) := integrate_letter realK (fun j => translated_cont _ _ j) w.2 t
    (F*letters minus w.1.1.1 a*(letters realK w.1.1.2 b)ᴴ*(Eᴴ*G)*letters plus w.1.2 c*E) 1
  simp only [Matrix.mul_assoc] at first second third
  simp only [Matrix.mul_one,Matrix.mul_assoc] at fourth
  simp only [Matrix.mul_assoc]
  change (F*(X*(Yᴴ*(Eᴴ*(G*(Z*(E*V))))))).trace = _
  rw [first]; apply congrArg (fun f => simplex _ f _); funext a
  rw [second]; apply congrArg (fun f => simplex _ f _); funext b
  rw [third]; apply congrArg (fun f => simplex _ f _); funext c
  exact fourth a b c

variable [DecidableEq J]

variable {A : Type*}
def fieldAt (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (z : ℂ) : Option J → Mat (Config J m (k+1))
  | none => 1
  | some j => insertion μ β m (k+1) j z

def spinAt (K X : Mat I) (c : ℂ) (t : ℝ) := heat K (-((t:ℂ)*c))*(c • X)*heat K ((t:ℂ)*c)

theorem native_letter (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (K : Mat I)
    (X : A → Mat I) (label : A → Option J) (c : ℂ) (a : A) (t : ℝ) :
    translated (c • ForwardGibbs.base (J := J) K m (k+1))
      (fun i => c • (X i ⊗ₖ fieldAt μ β m k 0 (label i))) a t =
        spinAt K (X a) c t ⊗ₖ fieldAt μ β m k (-((t:ℂ)*c)) (label a) := by
  simp only [translated,spinAt]
  rw [← neg_smul,scaled_prop,scaled_prop,mul_neg,ForwardGibbs.base,
    TensorDynamics.free_heat,TensorDynamics.free_heat,← Matrix.smul_kronecker,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  apply congrArg (fun Z : Mat (Config J m (k+1)) => (heat K (-((t:ℂ)*c))*(c • X a)*heat K ((t:ℂ)*c)) ⊗ₖ Z)
  cases label a with
  | none => simp [fieldAt,BathFrames.heat_add,BathFrames.heat_zero]
  | some j =>
    simpa only [fieldAt,neg_neg] using PhysicalBank.rotate μ β m (k+1) j (-((t:ℂ)*c))

/-- Convert every translated letter of a native ordered history. Spin-only
checks and disorder stay in the spin product and contribute no bath slot. -/
theorem native_word (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (K : Mat I)
    (X : A → Mat I) (label : A → Option J) (c : ℂ) (w : List (A × ℝ)) :
    (w.map (fun a => translated (c • ForwardGibbs.base (J := J) K m (k+1))
      (fun i => c • (X i ⊗ₖ fieldAt μ β m k 0 (label i))) a.1 a.2)).prod =
      (w.map (fun a => spinAt K (X a.1) c a.2)).prod ⊗ₖ
        product μ β m (k+1) (w.filterMap fun a => (label a.1).map (fun j => (j,-((a.2:ℂ)*c)))) := by
  induction w with
  | nil => simp [product,Matrix.one_kronecker_one]
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [ih,native_letter,← Matrix.mul_kronecker_mul]
    cases h : label a.1 <;> simp [List.filterMap_cons,h,fieldAt,product]

def shift (a : ℂ) (w : List (J × ℂ)) := w.map fun p => (p.1,a+p.2)

theorem move_heat (μ : J → Measure ℝ) (β : ℝ) (m k : ℕ) (a : ℂ) (w : List (J × ℂ)) :
    let H := free J m (k+1)
    product μ β m (k+1) w * heat H a = heat H a * product μ β m (k+1) (shift (-a) w) := by
  let H := free J m (k+1)
  induction w with
  | nil => simp [shift,product]
  | cons p ps ih =>
    let B := insertion μ β m (k+1) p.1
    have rot : heat H (-a)*B p.2*heat H a=B (-a+p.2) := by
      simpa only [neg_neg] using BathFrames.translate_field μ β (m,k) p.1 (-a) p.2
    have step : B p.2*heat H a=heat H a*B (-a+p.2) := by
      rw [← rot,← Matrix.mul_assoc,← Matrix.mul_assoc,BathFrames.heat_add,add_neg_cancel,
        BathFrames.heat_zero,Matrix.one_mul]
    change (B p.2*product μ β m (k+1) ps)*heat H a=heat H a*(B (-a+p.2)*product μ β m (k+1) (shift (-a) ps))
    rw [Matrix.mul_assoc,ih,← Matrix.mul_assoc,step,Matrix.mul_assoc]

/-- Recombine the two imaginary-time free factors and opposite drive phases
before taking the normalized bath trace. The input lists retain physical
operator order, including the reversal of the adjointed real branch. -/
theorem bath_frame (μ : J → Measure ℝ) (β r : ℝ) (m k : ℕ) (h : ℂ) (first back last : List (J × ℂ)) :
    let H := free J m (k+1)
    let W := product μ β m (k+1)
    heat H (-((β:ℂ)+r))*W first*heat H (-h)*heat H (r:ℂ)*W back*heat H h*W last =
      heat H (-(β:ℂ))*W (shift (-(r:ℂ)) first ++ shift (-h) back ++ last) := by
  let H := free J m (k+1)
  let W := product μ β m (k+1)
  dsimp only
  have combine : heat H (-h)*heat H (r:ℂ)=heat H (r:ℂ)*heat H (-h) := by
    rw [BathFrames.heat_add,BathFrames.heat_add,add_comm (-h) (r:ℂ)]
  have cancel : heat H (-h)*heat H h=1 := by rw [BathFrames.heat_add,neg_add_cancel,BathFrames.heat_zero]
  have concat (u v : List (J × ℂ)) : W (u++v)=W u*W v := by simp [W,product]
  change heat H _ * W first * heat H (-h) * heat H (r:ℂ) * W back * heat H h * W last = heat H _ * W _
  calc
    _ = heat H (-((β:ℂ)+r)) * (W first * heat H (r:ℂ)) * (heat H (-h) * (W back * heat H h)) * W last := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (heat H (-h)),combine,Matrix.mul_assoc]
    _ = _ := by
      rw [move_heat μ β m k (r:ℂ) first,move_heat μ β m k h back,← Matrix.mul_assoc (heat H (-((β:ℂ)+r))),
        BathFrames.heat_add,show -((β:ℂ)+r)+r= -(β:ℂ) by ring,← Matrix.mul_assoc (heat H (-h)),
        cancel,Matrix.one_mul,concat,concat]; simp only [W,Matrix.mul_assoc]

/-- The four physical lists hold heat coordinates and real-time phases in
trace order. The real list on the adjoint branch is already reversed. -/
structure Path (J : Type*) where
  forward : List (J × (ℝ × ℝ))
  firstReal : List (J × ℝ)
  reverseHeat : List (J × (ℝ × ℝ))
  lastReal : List (J × ℝ)

namespace Path
variable (p : Path J)
def first := p.forward.map (fun a => (a.1,(⟨a.2.1,a.2.2⟩:ℂ))) ++
  p.firstReal.map (fun a => (a.1,(⟨0,a.2⟩:ℂ)))
def back := p.reverseHeat.map (fun a => (a.1,(⟨-a.2.1,a.2.2⟩:ℂ)))
def last := p.lastReal.map (fun a => (a.1,(⟨0,a.2⟩:ℂ)))
def onContour (φ : ℝ) :=
  p.forward.map (fun a => (a.1,PulseBath.Slot.forward a.2.1 a.2.2)) ++
  p.firstReal.map (fun a => (a.1,PulseBath.Slot.firstReal a.2)) ++
  p.reverseHeat.map (fun a => (a.1,PulseBath.Slot.reverse a.2.1 (a.2.2-φ))) ++
  p.lastReal.map (fun a => (a.1,PulseBath.Slot.lastReal a.2))

def Valid (β r : ℝ) : Prop := (∀ a ∈ p.forward, 0 ≤ a.2.1 ∧ a.2.1 ≤ β+r) ∧
  (∀ a ∈ p.reverseHeat, 0 ≤ a.2.1 ∧ a.2.1 ≤ r)

omit [Fintype J] [DecidableEq J] in
private theorem valid_slots {β r φ : ℝ} (ok : p.Valid β r) (i : Fin (p.onContour φ).length) :
    ((p.onContour φ).get i).2.valid β r := by
  have h := List.get_mem (p.onContour φ) i
  generalize he : (p.onContour φ).get i = a at *
  simp only [onContour,List.mem_append,List.mem_map] at h
  rcases h with ((⟨b,hb,rfl⟩ | ⟨b,_,rfl⟩) | ⟨b,hb,rfl⟩) | ⟨b,_,rfl⟩
  · exact ok.1 b hb
  · trivial
  · exact ok.2 b hb
  · trivial

omit [Fintype J] [DecidableEq J] in
private theorem shifts (r φ : ℝ) :
    shift (-(r:ℂ)) p.first ++ shift (-(⟨0,φ⟩:ℂ)) p.back ++ p.last =
      (p.onContour φ).map (fun a => (a.1,a.2.time r)) := by
  have heat' (y t : ℝ) : -(r:ℂ)+(⟨y,t⟩:ℂ)=⟨y-r,t⟩ := by apply Complex.ext <;> simp; ring
  have real' (t : ℝ) : -(r:ℂ)+(⟨0,t⟩:ℂ)=⟨-r,t⟩ := by rw [heat']; simp
  have rev' (y t : ℝ) : -(⟨0,φ⟩:ℂ)+(⟨y,t⟩:ℂ)=⟨y,t-φ⟩ := by apply Complex.ext <;> simp; ring
  simp [shift,first,back,last,onContour,List.map_append,List.map_map,Function.comp_def,
    PulseBath.Slot.time,real',heat',rev']

def jointSample (μ : J → Measure ℝ) (β r φ : ℝ) (m k : ℕ) (F A G R V Y : Mat I) :=
  let H := free J m (k+1)
  let W := product μ β m (k+1)
  let h := (⟨0,φ⟩:ℂ)
  (F ⊗ₖ heat H (-((β:ℂ)+r))) * (A ⊗ₖ W p.first) * (Gᴴ ⊗ₖ heat H (-h)) *
    (R ⊗ₖ heat H (r:ℂ)) * (V ⊗ₖ W p.back) * (G ⊗ₖ heat H h) * (Y ⊗ₖ W p.last)

omit [DecidableEq I] in
/-- Entrywise separation with the physical thermal and endpoint factors still
present on the left. The denominator is the partition function of this box. -/
theorem split_trace (μ : J → Measure ℝ) (β r φ : ℝ) (m k : ℕ) (F A G R V Y : Mat I) :
    let s := p.onContour φ
    (p.jointSample μ β r φ m k F A G R V Y).trace /
        (heat (free J m (k+1)) (-(β:ℂ))).trace =
      (F*A*Gᴴ*R*V*G*Y).trace * PulseBath.sample μ β r m (k+1)
        (fun i : Fin s.length => (s.get i).1) (fun i => (s.get i).2) := by
  dsimp only
  simp only [jointSample,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
  rw [bath_frame μ β r m k,shifts,mul_div_assoc]
  unfold PulseBath.sample PulseBath.slots
  have mapGet (l : List (J × PulseBath.Slot)) :
      l.map (fun a => (a.1,a.2.time r)) = List.ofFn (fun i => ((l.get i).1,(l.get i).2.time r)) := calc
    _ = (List.ofFn l.get).map (fun a => (a.1,a.2.time r)) := by rw [List.ofFn_get]
    _ = _ := List.map_ofFn ..
  rw [mapGet]

/-- Combined estimate at one sample, before the four ordered integrations.
No bounds on whole spin or bath traces are assumed. -/
theorem gaussian_sample (μ : J → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    {β r v : ℝ} (spec : PulseBath.Spectrum μ β v) (hr : 0 ≤ r) (hb : r ≤ β)
    (φ : ℝ) (ok : p.Valid β r) (j₀ : J) (m k : ℕ) (e : I → ℝ) (q T : ℝ)
    (hq : 0 ≤ q) (G : Mat I) (unitary : Gᴴ*G=1) (f b l : List (ℝ × Mat I))
    (hf : ∀ a ∈ f, |a.1-(β+r)| ≤ T ∧ ContourSpinCost.Local e q a.2)
    (hb' : ∀ a ∈ b, |a.1-0| ≤ T ∧ ContourSpinCost.Local e q a.2)
    (hl : ∀ a ∈ l, |a.1-0| ≤ T ∧ ContourSpinCost.Local e q a.2) :
    let s := p.onContour φ
    ‖(p.jointSample μ β r φ m k (SpinWords.heat e (β+r)) (ContourSpinCost.word e 0 f) G
        (SpinWords.heat e (-r)) (ContourSpinCost.word e 0 b) (ContourSpinCost.word e 0 l)).trace /
        (heat (free J m (k+1)) (-(β:ℂ))).trace‖ ≤
      (Fintype.card I * ‖SpinWords.heat e (β+r)*Gᴴ*SpinWords.heat e (-r)‖ *
        ContourSpinCost.budget q T f * ContourSpinCost.budget q T b * ContourSpinCost.budget q T l) *
        Wick.word (Wick.equalLabel v) s.length (fun i => (s.get i).1) := by
  dsimp only
  rw [split_trace,norm_mul]
  have spin := ContourSpinCost.four_branch_trace e (β+r) r q T hq G unitary f b l hf hb' hl
  have bath := PulseBath.finite_word μ spec hr hb j₀ m (Nat.succ_pos k)
    (fun i => ((p.onContour φ).get i).1) _ (p.valid_slots ok (φ := φ))
  exact mul_le_mul spin bath (norm_nonneg _) ((norm_nonneg _).trans spin)

end Path
end
end MemoryProofs.WorkSamples

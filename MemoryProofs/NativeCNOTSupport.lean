import MemoryProofs.NativeDrive
import MemoryProofs.NativeSpinRates

namespace MemoryProofs.NativeCNOTSupport
open Matrix Finset MemoryProofs.Thermal MemoryProofs.CNOT MemoryProofs.PhysicalCNOT
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
noncomputable section
set_option maxHeartbeats 1100000

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Put the two computational-basis registers in the physical qubit tensor
algebra, with true labeling the control bank. -/
def qubitChart (I : Type*) : Space I ≃ (Bool × I → Bit) where
  toFun v x := if x.1 then v.1 x.2 else v.2 x.2
  invFun f := (fun i => f (true,i),fun i => f (false,i))
  left_inv := by intro v; rfl
  right_inv := by intro f; funext x; obtain ⟨b,i⟩ := x; cases b <;> rfl

abbrev chart (I : Type*) [Fintype I] [DecidableEq I] :=
  Matrix.reindexAlgEquiv ℂ ℂ (qubitChart I)

def pairPatch (i : I) : Finset (Bool × I) := {(true,i),(false,i)}

def spread (s : Finset (Bool × I)) : Finset (Bool × I) :=
  (s.image Prod.snd).biUnion pairPatch

omit [Fintype I] in
theorem pair_patch_card (i : I) : (pairPatch i).card = 2 := by
  simp [pairPatch]

omit [Fintype I] in
theorem subset_spread (s : Finset (Bool × I)) : s ⊆ spread s := by
  rintro ⟨b,i⟩ hi
  apply mem_biUnion.mpr
  refine ⟨i,mem_image_of_mem Prod.snd hi,?_⟩
  cases b <;> simp [pairPatch]

omit [Fintype I] in
theorem spread_card (s : Finset (Bool × I)) : (spread s).card ≤ 2*s.card := by
  have h := card_biUnion_le_card_mul (s.image Prod.snd) pairPatch 2 (fun i _ => (pair_patch_card i).le)
  exact h.trans (by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_right 2 card_image_le)

private theorem tensor_mono {X K : Type*} [Fintype X] [DecidableEq K]
    (f : X → K → K) (a : X → K → ℂ) :
    ModeTensor.tensor (fun x => mono (f x) (a x)) =
      mono (fun u x => f x (u x)) (fun u => ∏ x, a x (u x)) := by
  classical
  ext u v
  by_cases h : v = fun x => f x (u x)
  · subst v; simp [ModeTensor.tensor,mono]
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    rw [mono,if_neg h,ModeTensor.tensor]
    exact prod_eq_zero (mem_univ x) (by simp [mono,hx])

theorem local_mono {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
    (x : X) (f : K → K) (a : K → ℂ) :
    ModeTensor.localOp x (mono f a) =
      mono (fun u => Function.update u x (f (u x))) (fun u => a (u x)) := by
  calc
    _ = ModeTensor.tensor (fun y => mono (if x=y then f else id) (if x=y then a else fun _ => 1)) := by
      unfold ModeTensor.localOp
      apply congrArg ModeTensor.tensor
      funext y
      by_cases h : x=y <;> simp [h,mono_id]
    _ = _ := by
      rw [tensor_mono]
      apply congrArg₂ mono
      · funext u y
        by_cases h : x=y
        · subst y; simp
        · simp [h,Function.update,Ne.symm h]
      · funext u
        rw [prod_eq_single x]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · simp

theorem chart_mono (f : Space I → Space I) (a : Space I → ℂ) :
    chart I (mono f a) = mono (qubitChart I ∘ f ∘ (qubitChart I).symm) (a ∘ (qubitChart I).symm) := by
  ext u v
  simp only [Matrix.reindexAlgEquiv_apply,Matrix.reindex_apply,Matrix.submatrix_apply,mono,Function.comp_apply]
  simp only [Equiv.symm_apply_eq]

omit [Fintype I] in
private theorem chart_mask (i : I) (u : Bool × I → Bit) :
    qubitChart I (NativeDrive.mask {i} ((qubitChart I).symm u)) =
      Function.update u (false,i) (u (false,i)+u (true,i)) := by
  funext x
  obtain ⟨b,j⟩ := x
  cases b <;> by_cases h : j=i <;>
    simp [qubitChart,NativeDrive.mask,Function.update,h,Pi.add_apply]

/-- The matrix of the native CNOT pair is the sum of the control-zero
projector and the control-one projector times the target bit flip. -/
theorem pair_gate_local (i : I) :
    chart I (NativeDrive.pairGate i) ∈ PacketSupport.algebra Bit (pairPatch i) := by
  let z (b : Bit) := ModeTensor.localOp (true,i) (mono id (fun c => if c=b then (1:ℂ) else 0))
  let flip := ModeTensor.localOp (false,i) (mono (fun c : Bit => c+1) (fun _ => 1))
  have eq : chart I (NativeDrive.pairGate i) = z 0+z 1*flip := by
    unfold NativeDrive.pairGate NativeDrive.partialGate z flip
    rw [chart_mono,local_mono,local_mono,local_mono,mono_mul]
    ext u v
    have split : u (true,i)=0 ∨ u (true,i)=1 := by
      generalize u (true,i) = c
      fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases split with h|h
    · simp [mono,Function.comp_apply,chart_mask,h]
    · simp [mono,Function.comp_apply,chart_mask,h,show (0:Bit) ≠ 1 by decide]
  rw [eq]
  have hz (b : Bit) : z b ∈ PacketSupport.algebra Bit (pairPatch i) :=
    PacketSupport.site (true,i) (by simp [pairPatch]) _
  exact (PacketSupport.algebra Bit (pairPatch i)).add_mem (hz 0)
    ((PacketSupport.algebra Bit (pairPatch i)).mul_mem (hz 1)
      (PacketSupport.site (false,i) (by simp [pairPatch]) _))

private theorem chart_evolution (H : Mat (Space I)) (t : ℝ) :
    chart I (MemoryProofs.Gibbs.evolution H t) = MemoryProofs.Gibbs.evolution (chart I H) t := by
  unfold MemoryProofs.Gibbs.evolution
  rw [NormedSpace.map_exp ℂ (chart I) (chart I).toLinearMap.continuous_of_finiteDimensional, map_smul]

theorem term_local (τ : ℝ) (i : I) :
    chart I (NativeDrive.term τ i) ∈ PacketSupport.algebra Bit (pairPatch i) := by
  simp only [NativeDrive.term,NativeDrive.projection,map_smul,map_sub,map_one]
  exact (PacketSupport.algebra Bit (pairPatch i)).smul_mem
    ((PacketSupport.algebra Bit (pairPatch i)).smul_mem
      ((PacketSupport.algebra Bit (pairPatch i)).sub_mem (Subalgebra.one_mem _) (pair_gate_local i)) _) _

/-- Support of inverse conjugation by the actual simultaneous drive, at
every intermediate time and for arbitrary operators on the input patch. -/
theorem pulse_support (s : Finset (Bool × I)) (A : Mat (Space I)) (τ t : ℝ)
    (hA : chart I A ∈ PacketSupport.algebra Bit s) :
    chart I ((MemoryProofs.Gibbs.evolution (NativeDrive.control I τ) t)ᴴ*A*
      MemoryProofs.Gibbs.evolution (NativeDrive.control I τ) t) ∈ PacketSupport.algebra Bit (spread s) := by
  let near := s.image Prod.snd
  have far (i : I) (hi : i ∉ near) : Commute (NativeDrive.pairGate i) A := by
    have dis : Disjoint (pairPatch i) s := by
      rw [Finset.disjoint_left]
      intro x hx hs
      have eq : x.2=i := by
        simp only [pairPatch,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl <;> rfl
      exact hi (eq ▸ mem_image_of_mem Prod.snd hs)
    have c := PacketSupport.disjoint_comm dis (pair_gate_local i) hA
    apply (chart I).injective
    simpa only [map_mul] using c.eq
  rw [NativeDrive.local_path near A τ t far]
  have terms : chart I (∑ i ∈ near, NativeDrive.term τ i) ∈ PacketSupport.algebra Bit (spread s) := by
    rw [map_sum]
    refine (PacketSupport.algebra Bit (spread s)).sum_mem (fun i hi => ?_)
    exact PacketSupport.mono (fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩) (term_local τ i)
  have ev (u : ℝ) : chart I (MemoryProofs.Gibbs.evolution (∑ i ∈ near, NativeDrive.term τ i) u) ∈
      PacketSupport.algebra Bit (spread s) := by
    rw [chart_evolution]
    exact PacketSupport.evolution_local _ terms u
  have herm : (∑ i ∈ near, NativeDrive.term τ i)ᴴ = ∑ i ∈ near, NativeDrive.term τ i := by
    rw [Matrix.conjTranspose_sum]
    apply sum_congr rfl
    intro i _
    simp [NativeDrive.term,NativeDrive.projection,NativeDrive.pairGate,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub,NativeDrive.partial_herm,Complex.star_def]
  let H := ∑ i ∈ near, NativeDrive.term τ i
  have inv : (MemoryProofs.Gibbs.evolution H t)ᴴ = MemoryProofs.Gibbs.evolution H (-t) := by
    rw [DrivenContour.Chip.inverse_time H herm,DrivenContour.Chip.evolution_as_heat]
    push_cast; rw [neg_mul,mul_neg]
  have hinv : (MemoryProofs.Gibbs.evolution (∑ i ∈ near, NativeDrive.term τ i) t)ᴴ =
      MemoryProofs.Gibbs.evolution (∑ i ∈ near, NativeDrive.term τ i) (-t) := inv
  rw [hinv]
  simp only [map_mul]
  exact (PacketSupport.algebra Bit (spread s)).mul_mem
    ((PacketSupport.algebra Bit (spread s)).mul_mem (ev (-t)) (PacketSupport.mono (subset_spread s) hA)) (ev t)

open MemoryProofs.Gibbs

theorem real_letter_support (s : Finset (Bool × I)) (A : Mat (Space I)) (τ t : ℝ)
    (hA : chart I A ∈ PacketSupport.algebra Bit s) :
    chart I (WorkSamples.spinAt (NativeDrive.control I τ) A DrivenContour.Chip.negI t) ∈
      PacketSupport.algebra Bit (spread s) := by
  let K := NativeDrive.control I τ
  unfold WorkSamples.spinAt
  change chart I (BranchExpansion.heat K (-(↑t * DrivenContour.Chip.negI)) *
    (DrivenContour.Chip.negI • A) * BranchExpansion.heat K ((t:ℂ) * DrivenContour.Chip.negI)) ∈ _
  rw [←mul_neg,←DrivenContour.Chip.inverse_time K (NativeDrive.control_herm τ) t,
    ←DrivenContour.Chip.evolution_as_heat,Matrix.mul_smul,Matrix.smul_mul,map_smul]
  exact (PacketSupport.algebra Bit (spread s)).smul_mem (pulse_support s A τ t hA) _

section Endpoint
variable {J : Type*} [Fintype J]

theorem energy_positive (rows : J → Seed I) : (energyMatrix rows).PosSemidef := by
  unfold energyMatrix CheckGate.H
  suffices h : ∀ s : Finset J, (∑ i ∈ s, (P rows i + Q rows i)).PosSemidef by exact h univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Mat (Space I)).PosSemidef)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have p : (P rows i).PosSemidef := by
      have z := Matrix.posSemidef_conjTranspose_mul_self (P rows i)
      unfold P at *
      rwa [penalty_hermitian _ (stabilizer_herm ..),penalty_projection _ (stabilizer_sq ..)] at z
    have q : (Q rows i).PosSemidef := by
      have z := Matrix.posSemidef_conjTranspose_mul_self (Q rows i)
      unfold Q at *
      rwa [penalty_hermitian _ (stabilizer_herm ..),penalty_projection _ (stabilizer_sq ..)] at z
    exact (p.add q).add ih

/-- The laboratory endpoint at the full CNOT duration and the identity
endpoint in the moving frame both have weighted norm at most one. -/
theorem endpoint_weighted (rows : J → Seed I) (css : ∀ i j, Orth (rows i) (rows j))
    {τ β : ℝ} (hτ : 0<τ) (hb : 0≤β) (phys : Bool) (t : ℝ)
    (finish : phys=true → t=τ) :
    ‖NormedSpace.exp ℂ ((β:ℂ) • energyMatrix rows) *
      NativeGaussianWork.spinEndpoint (NativeDrive.control I τ) phys t *
      NormedSpace.exp ℂ (((-2*β:ℝ):ℂ) • energyMatrix rows)‖ ≤ 1 := by
  cases phys
  · rw [NativeGaussianWork.spinEndpoint,if_neg (by decide : ¬false=true),Matrix.mul_one]
    rw [← Matrix.exp_add_of_commute ℂ _ _ (((Commute.refl _).smul_left _).smul_right _),
      ← add_smul]
    have e : (β:ℂ) + ((-2*β:ℝ):ℂ) = -(β:ℂ) := by push_cast; ring
    rw [e]
    exact CheckGate.negative_exp_contraction (energy_positive rows) hb
  · rw [finish rfl,NativeGaussianWork.spinEndpoint,if_pos rfl,NativeDrive.native_endpoint τ hτ]
    exact native_imaginary_time rows css hb

def pullAlg (V : Mat (Space I)) (h : Vᴴ*V=1) :
    Mat (Space I) →ₐ[ℂ] Mat (Space I) where
  toFun A := Vᴴ*A*V
  map_one' := by simp [h]
  map_zero' := by simp
  map_add' a b := by simp [Matrix.mul_add,Matrix.add_mul]
  map_mul' a b := by
    calc _ = Vᴴ*a*(1:Mat (Space I))*b*V := by simp only [Matrix.mul_one,Matrix.mul_assoc]
         _ = _ := by rw [← mul_eq_one_comm.mp h]; simp only [Matrix.mul_assoc]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,h]

private theorem pull_norm (V A : Mat (Space I)) (h : Vᴴ*V=1) : ‖pullAlg V h A‖=‖A‖ := by
  change ‖Vᴴ*A*V‖=_
  have hu := mul_eq_one_comm.mp h
  rw [Sylvester.right_norm hu,Sylvester.left_norm (by simpa using hu)]

private theorem pull_adj (V A : Mat (Space I)) (h : Vᴴ*V=1) :
    pullAlg V h (Aᴴ) = (pullAlg V h A)ᴴ := by
  change Vᴴ*Aᴴ*V = (Vᴴ*A*V)ᴴ
  simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem pulled_evolution (V H : Mat (Space I)) (hv : Vᴴ*V=1) (t : ℝ) :
    pullAlg V hv (evolution H t) = evolution (pullAlg V hv H) t := by
  unfold evolution
  rw [NormedSpace.map_exp ℂ (pullAlg V hv) (pullAlg V hv).toLinearMap.continuous_of_finiteDimensional,map_smul]

/-- The exact endpoint factor occurring in the ordered spin sample,
expressed in any supplied joint check eigenbasis. -/
theorem spin_endpoint_weighted (rows : J → Seed I) (css : ∀ i j, Orth (rows i) (rows j))
    (V : Mat (Space I)) (hv : Vᴴ*V=1) (e : Space I → ℝ) (checkBasis : pullAlg V hv (energyMatrix rows) = Diagonal.realDiag e)
    {τ β : ℝ} (hτ : 0<τ) (hb : 0≤β) (phys : Bool) (t : ℝ)
    (finish : phys=true → t=τ) :
    let K := pullAlg V hv (NativeDrive.control I τ)
    let E := NativeGaussianWork.spinEndpoint K phys t
    ‖SpinWords.heat e (2*β)*Eᴴ*SpinWords.heat e (-β)‖ ≤ 1 := by
  let F := pullAlg V hv
  let H := energyMatrix rows
  let K := NativeDrive.control I τ
  let G := NativeGaussianWork.spinEndpoint K phys t
  have mapped : F G = NativeGaussianWork.spinEndpoint (F K) phys t := by
    cases phys
    · simp [F,G,NativeGaussianWork.spinEndpoint]
    · exact pulled_evolution V K hv t
  have heatMap (s : ℝ) :
      F (NormedSpace.exp ℂ ((-(s:ℂ)) • H)) = SpinWords.heat e s := by
    rw [NormedSpace.map_exp ℂ F F.toLinearMap.continuous_of_finiteDimensional,map_smul]
    change NormedSpace.exp ℂ ((-(s:ℂ)) • pullAlg V hv (energyMatrix rows)) = _
    rw [checkBasis,←Complex.ofReal_neg,Diagonal.exp_realDiag]
    rfl
  have p := endpoint_weighted rows css hτ hb phys t finish
  rw [← pull_norm V _ hv, map_mul, map_mul] at p
  have h₁ : F (NormedSpace.exp ℂ ((β:ℂ) • H)) = SpinWords.heat e (-β) := by simpa using heatMap (-β)
  have h₂ : F (NormedSpace.exp ℂ (((-2*β:ℝ):ℂ) • H)) = SpinWords.heat e (2*β) := by
    have sc : (((-2*β:ℝ):ℂ)) = -((2*β:ℝ):ℂ) := by rw [neg_mul,Complex.ofReal_neg]
    rw [sc]
    exact heatMap (2*β)
  change ‖F (NormedSpace.exp ℂ ((β:ℂ) • H))*F G*
      F (NormedSpace.exp ℂ (((-2*β:ℝ):ℂ) • H))‖ ≤ 1 at p
  rw [h₁,mapped,h₂,← Matrix.l2_opNorm_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at p
  have herm (s : ℝ) : (SpinWords.heat e s)ᴴ=SpinWords.heat e s := by
    ext i j
    by_cases hs : i=j
    · subst j
      simpa only [SpinWords.heat,Diagonal.realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq]
        using Complex.conj_ofReal (Real.exp (-s*e i))
    · simp [SpinWords.heat,Diagonal.realDiag,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hs,Ne.symm hs]
  simpa only [herm,Matrix.mul_assoc] using p

end Endpoint

section RateBridge
variable {C : Type*} [Fintype C] [DecidableEq C]

private theorem pull_spinAt (V K A : Mat (Space I)) (hv : Vᴴ*V=1) (z : ℂ) (t : ℝ) :
    pullAlg V hv (WorkSamples.spinAt K A z t) =
      WorkSamples.spinAt (pullAlg V hv K) (pullAlg V hv A) z t := by
  let F := pullAlg V hv
  unfold WorkSamples.spinAt BranchExpansion.heat
  simp only [map_mul,map_smul,NormedSpace.map_exp ℂ (pullAlg V hv) F.toLinearMap.continuous_of_finiteDimensional]

private theorem remote_check (ops : C → Mat (Space I)) (patch : C → Finset (Bool × I))
    (s : Finset (Bool × I)) (A : Mat (Space I)) (hA : chart I A ∈ PacketSupport.algebra Bit s)
    (checkSupport : ∀ j, chart I (ops j) ∈ PacketSupport.algebra Bit (patch j))
    (j : C) (outside : j ∉ NativeSpinRates.incidentChecks patch s) : Commute (ops j) A := by
  have dis : Disjoint (patch j) s := by
    rw [disjoint_left]
    intro x hx hs
    exact outside (mem_biUnion.mpr ⟨x,hs,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
  have co := PacketSupport.disjoint_comm dis (checkSupport j) hA
  apply (chart I).injective
  simpa only [map_mul] using co.eq

/-- In the joint check eigenbasis, the actual rotated letter still commutes
with every check outside the incidence set of the doubled qubit patch. -/
theorem pulse_remote_check (V : Mat (Space I)) (hv : Vᴴ*V=1)
    (ops : C → Mat (Space I)) (patch : C → Finset (Bool × I))
    (s : Finset (Bool × I)) (A : Mat (Space I)) (hA : chart I A ∈ PacketSupport.algebra Bit s)
    (checkSupport : ∀ j, chart I (ops j) ∈ PacketSupport.algebra Bit (patch j))
    (τ t : ℝ) (j : C) (outside : j ∉ NativeSpinRates.incidentChecks patch (spread s)) :
    Commute (pullAlg V hv (ops j))
      (WorkSamples.spinAt (pullAlg V hv (NativeDrive.control I τ)) (pullAlg V hv A) DrivenContour.Chip.negI t) := by
  rw [← pull_spinAt]
  exact (remote_check ops patch (spread s) _ (real_letter_support s A τ t hA) checkSupport j outside).map
    (pullAlg V hv)

omit [Fintype I] in
theorem pulse_incident_count (patch : C → Finset (Bool × I)) (s : Finset (Bool × I)) (q : ℕ)
    (inc : ∀ i, (NativeSpinRates.siteChecks patch i).card ≤ q) :
    (NativeSpinRates.incidentChecks patch (spread s)).card ≤ 2*s.card*q :=
  (NativeSpinRates.incident_count patch (spread s) q inc).trans (Nat.mul_le_mul_right q (spread_card s))

/-- This is precisely the per-letter real-branch locality premise of the
native sampled spin and Gaussian Wick estimates. -/
theorem pulse_letter_local (V : Mat (Space I)) (hv : Vᴴ*V=1)
    (ops : C → Mat (Space I)) (patch : C → Finset (Bool × I)) (e : C → Space I → ℝ)
    (basis : ∀ j, pullAlg V hv (ops j) = Diagonal.realDiag (e j))
    (checkSupport : ∀ j, chart I (ops j) ∈ PacketSupport.algebra Bit (patch j))
    (checkLow : ∀ j i, 0 ≤ e j i) (checkHigh : ∀ j i, e j i ≤ 1)
    (s : Finset (Bool × I)) (A : Mat (Space I)) (hA : chart I A ∈ PacketSupport.algebra Bit s)
    (q w : ℕ) (inc : ∀ i, (NativeSpinRates.siteChecks patch i).card ≤ q) (width : s.card ≤ w)
    (τ t : ℝ) :
    ContourSpinCost.Local (∑ j, e j) (2*w*q : ℕ)
      (WorkSamples.spinAt (pullAlg V hv (NativeDrive.control I τ)) (pullAlg V hv A) DrivenContour.Chip.negI t) := by
  refine ContourSpinCost.local_of_checks e _ (NativeSpinRates.incidentChecks patch (spread s))
    checkLow checkHigh ?_ ?_
  · intro j hj
    rw [← basis j]
    exact pulse_remote_check V hv ops patch s A hA checkSupport τ t j hj
  · exact_mod_cast (pulse_incident_count patch s q inc).trans
      (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 width))

theorem bare_letter_local (V : Mat (Space I)) (hv : Vᴴ*V=1)
    (ops : C → Mat (Space I)) (patch : C → Finset (Bool × I)) (e : C → Space I → ℝ)
    (basis : ∀ j, pullAlg V hv (ops j) = Diagonal.realDiag (e j))
    (checkSupport : ∀ j, chart I (ops j) ∈ PacketSupport.algebra Bit (patch j))
    (checkLow : ∀ j i, 0 ≤ e j i) (checkHigh : ∀ j i, e j i ≤ 1)
    (s : Finset (Bool × I)) (A : Mat (Space I)) (hA : chart I A ∈ PacketSupport.algebra Bit s)
    (q w : ℕ) (inc : ∀ i, (NativeSpinRates.siteChecks patch i).card ≤ q) (width : s.card ≤ w) :
    ContourSpinCost.Local (∑ j, e j) (2*w*q : ℕ) (pullAlg V hv A) := by
  refine ContourSpinCost.local_of_checks e _ (NativeSpinRates.incidentChecks patch s) checkLow checkHigh ?_ ?_
  · intro j hj
    rw [← basis j]
    exact (remote_check ops patch s A hA checkSupport j hj).map (pullAlg V hv)
  · have count : (NativeSpinRates.incidentChecks patch s).card ≤ 2*w*q :=
      (NativeSpinRates.incident_count patch s q inc).trans
        (Nat.mul_le_mul_right q (by omega))
    exact_mod_cast count

/-- Instantiate the existing ordered spin-sample estimate with the native
pulse support and its weighted endpoint. The earlier bare heat locality
input is retained, while the real branch uses the actual drive. -/
theorem spin_sample_native_cnot {A F J : Type*} [Fintype J]
    (rows : J → Seed I) (css : ∀ i j, Orth (rows i) (rows j))
    (V : Mat (Space I)) (hv : Vᴴ*V=1)
    (ops : C → Mat (Space I)) (patch : C → Finset (Bool × I)) (e : C → Space I → ℝ)
    (basis : ∀ j, pullAlg V hv (ops j) = Diagonal.realDiag (e j))
    (total : pullAlg V hv (energyMatrix rows) = Diagonal.realDiag (∑ j, e j))
    (checkSupport : ∀ j, chart I (ops j) ∈ PacketSupport.algebra Bit (patch j))
    (checkLow : ∀ j i, 0 ≤ e j i) (checkHigh : ∀ j i, e j i ≤ 1)
    (site : A ⊕ F → Mat (Space I)) (sitePatch : A ⊕ F → Finset (Bool × I))
    (siteSupport : ∀ l, chart I (site l) ∈ PacketSupport.algebra Bit (sitePatch l))
    (q w : ℕ) (inc : ∀ i, (NativeSpinRates.siteChecks patch i).card ≤ q)
    (cw : ∀ j, (patch j).card ≤ w) (sw : ∀ j, (sitePatch j).card ≤ w)
    (caps : A ⊕ F → ℝ) (cap : ∀ l, ‖site l‖ ≤ caps l)
    (heatLocal : ∀ l, ContourSpinCost.Local (∑ j, e j) (2*w*q : ℕ) (pullAlg V hv (site l)))
    {τ β : ℝ} (hτ : 0<τ) (hb : 0≤β) (phys : Bool) (t : ℝ) (finish : phys=true → t=τ)
    (hist : DrivenContour.Chip.Quad (A ⊕ F) C)
    (a : Fin hist.1.1.1.1 → ℝ) (b : Fin hist.1.1.2.1 → ℝ)
    (c : Fin hist.1.2.1 → ℝ) (d : Fin hist.2.1 → ℝ)
    (ha : OrderedIntegrals.Ordered (2*β) a) (hc : OrderedIntegrals.Ordered β c) :
    let P := pullAlg V hv
    let K := P (NativeDrive.control I τ)
    let x := Real.exp (2*β*(2*w*q : ℕ))
    ‖NativeGaussianWork.spinSample β t K (fun j => Diagonal.realDiag (e j))
        (fun l => P (site l)) phys hist a b c d‖ ≤
      Fintype.card (Space I) *
        NativeWorkSum.wordWeight (fun l => x*caps l) (fun l => x*Sum.elim (fun _ => 1) caps l) hist := by
  dsimp only
  let P := pullAlg V hv
  let K := P (NativeDrive.control I τ)
  have kh : Kᴴ=K := by
    rw [← pull_adj V _ hv,NativeDrive.control_herm τ]
  have cNorm (j : C) : ‖Diagonal.realDiag (e j)‖ ≤ 1 := by
    apply Diagonal.diag_norm_le _ zero_le_one
    intro i
    simpa only [Complex.norm_real,Real.norm_of_nonneg (checkLow j i)] using checkHigh j i
  have sNorm (l : A ⊕ F) : ‖P (site l)‖ ≤ caps l :=
    (pull_norm V (site l) hv).le.trans (cap l)
  have lReal (l : C ⊕ (A ⊕ F)) (u : ℝ) :
      ContourSpinCost.Local (∑ j, e j) (2*w*q : ℕ) (WorkSamples.spinAt K
        (Sum.elim (fun j => Diagonal.realDiag (e j)) (fun i => P (site i)) l) DrivenContour.Chip.negI u) := by
    rcases l with j|l
    · change ContourSpinCost.Local (∑ j, e j) (2*w*q : ℕ)
        (WorkSamples.spinAt K (Diagonal.realDiag (e j)) DrivenContour.Chip.negI u)
      rw [← basis j]
      exact pulse_letter_local V hv ops patch e basis checkSupport checkLow checkHigh
        (patch j) (ops j) (checkSupport j) q w inc (cw j) τ u
    · exact pulse_letter_local V hv ops patch e basis checkSupport checkLow checkHigh
        (sitePatch l) (site l) (siteSupport l) q w inc (sw l) τ u
  have endBound := spin_endpoint_weighted rows css V hv (∑ j, e j) total hτ hb phys t finish
  have sampleBound := NativeSpinRates.spin_sample_bound e K (fun l => P (site l)) hb
    (by positivity : 0 ≤ ((2*w*q : ℕ):ℝ)) kh caps (fun _ => 1) sNorm cNorm heatLocal lReal phys t hist a b c d ha hc
  dsimp only at endBound sampleBound
  refine sampleBound.trans ?_
  apply mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) endBound)
  have p (l : A ⊕ F) : 0 ≤ caps l := (norm_nonneg _).trans (cap l)
  have r (l : C ⊕ (A ⊕ F)) : 0 ≤ Sum.elim (fun _ => (1:ℝ)) caps l := by
    cases l with
    | inl j => exact zero_le_one
    | inr j => exact p j
  unfold NativeWorkSum.wordWeight NativeWorkSum.weights
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (prod_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (p _)))
    (prod_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (r _))))
    (prod_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (p _))))
    (prod_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (r _)))

end RateBridge

end
end MemoryProofs.NativeCNOTSupport

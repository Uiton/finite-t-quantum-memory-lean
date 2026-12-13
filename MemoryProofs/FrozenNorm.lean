import MemoryProofs.CompressionDuhamel

namespace MemoryProofs.FrozenNorm
open Matrix MeasureTheory Thermal Gibbs SwapTransport Set Filter
open scoped Classical Matrix.L2OpNorm Interval Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

section Comparison
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Compare a norm with a primitive using a possibly different
norm-preserving frame at each anchor. Only its derivative at the
anchor is used. -/
theorem endpoint {a b : ℝ} (hab : a≤b) (G : ℝ → V) (f : ℝ → ℝ)
    (cG : ContinuousOn G (Icc a b)) (cf : ContinuousOn f (Icc a b))
    (anchor : ∀ u∈Ico a b, ∃ (W : ℝ → V) (v : V),
      HasDerivWithinAt W v (Ici u) u ∧ (∀ s,‖W s‖=‖G s‖) ∧ ‖v‖≤f u) :
    ‖G b‖≤‖G a‖+∫ s in a..b,f s := by
  let f₀ : ℝ → ℝ := IccExtend hab (fun s : Icc a b => f s)
  have cf₀ : Continuous f₀ := (continuousOn_iff_continuous_restrict.mp cf).Icc_extend'
  have eq (s : ℝ) (hs : s∈Icc a b) : f₀ s=f s := IccExtend_of_mem hab _ hs
  let F (s : ℝ) := ‖G a‖+∫ r in a..s,f₀ r
  have dF (s : ℝ) : HasDerivAt F (f₀ s) s := by
    apply HasDerivAt.const_add
    exact intervalIntegral.integral_hasDerivAt_right (cf₀.intervalIntegrable a s)
      cf₀.aestronglyMeasurable.stronglyMeasurableAtFilter cf₀.continuousAt
  have cF : ContinuousOn F (Icc a b) :=
    fun s _ => (dF s).continuousAt.continuousWithinAt
  have hb : ‖G b‖≤F b := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary
      (f:=fun s => ‖G s‖) cG.norm (by simp [F]) cF (fun s _ => (dF s).hasDerivWithinAt)
      _ ⟨hab,le_rfl⟩
    intro u hu r h
    obtain ⟨W,v,dW,ident,control⟩ := anchor u hu
    have bound : ‖v‖<r := control.trans_lt (by rwa [eq u (Ico_subset_Icc_self hu)] at h)
    exact (dW.liminf_right_slope_norm_le bound).mono (fun s hs => by
      rw [slope_def_field,div_eq_mul_inv,mul_comm]
      simpa only [ident] using hs)
  have eqInt : (∫ s in a..b,f₀ s)=(∫ s in a..b,f s) := by
    refine intervalIntegral.integral_congr (fun s hs => eq s ?_)
    rwa [uIcc_of_le hab] at hs
  simpa only [F,eqInt] using hb

end Comparison

variable {J R : Type*} [Fintype J] [Fintype R]
local instance : NormedAlgebra ℝ (Mat J) := NormedAlgebra.restrictScalars ℝ ℂ (Mat J)
local instance : NormedSpace ℝ (Matrix J R ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix J R ℂ)
local notation "g" => DrivenContour.Chip.negI

/-- Matrix composition on a rectangular column in the Euclidean
operator norm, viewed as a real continuous bilinear map. -/
def rectangularMul : Mat J →L[ℝ] Matrix J R ℂ →L[ℝ] Matrix J R ℂ :=
  IsBoundedBilinearMap.toContinuousLinearMap
    (f:=fun z : Mat J × Matrix J R ℂ => z.1*z.2) {
      add_left := Matrix.add_mul
      smul_left := Matrix.smul_mul
      add_right := Matrix.mul_add
      smul_right := fun c A B => Matrix.mul_smul A c B
      bound := ⟨1,zero_lt_one,fun X Y => by simpa only [one_mul] using Matrix.l2_opNorm_mul X Y⟩
    }

theorem rectangularMul_apply (A : Mat J) (Y : Matrix J R ℂ) :
    rectangularMul A Y=A*Y := rfl

theorem mul_continuousOn {s : Set ℝ} {A : ℝ → Mat J} {X : ℝ → Matrix J R ℂ}
    (ca : ContinuousOn A s) (cx : ContinuousOn X s) :
    ContinuousOn (fun t => A t*X t) s := by
  simpa only [Function.comp_apply,rectangularMul_apply] using
    (rectangularMul.continuous.comp_continuousOn ca).clm_apply cx

/-- The backward frozen propagator acts isometrically on every
rectangular column. Both directions use the operator norm. -/
theorem frozen_isometry (H : Mat J) (hH : Hᴴ=H) (s : ℝ) (Y : Matrix J R ℂ) :
    ‖(hold H hH).back s*Y‖=‖Y‖ := by
  let U := hold H hH
  apply le_antisymm
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg Y) (U.norm_back s))
  · have undo : U.u s*(U.back s*Y)=Y := by rw [← Matrix.mul_assoc,U.inverse,Matrix.one_mul]
    calc
      ‖Y‖ = ‖U.u s*(U.back s*Y)‖ := congrArg norm undo.symm
      _ ≤ ‖U.back s*Y‖ := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (U.norm_u s))

theorem frozen_cancel (H : Mat J) (hH : Hᴴ=H) (G : ℝ → Matrix J R ℂ)
    (E : Matrix J R ℂ) (u : ℝ)
    (deriv : HasDerivWithinAt G ((g • H)*G u+E) (Ici u) u) :
    HasDerivWithinAt (fun s => (hold H hH).back (s-u)*G s) E (Ici u) u := by
  let U := hold H hH
  have shift : HasDerivAt (fun s : ℝ => s-u) 1 u := (hasDerivAt_id u).sub_const u
  have d := (U.backward (u-u)).scomp (h:=fun s : ℝ => s-u) u shift
  have left : HasDerivWithinAt (fun s => U.back (s-u)) (-(g • H)) (Ici u) u := by
    change HasDerivAt (fun s => U.back (s-u)) (1 • (-(U.back (u-u)*(g • H)))) u at d
    exact (by simpa only [sub_self,U.startBack,Matrix.one_mul,one_smul] using d :
      HasDerivAt (fun s => U.back (s-u)) (-(g • H)) u).hasDerivWithinAt
  have product := rectangularMul.hasDerivWithinAt_of_bilinear left deriv
  have cancellation :
      U.back (u-u)*((g • H)*G u+E)+(-(g • H))*G u=E := by
    rw [sub_self,U.startBack,Matrix.one_mul,Matrix.neg_mul]
    abel
  simpa only [rectangularMul_apply,cancellation] using product

theorem driven_endpoint {a b : ℝ} (hab : a≤b)
    (H : ℝ → Mat J) (G E : ℝ → Matrix J R ℂ) (f : ℝ → ℝ)
    (cG : ContinuousOn G (Icc a b)) (cf : ContinuousOn f (Icc a b))
    (herm : ∀ u∈Ico a b,(H u)ᴴ=H u)
    (deriv : ∀ u∈Ico a b,HasDerivWithinAt G ((g • H u)*G u+E u) (Ici u) u)
    (cap : ∀ u∈Ico a b,‖E u‖≤f u) :
    ‖G b‖≤‖G a‖+∫ s in a..b,f s := by
  refine endpoint hab G f cG cf (fun u hu => ?_)
  exact ⟨_,E u,frozen_cancel (H u) (herm u hu) G (E u) u (deriv u hu),
    fun s => frozen_isometry (H u) (herm u hu) (s-u) (G s),cap u hu⟩

end
end MemoryProofs.FrozenNorm

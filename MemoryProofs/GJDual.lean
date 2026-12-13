import MemoryProofs.GJDescent

namespace MemoryProofs.GJDual
open Matrix MemoryProofs.GJTree MemoryProofs.GJThree MemoryProofs.GJQuaternion
open MemoryProofs.GJStalk MemoryProofs.GJDescent MemoryProofs.CSSProjectiveStalk
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {K L O E F k : Type*} [Field K] [Field L] [CommRing O] [IsLocalRing O]
  {a b : K} (A : Arithmetic a b L O) {n : ℕ}
  [Field E] [Field F] [Field k] [Fintype F] [CharP F 2]
  (P : Place a b E) (f : Reduction P.R F) (φ : F →+* k)

theorem inverse (h : ℕ) (c : Bool) (v w : Frame E) (u : A.Gamma n)
    (hv : u • endpoint P v c=endpoint P w c) :
    transport P f φ h c v.val (loc A P n u) w.val *
      transport P f φ h c w.val (loc A P n u⁻¹) v.val=1 := by
  have back : u⁻¹ • endpoint P w c=endpoint P v c := by rw [← hv,inv_smul_smul]
  rw [← cocycle _ _ _ _ _ _ _ _ _ _ (carries A P w v u⁻¹ c back) (carries A P v w u c hv),
    ← map_mul,mul_inv_cancel,map_one]
  have lt : degree (Fintype.card F) h c < Fintype.card F := by
    obtain ⟨l,r,_⟩ := degrees _ h (Fintype.card_pos (α:=F))
    cases c
    · exact l
    · exact r
  simp only [transport,sigma,changeFrame,side,inv_one,mul_one,inv_mul_cancel,
    Reduction.read_one,CSSStalkAction.chart_one φ _ _ lt]

variable {J : Type*} [Fintype J]

def aggregate (h : ℕ) (c : Bool) (v : Frame E) (e : J → Frame E) (δ : J → A.Gamma n) :
    Matrix J (Index F h c) k := fun j => row A P f φ h c v (e j) (δ j) ()

/-- All incident rows use one vertex frame. Independent edge changes
therefore act on the annihilator by reciprocal weights. -/
theorem annihilator (kill : f.val P.π=0) (h : ℕ) (c : Bool)
    (v w : Frame E) (e s : J → Frame E) (u : A.Gamma n) (δ t : J → A.Gamma n)
    (inc : ∀ j, δ j • endpoint P (e j) c=endpoint P v c)
    (hv : u • endpoint P v c=endpoint P w c)
    (he : ∀ j d, t j • endpoint P (e j) d=endpoint P (s j) d) :
    let C := aggregate A P f φ h c v e δ
    let D := aggregate A P f φ h c w s (fun j => u*δ j*(t j)⁻¹)
    let z := fun j => weight P f φ h (changeFrame (e j).val (loc A P n (t j)) (s j).val)
    (∀ j, z j ≠ 0) ∧ ∀ y : J → k,
      Dᵀ *ᵥ (fun j => (z j)⁻¹*y j)=0 ↔ Cᵀ *ᵥ y=0 := by
  intro C D z
  classical
  let T := transport P f φ h c v.val (loc A P n u) w.val
  let U := transport P f φ h c w.val (loc A P n u⁻¹) v.val
  have inv : T*U=1 := inverse A P f φ h c v w u hv
  have r j := rebase A P f φ kill h c v (e j) w (s j) (δ j) u (t j) (inc j) hv (he j)
  have ne (j) : z j≠0 := (r j).2.1
  have eq : D*T=diagonal z*C := by
    ext j i
    rw [diagonal_mul]
    exact congrFun (congrFun (r j).2.2 ()) i
  refine ⟨ne,fun y => ?_⟩
  let y' := fun j => (z j)⁻¹*y j
  have e₁ : (diagonal z)ᵀ *ᵥ y'=y := by
    ext j
    simp [Matrix.mulVec,dotProduct,diagonal_apply,ite_mul,y',← mul_assoc,ne]
  have e₂ : Tᵀ *ᵥ (Dᵀ *ᵥ y')=Cᵀ *ᵥ y := by
    rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,eq,Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec,e₁]
  change Dᵀ *ᵥ y'=0 ↔ _
  rw [← e₂]
  constructor
  · intro e
    rw [e,Matrix.mulVec_zero]
  · intro e
    have t₀ := congrArg (Uᵀ.mulVec) e
    rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,inv,Matrix.transpose_one,
      Matrix.one_mulVec,Matrix.mulVec_zero] at t₀
    exact t₀

end
end MemoryProofs.GJDual

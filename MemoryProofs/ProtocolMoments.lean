import MemoryProofs.DrivenContour
import MemoryProofs.PhysicalMoments

namespace MemoryProofs.ProtocolMoments
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Gibbs MemoryProofs.DrivenContour MemoryProofs.DrivenContour.Chip
open MemoryProofs.BranchExpansion MemoryProofs.PhysicalMoments MemoryProofs.MomentEstimates MemoryProofs.LabelledDyson
open scoped Matrix.L2OpNorm BigOperators
noncomputable section
variable {I A F C : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype F] [Fintype C]

def isField : A ⊕ F → Bool := Sum.elim (fun _ => false) (fun _ => true)
variable (P : Chip I (A ⊕ F) C)

def partition (β : ℝ) := (heat P.H (-(β:ℂ))).trace.re
def forward (β : ℝ) (h : 0≤β) : Expansion (History (A ⊕ F)) (heat P.H (-(β:ℂ))) :=
  (heatBranch P.free P.perturbation (-1) β h).changeTarget (by simp [H])

def code (K : Mat I) (B β : ℝ) (h : 0≤β) :=
  (P.heatPlus β h).left ((B:ℂ) • (K^2))

theorem divided_re (x : ℂ) (B : ℝ) : (x/(B:ℂ)).re=x.re/B := by
  rw [div_eq_mul_inv,← Complex.ofReal_inv,mul_comm,Complex.re_ofReal_mul]; ring

theorem clean (u : Params) (K : Mat I) {B : ℝ} (hb : 0≤u.β) (bp : 0<B) (zp : 0<partition P u.β)
    (fwd : ∀ k n, ‖(forward P u.β hb).byOrder (counts isField) B k n‖≤
      (2:ℝ)^u.M*envelope u.M u.v (u.M*u.β*u.ε) (u.β*u.g) 0 k n)
    (rev : ∀ k n, ‖(code P K B u.β hb).byOrder (counts isField) 1 k n‖≤
      1*envelope u.M u.vβ (u.M*u.β*u.ε*u.A₀) (u.β*u.g*u.A₀) 0 k n) :
    Thermal.expect (K^2) (equilibrium P.H u.β (partition P u.β))⁻¹≤Real.exp (u.M*u.c) := by
  apply clean_matrix u P.H K zp bp ⟨_,fwd⟩ ⟨_,rev⟩
  · rw [Expansion.trace_orders,divided_re]; rfl
  · rw [Expansion.trace_orders,Complex.ofReal_one,div_one,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]; rfl

theorem pulse (u : Params) (hd : P.driveFreeᴴ=P.driveFree) (hh : (P.H+P.control)ᴴ=P.H+P.control)
    (physical : Bool) {B t : ℝ} (hb : 0≤u.β) (ht : 0≤t) (bp : 0<B) (zp : 0<partition P u.β)
    (lower : Real.exp (-u.M*(u.β*u.ε+u.Lb))≤partition P u.β/B)
    (orders : ∀ k n, ‖(P.workExpansion hd physical u.β t hb ht).byOrder (workDegree isField) B k n‖≤
      (2:ℝ)^u.M*envelope u.M u.v₂ (u.M*u.A*(u.L*u.ε+2*u.q*u.τ)) (u.g*u.A*u.L) 0 k n) :
    Thermal.expect ((push (P.X physical t) (equilibrium P.H u.β (partition P u.β)))^2)
      (equilibrium P.H u.β (partition P u.β))⁻¹≤Real.exp (u.M*u.w) := by
  rw [P.petz_work hd hh physical u.β t hb ht bp zp isField]
  apply MomentEstimates.pulse _ u.M u.β u.ε u.Lb u.A u.L u.q u.τ u.g u.v₂ _ _ _ lower orders
  exact div_le_div_of_nonneg_right (Complex.re_le_norm _) (div_nonneg zp.le bp.le)

/-- On the longer part of the equilibrium strip, keep all scalar disorder
inside the spin Hamiltonian. Only the short part expands it into letters. -/
def longFree := P.free+∑ a, P.perturbation (.inl a)
def longBranch (t : ℝ) (ht : 0≤t) : Expansion (History F) (heat P.H (-(t:ℂ))) :=
  (heatBranch (longFree P) (fun j => P.perturbation (.inr j)) (-1) t ht).changeTarget (by
    simp [H,longFree,Fintype.sum_sum_type,add_assoc])

abbrev Strip (A F : Type*) := History F × History (A ⊕ F)
def strip (O : Mat I) (β T : ℝ) (ht : 0≤T) (h : T≤β) :
    Expansion (Strip A F) (heat P.H (-(β:ℂ))*O) :=
  (((longBranch P (β-T) (sub_nonneg.mpr h)).product (forward P T ht)).right O).changeTarget (by
    unfold heat; rw [← Matrix.exp_add_of_commute ℂ _ _ (((Commute.refl P.H).smul_left _).smul_right _),← add_smul]
    push_cast; ring_nf)

def stripDegree (w : Strip A F) : ℕ × ℕ :=
  ((counts isField w.2).1,(counts isField w.2).2+w.1.1)

theorem counts_length {D : Type*} (f : D → Bool) (w : History D) :
    (counts f w).1+(counts f w).2=w.1 := by
  unfold counts
  have h := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin w.1))) (p := fun i => f (w.2 i)=false)
  simpa using h

omit [Fintype A] [Fintype F] in
theorem short_length (w : Strip A F) : w.2.1≤(stripDegree w).1+(stripDegree w).2 := by
  have h := counts_length isField w.2; unfold stripDegree; dsimp only; omega

def part {α : Type*} {X : Mat I} (E : Expansion α X) (s : Set α) :
    Expansion s (∑' a : s, E.term a) :=
  ⟨fun a => E.term a,E.absolute.subtype _,(E.absolute.subtype _).of_norm.hasSum⟩

def low (u : Params) : Set (Strip A F) := {w | (w.2.1:ℝ)≤u.γ*u.M}

def lowOrders (u : Params) (O : Mat I) (ht : 0≤u.T) (h : u.T≤u.β) (B : ℝ) :=
  (part (strip P O u.β u.T ht h) (low u)).byOrder (fun a => stripDegree a.val) B
def highOrders (u : Params) (O : Mat I) (ht : 0≤u.T) (h : u.T≤u.β) (B : ℝ) :=
  (part (strip P O u.β u.T ht h) (low u)ᶜ).byOrder (fun a => stripDegree a.val) B

theorem high_support (u : Params) (O : Mat I) (ht : 0≤u.T) (h : u.T≤u.β) (B : ℝ) (k n : ℕ)
    (small : ((k+n:ℕ):ℝ)<u.γ*u.M) : highOrders P u O ht h B k n=0 := by
  unfold highOrders Expansion.byOrder
  haveI : IsEmpty ((fun a : ↥((low (A := A) (F := F) u)ᶜ) => stripDegree a.val) ⁻¹' {(k,n)}) := ⟨by
    intro a
    have deg : stripDegree a.val.val=(k,n) := a.property
    have len := short_length a.val.val; rw [deg] at len
    have leq : (a.val.val.2.1:ℝ)≤((k+n:ℕ):ℝ) := by exact_mod_cast len
    exact a.val.property (leq.trans small.le)⟩
  exact tsum_empty

theorem strip_series (u : Params) (O : Mat I) (ht : 0≤u.T) (h : u.T≤u.β) (B : ℝ) :
    value (lowOrders P u O ht h B)+value (highOrders P u O ht h B)=(heat P.H (-(u.β:ℂ))*O).trace/(B:ℂ) := by
  let E := strip P O u.β u.T ht h
  have e := E.absolute.of_norm.tsum_subtype_add_tsum_subtype_compl (low u)
  rw [E.identity.tsum_eq] at e
  unfold lowOrders highOrders; rw [Expansion.trace_orders,Expansion.trace_orders,← add_div,← Matrix.trace_add]
  exact congrArg (fun X : Mat I => X.trace/(B:ℂ)) e

theorem pinned (u : Params) (O : Mat I) (p : ℕ) {B : ℝ} (bp : 0<B) (zp : 0<partition P u.β)
    (ht : 0≤u.T) (h : u.T≤u.β) (hz : 1≤u.z) (hv : 0≤u.v) (hs : 0≤(u.M:ℝ)*u.T*u.ε) (hx : 0≤u.β*u.g)
    (partitionLower : Real.exp (-u.M*u.Lb)≤partition P u.β/B)
    (short : ∀ k n, ‖lowOrders P u O ht h B k n‖≤((2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε)*Real.exp (-u.M*(u.T*u.b/2)))*
      envelope u.M u.v (u.M*u.T*u.ε) (u.β*u.g) p k n)
    (long : ∀ k n, ‖highOrders P u O ht h B k n‖≤((2:ℝ)^u.M*Real.exp (u.M*u.T*u.ε))*
      envelope u.M u.v (u.M*u.T*u.ε) (u.β*u.g) p k n) :
    Thermal.expect (equilibrium P.H u.β (partition P u.β)) O≤
      2*PinnedWick.shifted u.v (u.z*u.β*u.g*u.v) p*Real.exp (-u.h*u.M) := by
  apply pinned_gibbs u ⟨_,_,short,long,high_support P u O ht h B⟩ hz hv hs hx _ _ partitionLower
  rw [← Complex.add_re,strip_series,divided_re]
  unfold Thermal.expect equilibrium
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_inv,Complex.re_ofReal_mul]
  unfold heat; field_simp

end
end MemoryProofs.ProtocolMoments

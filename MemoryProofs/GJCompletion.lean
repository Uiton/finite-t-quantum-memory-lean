import MemoryProofs.GJBase

namespace MemoryProofs.GJCompletion
open scoped NumberField WithZero
open Valuation IsLocalRing Filter Topology Multiplicative
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {L : Type*} [Field L] [Valued L ℤₘ₀]

abbrev R (L : Type*) [Field L] [Valued L ℤₘ₀] := (Valued.v (R:=L)).valuationSubring

def cut (n : ℕ) : ℤₘ₀ := ↑(ofAdd (-(n:ℤ)))

theorem below {z : ℤₘ₀} (nz : z≠0) : ∃ n, cut n < z := by
  cases z with
  | zero => contradiction
  | coe a =>
    refine ⟨a.toAdd.natAbs+1,?_⟩
    rw [cut,WithZero.coe_lt_coe,← toAdd_lt,toAdd_ofAdd]
    omega

theorem step (z : ℤₘ₀) : z < 1 ↔ z ≤ cut 1 := by
  cases z with
  | zero => exact iff_of_true zero_lt_one zero_le'
  | coe a =>
    rw [cut,WithZero.coe_lt_one,WithZero.coe_le_coe,← toAdd_lt,← toAdd_le,toAdd_one,toAdd_ofAdd]
    omega

theorem divides (x y : R L) : x ∣ y ↔ Valued.v (y:L) ≤ Valued.v (x:L) :=
  (integer.integers (Valued.v (R:=L))).dvd_iff_le (x:=x) (y:=y)

theorem principal {p : R L} (hp : Valued.v (p:L)=cut 1) :
    maximalIdeal (R L) = Ideal.span {p} := by
  ext x
  rw [Valuation.mem_maximalIdeal_iff,Ideal.mem_span_singleton,divides,hp,step]

theorem congr {p : R L} (hp : Valued.v (p:L)=cut 1) (x y : R L) (n : ℕ) :
    x ≡ y [SMOD (maximalIdeal (R L)^n • ⊤ : Submodule (R L) (R L))] ↔
      Valued.v ((x:L)-y) ≤ cut n := by
  rw [SModEq.sub_mem]
  change x-y ∈ maximalIdeal (R L)^n * (⊤ : Ideal (R L)) ↔ _
  rw [Ideal.mul_top,principal hp,Ideal.span_singleton_pow,Ideal.mem_span_singleton,divides]
  change Valued.v ((x:L)-y) ≤ Valued.v ((p:L)^n) ↔ _
  rw [map_pow,hp,cut,cut,← WithZero.coe_pow,← ofAdd_nsmul]
  simp


theorem adic [CompleteSpace L] {p : R L} (hp : Valued.v (p:L)=cut 1) :
    IsAdicComplete (maximalIdeal (R L)) (R L) where
  haus' x h := by
    apply Subtype.ext
    by_contra ne
    obtain ⟨n,lt⟩ := below ((Valuation.ne_zero_iff Valued.v).mpr (show (x:L) ≠ 0 from ne))
    exact (not_le_of_gt lt) (by simpa using (congr hp x 0 n).mp (h n))
  prec' f h := by
    let g := fun n => (f n : L)
    have c : Cauchy (map g atTop) := by
      refine Valued.cauchy_iff.mpr ⟨inferInstance,fun γ => ?_⟩
      obtain ⟨n,lt⟩ := below γ.ne_zero
      refine ⟨{x | Valued.v (g n-x) ≤ cut n},?_,fun x hx y hy => ?_⟩
      · exact (eventually_ge_atTop n).mono fun m hm => (congr hp _ _ n).mp (h hm)
      · rw [show y-x=(g n-x)-(g n-y) by ring]
        exact lt_of_le_of_lt ((Valued.v.map_sub _ _).trans (max_le hx hy)) lt
    obtain ⟨l,hl⟩ := CompleteSpace.complete c
    have near (n : ℕ) : Valued.v (g n-l) ≤ cut n := by
      have lim : ∀ᶠ m in atTop, Valued.v (g m-l) < cut n :=
        (show Tendsto g atTop (𝓝 l) from hl).eventually
          (Valued.mem_nhds.mpr ⟨Units.mk0 (cut n) WithZero.coe_ne_zero,Set.Subset.rfl⟩)
      obtain ⟨m,hm,he⟩ := (lim.and (eventually_ge_atTop n)).exists
      rw [show g n-l=(g n-g m)+(g m-l) by ring]
      exact (Valued.v.map_add _ _).trans (max_le ((congr hp _ _ n).mp (h he)) hm.le)
    have mem : Valued.v l ≤ 1 := by
      have hz : Valued.v (g 0-l) ≤ 1 := by simpa [cut] using near 0
      calc
        _ = Valued.v (g 0-(g 0-l)) := by ring_nf
        _ ≤ 1 := (Valued.v.map_sub _ _).trans (max_le (f 0).property hz)
    exact ⟨⟨l,mem⟩,fun n => (congr hp _ _ n).mpr (near n)⟩

end
end MemoryProofs.GJCompletion

import MemoryProofs.CSSFrame
import MemoryProofs.Barrier
import Mathlib.Algebra.BigOperators.Pi

namespace MemoryProofs.BinarySection
open MemoryProofs.Barrier MemoryProofs.SafeSwap MemoryProofs.CSSFrame Finset
open scoped BigOperators
noncomputable section

variable {I J J' : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype J']
def supp (x : Bits I) := univ.filter (fun i => x i ≠ 0)

omit [DecidableEq I] in
theorem weight_sub (x y : Bits I) : weight (x-y) ≤ weight x+weight y := by
  classical
  have sub : supp (x-y) ⊆ supp x ∪ supp y := by
    intro i hi; simp only [supp,mem_filter,mem_univ,true_and,Pi.sub_apply,mem_union] at hi ⊢
    by_contra! h; exact hi (by rw [h.1,h.2,sub_zero])
  exact (card_le_card sub).trans (card_union_le ..)

omit [DecidableEq I] [Fintype J] in
/-- A minimum-weight representative for a realizable syndrome, including any
deterministic tie break, corrects below half the sector distance. -/
theorem minimum_corrects (H : Bits I →+ Bits J) (stab : AddSubgroup (Bits I))
    (d : ℕ) (distance : ∀ u, H u=0 → u ∉ stab → d ≤ weight u)
    (x rep : Bits I) (same : H rep=H x) (minimum : weight rep ≤ weight x)
    (short : 2*weight x < d) : x-rep ∈ stab := by
  by_contra h
  have low := distance (x-rep) (by rw [map_sub,same,sub_self]) h
  have high := weight_sub x rep
  omega

omit [DecidableEq I] [Fintype J] in
theorem attained (H : Bits I →+ Bits J) (x : Bits I) :
    ∃ y, H y=H x ∧ weight y=kernelDist H x := by
  rw [min_syndrome_weight]
  exact Nat.sInf_mem (⟨weight x,x,rfl,rfl⟩ : {n | ∃ y, H y=H x ∧ weight y=n}.Nonempty)

def column (H : Bits I →+ Bits J) (i : I) := H (Pi.single i 1)

omit [Fintype J] in
theorem support_syndrome (H : Bits I →+ Bits J) (x : Bits I) :
    ((supp x).toList.map (column H)).sum = H x := by
  classical
  rw [Finset.sum_map_toList]
  unfold column supp
  rw [← map_sum]
  apply congrArg H
  ext i
  simp only [Finset.sum_apply,Pi.single_apply]
  rw [Finset.sum_ite_eq]
  by_cases h : x i=0
  · simp [h]
  · have nz : x i=1 := by
      generalize hv : x i=z at h ⊢
      fin_cases z <;> first | rfl | exact (h rfl).elim
    simp [h,nz]

omit [Fintype J] [Fintype J'] in
/-- Realizing the minimum syndrome weights independently yields an actual safe
Pauli column, even when the two chosen supports intersect. -/
theorem safe_of_kernel_dist (H : Bits I →+ Bits J) (H' : Bits I →+ Bits J')
    (x z : Bits I) (r : ℝ) (hx : (kernelDist H x : ℝ) ≤ r) (hz : (kernelDist H' z : ℝ) ≤ r) :
    Safe (column H) (column H') r (H x,H' z) := by
  obtain ⟨y,hy,wy⟩ := attained H x
  obtain ⟨w,hw,ww⟩ := attained H' z
  apply safe_of_sectors
  · exact ⟨(supp y).toList,(support_syndrome H y).trans hy,by simpa [supp,weight,← wy] using hx⟩
  · exact ⟨(supp w).toList,(support_syndrome H' w).trans hw,by simpa [supp,weight,← ww] using hz⟩

end
end MemoryProofs.BinarySection

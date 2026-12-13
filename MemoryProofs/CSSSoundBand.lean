import MemoryProofs.SyndromeEnergy

namespace MemoryProofs.CSSSoundBand
open Finset MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.SyndromeEnergy MemoryProofs.BinarySection
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]

private theorem support_range {Y : Type*} [Fintype Y] (M : Bits I →+ Bits Y) (a : Bits I) :
    (((supp a).toList).map (rangeColumn M)).sum=M.rangeRestrict a := by
  apply Subtype.ext
  change M.range.subtype (((supp a).toList.map (rangeColumn M)).sum)=M a
  rw [map_list_sum,List.map_map]
  exact support_syndrome M a

/-- A closed low-energy band sits inside the physical representative
radius supplied by two-sided CSS soundness. -/
theorem closed_energy_safe (H : Bits I →+ Bits X) (K : Bits I →+ Bits Z)
    {κ cut : ℝ} (hκ : 0<κ) (hx : Sound H κ) (hz : Sound K κ)
    {s : H.range × K.range} (hs : penaltyEnergy H K s≤cut) :
    Safe (rangeColumn H) (rangeColumn K) (cut/κ) s := by
  classical
  obtain ⟨x,z,ex,ez,h⟩ := representative_budget H K hκ hx hz s
  have wt : (weight x:ℝ)+(weight z:ℝ)≤cut/κ := h.trans (div_le_div_of_nonneg_right hs hκ.le)
  apply CSSFrame.safe_of_sectors
  · refine ⟨(supp x).toList,(support_range H x).trans ex,?_⟩
    simpa only [Finset.length_toList] using
      (show (weight x:ℝ)≤cut/κ by linarith [Nat.cast_nonneg (α := ℝ) (weight z)])
  · refine ⟨(supp z).toList,(support_range K z).trans ez,?_⟩
    simpa only [Finset.length_toList] using
      (show (weight z:ℝ)≤cut/κ by linarith [Nat.cast_nonneg (α := ℝ) (weight x)])

/-- A distance proportional to system size accommodates the fixed
backward-cone radius as well as pulse and static local margins. -/
theorem admissible_extensive_bands (κ d energy width cone : ℝ)
    (hκ : 0<κ) (he : 0≤energy) (margin : 2*energy/κ<d) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      energy*M/κ+width<d*M ∧ 2*(energy*M/κ)<d*M ∧ cone<d*M := by
  obtain ⟨M₁,localBounds⟩ := extensive_margins (d := width) hκ margin he
  have dh : 0<d := (div_nonneg (mul_nonneg (by norm_num) he) hκ.le).trans_lt margin
  obtain ⟨M₂,h₂⟩ := exists_nat_gt (cone/d)
  refine ⟨max M₁ M₂,fun M hM => ?_⟩
  obtain ⟨a,b⟩ := localBounds M ((le_max_left _ _).trans hM)
  have high : cone/d<(M:ℝ) := h₂.trans_le (by exact_mod_cast (le_max_right _ _).trans hM)
  exact ⟨a,b,by simpa only [mul_comm] using (div_lt_iff₀ dh).mp high⟩

end
end MemoryProofs.CSSSoundBand

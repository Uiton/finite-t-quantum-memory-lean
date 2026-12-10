import MemoryProofs.Diagonal
import Mathlib.Data.ZMod.Basic

namespace MemoryProofs.Barrier
open Matrix MemoryProofs.Diagonal
open scoped BigOperators ComplexOrder
noncomputable section
abbrev Bits (I : Type*) := I → ZMod 2
def weight {I : Type*} [Fintype I] (x : Bits I) : ℕ := (Finset.univ.filter (fun i => x i ≠ 0)).card
variable {I J J' Ω : Type*} [Fintype I] [Fintype J] [Fintype J']

def kernelDist (H : Bits I →+ Bits J) (x : Bits I) : ℕ :=
  sInf (Set.range fun k : H.ker => weight (x-k.1))

omit [Fintype J] in
theorem min_syndrome_weight (H : Bits I →+ Bits J) (x : Bits I) :
    kernelDist H x = sInf {w | ∃ y, H y = H x ∧ weight y = w} := by
  unfold kernelDist; congr 1
  ext w; constructor
  · rintro ⟨k,rfl⟩
    exact ⟨x-k.1,by rw [map_sub,show H k.1 = 0 from k.2,sub_zero],rfl⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨x-y,by change H (x-y)=0; rw [map_sub,hy,sub_self]⟩,?_⟩
    simp

def Sound (H : Bits I →+ Bits J) (κ : ℝ) : Prop :=
  ∀ x, κ * (kernelDist H x : ℝ) ≤ (weight (H x) : ℝ)
def Unsafe (H : Bits I →+ Bits J) (H' : Bits I →+ Bits J') (r : ℝ) (x z : Bits I) : Prop :=
  r ≤ (kernelDist H x : ℝ) ∨ r ≤ (kernelDist H' z : ℝ)
def energy (H : Bits I →+ Bits J) (H' : Bits I →+ Bits J') (E₀ : ℝ) (x z : Bits I) :=
  E₀ + 2*((weight (H x) : ℝ) + (weight (H' z) : ℝ))

theorem energy_barrier {H : Bits I →+ Bits J} {H' : Bits I →+ Bits J'}
    {κ r E₀ : ℝ} (hk : 0≤κ) (h : Sound H κ) (h' : Sound H' κ) {x z : Bits I}
    (bad : Unsafe H H' r x z) : E₀+2*κ*r ≤ energy H H' E₀ x z := by
  unfold energy
  rcases bad with a | a
  · have b := (mul_le_mul_of_nonneg_left a hk).trans (h x)
    have hz : 0 ≤ (weight (H' z) : ℝ) := by positivity
    linarith
  · have b := (mul_le_mul_of_nonneg_left a hk).trans (h' z)
    have hx : 0 ≤ (weight (H x) : ℝ) := by positivity
    linarith

/-- Compression to the basis vectors of the collar. The two-unit coefficient
is for minus-stabilizer Hamiltonians; listed dependent rows are counted. -/
theorem compressed_barrier [Fintype Ω] [DecidableEq Ω] (x z : Ω → Bits I)
    {H : Bits I →+ Bits J} {H' : Bits I →+ Bits J'} {κ c d E₀ : ℝ}
    (hk : 0≤κ) (h : Sound H κ) (h' : Sound H' κ)
    [DecidablePred (fun i => Unsafe H H' (c*d) (x i) (z i))] :
    (realDiag (fun i : {i // Unsafe H H' (c*d) (x i) (z i)} => energy H H' E₀ (x i) (z i)) -
     realDiag (fun _ => E₀ + 2*κ*(c*d))).PosSemidef :=
  realDiag_mono (fun (i : {i // Unsafe H H' (c*d) (x i) (z i)}) => energy_barrier hk h h' i.property)

end
end MemoryProofs.Barrier

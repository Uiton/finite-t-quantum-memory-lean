import MemoryProofs.PacketDefect
import Mathlib.Data.Finset.Card

namespace MemoryProofs.PacketIncidence
open Matrix Finset MemoryProofs.Thermal
open scoped BigOperators Matrix.L2OpNorm
noncomputable section
variable {X J : Type*} [DecidableEq X] [Fintype J] [DecidableEq J]

def touching (patch : Finset X) (supp : J → Finset X) : Finset J :=
  patch.biUnion fun i => univ.filter fun j => i ∈ supp j

theorem mem_touching {patch : Finset X} {supp : J → Finset X} {j : J} :
    j ∈ touching patch supp ↔ ∃ i ∈ patch, i ∈ supp j := by
  simp [touching]

theorem cardinal (patch : Finset X) (supp : J → Finset X) (d : ℕ)
    (deg : ∀ i ∈ patch, (univ.filter fun j => i ∈ supp j).card ≤ d) :
    (touching patch supp).card ≤ patch.card*d := by
  refine card_biUnion_le.trans ?_
  simpa using (sum_le_sum (fun i hi => deg i hi) :
    (∑ i ∈ patch, (univ.filter fun j => i ∈ supp j).card) ≤ ∑ _i ∈ patch, d)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The overlap budget follows from bounded support, site incidence, and a
bound on individual strengths, regardless of the size of a circuit layer. -/
theorem prefix_from_incidence (H : J → Mat I) (supp : J → Finset X)
    (blocks : List (Finset J)) (A : Mat I) (patch : Finset X)
    (d : ℕ) (deg : ∀ i ∈ patch, (univ.filter fun j => i ∈ supp j).card ≤ d)
    (comm : ∀ j, Disjoint patch (supp j) → Commute A (H j))
    (herm : ∀ j, (H j)ᴴ=H j) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (strength : ∀ j, ‖H j‖ ≤ h) :
    let hs := blocks.map fun b => ∑ j ∈ b, H j
    ‖PacketDefect.layers hs t*A*(PacketDefect.layers hs t)ᴴ-A‖ ≤
      2*t*blocks.length*(patch.card*d*h)*‖A‖ := by
  let near := touching patch supp
  have far (j : J) (hj : j ∉ near) : Commute A (H j) :=
    comm j (Finset.disjoint_left.mpr (fun i hi hj' => hj (mem_touching.mpr ⟨i,hi,hj'⟩)))
  have hcard : (near.card:ℝ) ≤ patch.card*d := by exact_mod_cast cardinal patch supp d deg
  apply PacketDefect.prefix_overlap H blocks A near far herm ht
  intro b _
  calc _ ≤ ∑ _j ∈ b ∩ near, h := sum_le_sum (fun j _ => strength j)
       _ = ((b ∩ near).card:ℝ)*h := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right
         ((by exact_mod_cast card_le_card (inter_subset_right (s₁ := b) (s₂ := near)) :
           ((b ∩ near).card:ℝ) ≤ near.card).trans hcard) hh

omit [DecidableEq J] in
/-- A finite collection of nonempty local supports has total raw weight
controlled by its site incidence. Each term is charged at least once. -/
theorem raw_sum [Fintype X] (supp : J → Finset X) (a : J → ℝ) {m : ℝ}
    (pos : ∀ j, 0 ≤ a j) (nonempty : ∀ j, (supp j).Nonempty)
    (budget : ∀ i : X, ∑ j ∈ univ.filter (fun j => i ∈ supp j), a j ≤ m) :
    (∑ j, a j) ≤ (Fintype.card X:ℝ)*m := by
  have one (j : J) : a j ≤ ∑ i : X, if i ∈ supp j then a j else 0 := by
    obtain ⟨i,hi⟩ := nonempty j
    have h := single_le_sum (f := fun i : X => if i ∈ supp j then a j else 0)
      (fun x _ => ite_nonneg (pos j) le_rfl) (mem_univ i)
    simpa only [hi,if_true] using h
  calc _ ≤ ∑ j, ∑ i : X, if i ∈ supp j then a j else 0 := sum_le_sum (fun j _ => one j)
       _ = ∑ i : X, ∑ j ∈ univ.filter (fun j => i ∈ supp j), a j := by rw [sum_comm]; simp only [sum_filter]
       _ ≤ ∑ _i : X, m := sum_le_sum (fun i _ => budget i)
       _ = _ := by simp

/-- With at most p layers and at most q sites per term, the local preceding
errors sum to an extensive quantity with a coefficient independent of volume. -/
theorem raw_defect [Fintype X] (H : J → Mat I) (supp : J → Finset X)
    (preceding : J → List (Finset J)) (p q d : ℕ)
    (plen : ∀ j, (preceding j).length ≤ p) (size : ∀ j, (supp j).card ≤ q)
    (deg : ∀ i : X, (univ.filter fun j => i ∈ supp j).card ≤ d)
    (nonempty : ∀ j, (supp j).Nonempty)
    (comm : ∀ j k, Disjoint (supp j) (supp k) → Commute (H j) (H k))
    (herm : ∀ j, (H j)ᴴ=H j) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (strength : ∀ j, ‖H j‖ ≤ h) :
    let U := fun j => PacketDefect.layers ((preceding j).map fun b => ∑ k ∈ b, H k) t
    (∑ j, ‖U j*H j*(U j)ᴴ-H j‖) ≤
      (2*t*p*(q*d*h))*((Fintype.card X:ℝ)*(d*h)) := by
  dsimp only
  have row (j : J) := prefix_from_incidence H supp (preceding j) (H j) (supp j) d
    (fun i _ => deg i) (comm j) herm ht hh strength
  have degBound (i : X) : (∑ j ∈ univ.filter (fun j => i ∈ supp j), ‖H j‖) ≤ d*h := by
    refine (sum_le_sum (fun j _ => strength j)).trans ?_
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast deg i) hh
  have point (j : J) : 2*t*((preceding j).length:ℝ)*((supp j).card*d*h)*‖H j‖ ≤
      2*t*p*(q*d*h)*‖H j‖ := by
    have hp : ((preceding j).length:ℝ) ≤ p := by exact_mod_cast plen j
    have hq : ((supp j).card:ℝ) ≤ q := by exact_mod_cast size j
    gcongr
  refine (sum_le_sum (fun j _ => (row j).trans (point j))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (raw_sum supp (fun j => ‖H j‖) (fun _ => norm_nonneg _) nonempty degBound)
      (by positivity)

omit [DecidableEq X] [DecidableEq J] in
/-- The raw generator is a sum of clean mesh defects, one on-site term per
site, and extra local terms. Keeping these as separate summands retains the
support information needed by the subsequent shell estimate. -/
theorem raw_with_disorder {K : Type*} [Fintype K] [Fintype X]
    (clean : J → Mat I) (onsite : X → Mat I) (extra : K → Mat I)
    {m δ ε κ c : ℝ} (h : (∑ j, ‖clean j‖) ≤ c*m*δ)
    (physicalSize : (Fintype.card X:ℝ) ≤ m) (he : 0 ≤ ε)
    (disorder : ∀ x, ‖onsite x‖ ≤ ε) (rest : (∑ k, ‖extra k‖) ≤ m*κ) :
    (∑ i : J ⊕ (X ⊕ K), ‖Sum.elim clean (Sum.elim onsite extra) i‖) ≤
      m*(c*δ+ε+κ) := by
  have bound : (∑ j : X, ‖onsite j‖) ≤ m*ε := calc
    _ ≤ ∑ _j : X, ε := sum_le_sum (fun j _ => disorder j)
    _ = (Fintype.card X:ℝ)*ε := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right physicalSize he
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  exact (add_le_add h (add_le_add bound rest)).trans_eq (by ring)

end
end MemoryProofs.PacketIncidence

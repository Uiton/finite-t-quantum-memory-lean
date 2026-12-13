import MemoryProofs.BinarySection
import MemoryProofs.DecodedHold

namespace MemoryProofs.SyndromeEnergy
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier
open MemoryProofs.SafeSwap MemoryProofs.BinarySection MemoryProofs.DecodedHold
open MemoryProofs.CarrierSwap
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option maxHeartbeats 2400000

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]

/-- Work on the image of the actual list of parity checks. Redundant
checks still contribute their individual energy penalties. -/
def rangeColumn (H : Bits I →+ Bits J) (i : I) : H.range :=
  H.rangeRestrict (Pi.single i 1)

omit [Fintype J] in
private theorem range_support (H : Bits I →+ Bits J) (x : Bits I) :
    ((supp x).toList.map (rangeColumn H)).sum = H.rangeRestrict x := by
  apply Subtype.ext
  change H.range.subtype (((supp x).toList.map (rangeColumn H)).sum) = H x
  rw [map_list_sum,List.map_map]
  exact support_syndrome H x

omit [Fintype I] [DecidableEq I] in
/-- Excess energy for the sum of half-penalties (I-S)/2. Each violated
listed row contributes one unit, including dependent rows. -/
def penaltyEnergy (H : Bits I →+ Bits J) (Kz : Bits I →+ Bits K) (s : H.range × Kz.range) : ℝ :=
  (weight s.1.val : ℝ) + (weight s.2.val : ℝ)

omit [DecidableEq I] in
theorem representative_budget (H : Bits I →+ Bits J) (Kz : Bits I →+ Bits K) {κ : ℝ}
    (κ₀ : 0 < κ) (hx : Sound H κ) (hz : Sound Kz κ) (s : H.range × Kz.range) :
    ∃ x z : Bits I, H.rangeRestrict x=s.1 ∧ Kz.rangeRestrict z=s.2 ∧
      (weight x : ℝ)+(weight z : ℝ) ≤ penaltyEnergy H Kz s/κ := by
  obtain ⟨a,ha⟩ := H.rangeRestrict_surjective s.1
  obtain ⟨b,hb⟩ := Kz.rangeRestrict_surjective s.2
  obtain ⟨x,xs,xm⟩ := attained H a
  obtain ⟨z,zs,zm⟩ := attained Kz b
  have ex : H x=s.1.val := xs.trans (congrArg Subtype.val ha)
  have ez : Kz z=s.2.val := zs.trans (congrArg Subtype.val hb)
  refine ⟨x,z,Subtype.ext ex,Subtype.ext ez,(le_div_iff₀ κ₀).mpr ?_⟩
  rw [penaltyEnergy,← ex,← ez,xm,zm,add_mul,mul_comm _ κ,mul_comm _ κ]
  simpa only [xs,zs] using add_le_add (hx a) (hz b)

theorem low_energy_safe (H : Bits I →+ Bits J) (Kz : Bits I →+ Bits K) {κ cut : ℝ}
    (κ₀ : 0 < κ) (hx : Sound H κ) (hz : Sound Kz κ) {s : H.range × Kz.range}
    (hs : penaltyEnergy H Kz s < cut) :
    Safe (rangeColumn H) (rangeColumn Kz) (cut/κ) s := by
  obtain ⟨x,z,ex,ez,h⟩ := representative_budget H Kz κ₀ hx hz s
  have total := h.trans ((div_lt_div_iff_of_pos_right κ₀).mpr hs).le
  apply CSSFrame.safe_of_sectors
  · refine ⟨(supp x).toList,(range_support H x).trans ex,?_⟩
    simpa only [Finset.length_toList] using
      (show (weight x:ℝ) ≤ cut/κ by linarith [Nat.cast_nonneg (α := ℝ) (weight z)])
  · refine ⟨(supp z).toList,(range_support Kz z).trans ez,?_⟩
    simpa only [Finset.length_toList] using
      (show (weight z:ℝ) ≤ cut/κ by linarith [Nat.cast_nonneg (α := ℝ) (weight x)])

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
/-- For any rotated Pauli word, soundness converts the physical energy
cutoff to the same safe-column promise used by the decoder. -/
theorem low_energy_word (H : Bits I →+ Bits J) (Kz : Bits I →+ Bits K) {κ cut R : ℝ}
    [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
    (κ₀ : 0 < κ) (hx : Sound H κ) (hz : Sound Kz κ)
    (P : I × Axis → Mat (Chip L H.range Kz.range))
    (dec : Corrects P (rangeColumn H) (rangeColumn Kz) R)
    (w : Word I) (x : cut/κ+wx w < R) (z : cut/κ+wz w < R)
    {s : H.range × Kz.range} (hs : penaltyEnergy H Kz s < cut) :
    ∃ t : H.range × Kz.range, ∃ u : ℂ, ∀ l j,
      wordMatrix P w j (l,s)=if j=(l,t) then u else 0 :=
  DecodedSafety.safe_word P (rangeColumn H) (rangeColumn Kz) w x z dec
    (low_energy_safe H Kz κ₀ hx hz hs)

/-- The actual Pauli sum in decoder coordinates uses the check penalty
cutoff directly in the static transport rate. -/
theorem sound_static_rate (H : Bits I →+ Bits J) (Kz : Bits I →+ Bits K)
    [Fintype H.range] [DecidableEq H.range] [Fintype Kz.range] [DecidableEq Kz.range]
    {κ cut R : ℝ} (κ₀ : 0 < κ) (hx : Sound H κ) (hz : Sound Kz κ)
    (margin : cut/κ+1<R)
    (P : I × Axis → Mat (Chip L H.range Kz.range))
    (dec : Corrects P (rangeColumn H) (rangeColumn Kz) R)
    (base : L) (G : Mat L) (g : gramUnit G) (gi : gramUnit Gᴴ)
    (bg : Mat (Gauge H.range Kz.range B)) (V : I × Axis → Mat B)
    (total : Mat (L × Gauge H.range Kz.range B)) (herm : totalᴴ=total)
    (decomp : total=(1:Mat L) ⊗ₖ bg + ∑ a, siteTensor (P a) (V a))
    (χ : L × Gauge H.range Kz.range B → ℂ) (t : ℝ) :
    let Q := (1:Mat L) ⊗ₖ Diagonal.realDiag
      (fun i : Gauge H.range Kz.range B => if cut ≤ penaltyEnergy H Kz i.1 then 1 else 0)
    let F := fun a => (1:Mat L) ⊗ₖ ((1:Mat (H.range × Kz.range)) ⊗ₖ V a)
    ProtocolSwapBound.columnRate (SwapTransport.hold total herm) (twist G) χ t ≤
      ∑ a, 2*‖lift L (siteTensor (P a) (1:Mat B))‖*
        Real.sqrt (mass (Q *ᵥ (F a *ᵥ (Gibbs.evolution total t *ᵥ χ)))) :=
  static_rate P (rangeColumn H) (rangeColumn Kz) margin dec (penaltyEnergy H Kz) cut
    (fun _ hs => low_energy_safe H Kz κ₀ hx hz hs) base G g gi bg V total herm decomp χ t

/-- The same fixed positive collar density leaves room for bounded word
spread and a factor-two increase of the representative radius. -/
theorem extensive_margins {κ a b d : ℝ} (κ₀ : 0 < κ) (slope : 2*b/κ<a)
    (b₀ : 0 ≤ b) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      b*M/κ+d<a*M ∧ 2*(b*M/κ)<a*M := by
  have twice : 2*(b/κ)<a := by
    rw [show 2*(b/κ)=2*b/κ by ring]
    exact slope
  have gap : 0 < a-b/κ := by linarith [div_nonneg b₀ κ₀.le]
  obtain ⟨M₀,h₀⟩ := exists_nat_gt (max 0 (d/(a-b/κ)))
  refine ⟨M₀,fun M hM => ?_⟩
  have size : max 0 (d/(a-b/κ)) < (M:ℝ) := h₀.trans_le (by exact_mod_cast hM)
  have Mpos := (le_max_left 0 (d/(a-b/κ))).trans_lt size
  have room := (div_lt_iff₀ gap).mp ((le_max_right 0 (d/(a-b/κ))).trans_lt size)
  constructor
  · calc
      b*M/κ+d < (b/κ)*M+M*(a-b/κ) := by
        rw [show b*(M:ℝ)/κ=(b/κ)*M by ring]
        exact add_lt_add_left room _
      _ = _ := by ring
  · calc
      _ = (2*b/κ)*M := by ring
      _ < _ := mul_lt_mul_of_pos_right slope Mpos

end
end MemoryProofs.SyndromeEnergy

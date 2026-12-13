import MemoryProofs.GJLocalSoundness
import MemoryProofs.CSSCoreMoveEnergy

namespace MemoryProofs.GJCoreMoveEnergy
open NumberField GJFaces GJCoefficients GJPhysicalCylinder GJCharacterChecks GJReadoutAssembly
open GJCoreProjections GJLocalSoundness GJPhysicalDistance CSSCoreMoveEnergy
open Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

universe u
variable {K : Type u} [Field K] [NumberField K] {d : Fin 4 → ℕ}
  (A : GJBase.Data (Fin 4) d K) (ev : ∀ i, Even (d i)) {n : ℕ}
  (hn : 1≤n) (mode : Fin 4 → Bool) (tw : Fin 4 → ℕ) [Fintype (Table A ev n)]

attribute [local instance] GJFlagRetraction.retainedFintype GJFlagRetraction.retainedDecidableEq
  GJMixedRetraction.localRetainedFinite GJMixedRetraction.localRetainedDecide
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "𝔹" => ZMod 2
local notation "l" => Bit (d:=d)
local notation "p₂" => P2 A ev (n:=n) mode tw
local notation "aI" => AI A ev (n:=n) mode tw
local notation "bI" => BI A ev (n:=n) mode tw
local notation "J" => GJUpwardMove.input A ev (n:=n) mode tw
local notation "XT" => (xTags A ev (n:=n) mode tw)
local notation "ZT" => (zTags A ev (n:=n) mode tw)
local notation "b₁" => (bTags A ev (n:=n) mode tw 1)
local notation "a₁" => (aTags A ev (n:=n) mode tw 1)
local notation "a₃" => (aTags A ev (n:=n) mode tw 3)
local notation "r₊" => (Tagged.sum (coneTags A ev (n:=n) mode tw 3) (coneTags A ev (n:=n) mode tw 5))

local instance aTagFinite (j : ℤ) : Fintype (aTags A ev (n:=n) mode tw j).Tag :=
  rankFaceFinite A ev (n:=n) j

local instance bTagFinite (j : ℤ) : Fintype (bTags A ev (n:=n) mode tw j).Tag :=
  rankFaceFinite A ev (n:=n) (4-j)

local instance coneTagFinite (j : ℤ) : Fintype (coneTags A ev (n:=n) mode tw j).Tag :=
  inferInstanceAs (Fintype ((bTags A ev (n:=n) mode tw j).Tag ⊕ (aTags A ev (n:=n) mode tw (j-1)).Tag))

local instance upperResidualTagFinite : Fintype (r₊).Tag :=
  inferInstanceAs (Fintype ((coneTags A ev (n:=n) mode tw 3).Tag ⊕ (coneTags A ev (n:=n) mode tw 5).Tag))

def zCoreTag (j : Σ t : (b₁).Tag, (b₁).coord t × l) : bI 1 × l :=
  ((b₁).pack ⟨j.1,j.2.1⟩,j.2.2)
def xCoreTag (j : Σ t : (a₃).Tag, (a₃).coord t × l) : aI 3 × l :=
  ((a₃).pack ⟨j.1,j.2.1⟩,j.2.2)

def zCoreCount (v : bI 1 × l → 𝔹) : ℕ :=
  coreCount (ZT).coord (zCoreTag A ev (n:=n) mode tw) v

def xCoreCount (v : aI 3 × l → 𝔹) : ℕ :=
  coreCount (XT).coord (xCoreTag A ev (n:=n) mode tw) v

/-- A downward core dictionary entry certified to clear a net number
of actual B1 tags gives a bounded physical move at exactly that drop. -/
theorem downward_core_move (v : p₂ × l → 𝔹) (q : bI 2 × l → 𝔹) (drop : ℕ)
    (gain : let u := minusBinary A ev hn mode tw *ᵥ v
      zCoreCount A ev mode tw (downCheck A ev hn mode tw *ᵥ u)=
        zCoreCount A ev mode tw (downCheck A ev hn mode tw *ᵥ (u+q))+drop) :
    ∃ w : p₂ × l → 𝔹, Barrier.weight w≤Barrier.weight q*downCap d ∧
      2*Barrier.weight (ZChecks A ev hn mode tw *ᵥ v)=
        2*Barrier.weight (ZChecks A ev hn mode tw *ᵥ (v+w))+2^width d*drop := by
  let right (j : Σ t : (a₁).Tag, (a₁).coord t × l) : aI 1 × l :=
    ((a₁).pack ⟨j.1,j.2.1⟩,j.2.2)
  exact CSSCoreMoveEnergy.transport (ZT).coord (ZT).pack (sumBits (bI 1) (aI 1) l)
    (zCoreTag A ev mode tw) right (fun _ => rfl) (fun _ => rfl)
    (GJMeasuredCSS.measuredZ A ev hn mode tw) (downCheck A ev hn mode tw) (minusBinary A ev hn mode tw)
    (downCoreLift A ev mode tw) (width d) (downCap d) (z_width A ev hn mode tw)
    (down_core_support A ev mode tw).col (down_projection A ev hn mode tw) (down_core_effect A ev hn mode tw)
    v q drop gain

/-- The upward core dictionary uses the A3 tags in the trace-dual
basis. The Q3 and Q5 tags stay fixed under its exact linear lift. -/
theorem upward_core_move (v : p₂ × l → 𝔹) (q : aI 2 × l → 𝔹) (drop : ℕ)
    (gain : let u := plusBinary A ev hn mode tw *ᵥ v
      xCoreCount A ev mode tw (upCheck A ev (n:=n) mode tw *ᵥ u)=
        xCoreCount A ev mode tw (upCheck A ev (n:=n) mode tw *ᵥ (u+q))+drop) :
    ∃ w : p₂ × l → 𝔹, Barrier.weight w≤Barrier.weight q*plusLoss d ∧
      2*Barrier.weight (XChecks A ev hn mode tw *ᵥ v)=
        2*Barrier.weight (XChecks A ev hn mode tw *ᵥ (v+w))+2^width d*drop := by
  let right (j : Σ t : (r₊).Tag, (r₊).coord t × l) : J × l :=
    ((r₊).pack ⟨j.1,j.2.1⟩,j.2.2)
  exact CSSCoreMoveEnergy.transport (XT).coord (XT).pack (sumBits (aI 3) J l)
    (xCoreTag A ev mode tw) right (fun _ => rfl) (fun _ => rfl)
    (GJMeasuredCSS.measuredX A ev hn mode tw) (upCheck A ev (n:=n) mode tw) (plusBinary A ev hn mode tw)
    (upCoreLift A ev hn mode tw) (width d) (plusLoss d) (x_width A ev hn mode tw)
    (up_core_support A ev hn mode tw).col (up_projection A ev hn mode tw) (up_core_effect A ev hn mode tw)
    v q drop gain

end
end MemoryProofs.GJCoreMoveEnergy

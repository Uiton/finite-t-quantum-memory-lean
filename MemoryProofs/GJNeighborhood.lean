import MemoryProofs.GJTransport
import MemoryProofs.GJConjugate
import MemoryProofs.GJQuotient
import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJNeighborhood
open scoped NumberField WithZero Pointwise Quaternion
open IsLocalRing Filter Topology Multiplicative MeasureTheory NumberField IsDedekindDomain
open MemoryProofs.GJBase MemoryProofs.GJLocal MemoryProofs.GJCompletion MemoryProofs.GJAdele MemoryProofs.GJReduction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 1300
variable {K : Type*} [Field K] [NumberField K]

open GJQuaternion GJThree GJActual GJTree GJConjugate GJIntegral GJPatch
open Quaternion MulAction
variable {I : Type*} [Fintype I] {d : I → ℕ} (A : Data I d K) (ev : ∀ i, Even (d i))
local notation "p₀" => fun i => A.dyadic (some i)
local notation "P" => GJActual.places A ev
local notation "H" => group A

open GJTransport GJFiniteBox

def near (u : ℍ[Ad K]) : Prop :=
  (∀ j, (pack u j).2 ∈ box K) ∧
    ∀ i (c : Bool), rotate ((P i).origin c) ((Q A ev i).matrix
      (proj (A.dyadic (some i)) u)) ∈ matrices (O (A.dyadic (some i)))

theorem near_one : near A ev 1 := by
  constructor
  · intro j w
    fin_cases j
    · exact (O w).one_mem
    all_goals exact (O w).zero_mem
  intro i c
  rw [map_one,map_one,map_one]
  exact Subring.one_mem _

theorem near_std (u : ℍ[Ad K]) (h : near A ev u) (w : PrimeAt K) :
    proj w u ∈ baseChange A w :=
  inside A w (show proj w u ∈ standardAt w from
    ⟨⟨⟨_,h.1 0 w⟩,rfl⟩,⟨⟨_,h.1 1 w⟩,rfl⟩,⟨⟨_,h.1 2 w⟩,rfl⟩,⟨⟨_,h.1 3 w⟩,rfl⟩⟩)

theorem cont_component (v : PrimeAt K) : Continuous (evalFin v) := by
  have h : Continuous (fun t : FiniteAdeleRing (𝓞 K) K => t v) :=
    (continuous_apply v).comp RestrictedProduct.continuous_coe
  exact h.comp continuous_snd

theorem cont_matrix (i : I) : Continuous (fun x : Space K =>
    (Q A ev i).matrix (proj (A.dyadic (some i)) (unpack x))) := by
  let v := A.dyadic (some i)
  have id : (Q A ev i).ι=RingHom.id _ := (frame_split A ev i).choose_spec.1
  have h (j : Fin 4) : Continuous (fun x : Space K => evalFin v (x j)) :=
    (cont_component v).comp (continuous_apply j)
  apply continuous_matrix
  intro m n
  change Continuous (fun x : Space K => (Q A ev i).table (proj v (unpack x)) m n)
  fin_cases m <;> fin_cases n <;>
    simp [Split.table,proj,id,unpack,Quaternion.equivTuple] <;> fun_prop

theorem near_open : IsOpen {x : Space K | near A ev (unpack x)} := by
  unfold near
  simp only [pack,unpack,Equiv.apply_symm_apply,Set.setOf_and,Set.setOf_forall]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i => open_box.preimage
      (continuous_snd.comp (continuous_apply i))
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro c
  have h := ((continuous_const (y:=((P i).origin c).inv)).mul (cont_matrix A ev i)).mul
    (continuous_const (y:=((P i).origin c).val))
  simp only [entries,Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro k
  exact (Valued.valuationSubring_isOpen _).preimage (h.matrix_elem j k)

def diff (z : Space K × Space K) := pack (star (unpack z.1)*unpack z.2)

theorem cont_diff : Continuous (diff (K:=K)) := by
  apply continuous_pi
  intro j
  fin_cases j
  · change Continuous (fun z : Space K × Space K => (star (unpack z.1)*unpack z.2).re)
    simp [unpack,Quaternion.equivTuple]; fun_prop
  · change Continuous (fun z : Space K × Space K => (star (unpack z.1)*unpack z.2).imI)
    simp [unpack,Quaternion.equivTuple]; fun_prop
  · change Continuous (fun z : Space K × Space K => (star (unpack z.1)*unpack z.2).imJ)
    simp [unpack,Quaternion.equivTuple]; fun_prop
  · change Continuous (fun z : Space K × Space K => (star (unpack z.1)*unpack z.2).imK)
    simp [unpack,Quaternion.equivTuple]; fun_prop

theorem small (x : Space K) (hx : x ∈ oneSet K) :
    ∃ U : Set (Space K), IsOpen U ∧ x ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, near A ev (star (unpack a)*unpack b) := by
  have h : (x,x) ∈ (diff (K:=K)) ⁻¹' {y | near A ev (unpack y)} := by
    change near A ev (unpack (diff (x,x)))
    rw [diff,unpack,pack,Equiv.symm_apply_apply,star_mul_self]
    exact (show normSq (unpack x)=1 from hx).symm ▸ (by simpa using near_one A ev)
  obtain ⟨s,hs,t,ht,sub⟩ := mem_nhds_prod_iff.mp
    (((near_open A ev).preimage cont_diff).mem_nhds h)
  refine ⟨interior s ∩ interior t,isOpen_interior.inter isOpen_interior,
    ⟨mem_interior_iff_mem_nhds.mpr hs,mem_interior_iff_mem_nhds.mpr ht⟩,fun a ha b hb => ?_⟩
  have k := sub (show (a,b) ∈ s ×ˢ t from ⟨interior_subset ha.1,interior_subset hb.2⟩)
  change near A ev (unpack (diff (a,b))) at k
  simpa only [diff,unpack,pack,Equiv.symm_apply_apply] using k

end
end MemoryProofs.GJNeighborhood

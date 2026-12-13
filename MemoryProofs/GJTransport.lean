import MemoryProofs.GJConjugate
import MemoryProofs.GJQuotient
import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJTransport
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

def evalFin (v : PrimeAt K) : Ad K →+* L v where
  toFun x := x.2 v
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def proj (v : PrimeAt K) : ℍ[Ad K] →+* ℍ[L v] where
  toFun x := ⟨evalFin v x.re,evalFin v x.imI,evalFin v x.imJ,evalFin v x.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp

theorem proj_star (v : PrimeAt K) (x : ℍ[Ad K]) : proj v (star x)=star (proj v x) := by
  ext <;> simp [proj]

theorem proj_scalar (v : PrimeAt K) (x : ℍ[K]) : proj v (scalar K x)=localize v x := rfl

theorem three_other (i : I) : A.three≠A.dyadic (some i) := by
  intro e
  have ht : CharP (ResidueField (O A.three)) 2 := by rw [e]; exact two_char _ _
  haveI := three_char A
  exact (by decide : (2:ℕ)≠3) (CharP.eq _ ht (three_char A))

theorem three_eq (x : ℍ[K]) :
    (group A).split.matrix x ∈ (group A).incl.mapMatrix.range ↔ localize A.three x ∈ baseChange A A.three := by
  letI := zero_char A.three
  obtain ⟨Q,e,h⟩ := full_matrix A
  change _ ∈ Set.range _ ↔ _
  rw [← h,← e]
  constructor
  · rintro ⟨y,hy,eq⟩
    exact Q.faithful eq ▸ hy
  · exact fun h => ⟨_,h,rfl⟩

theorem member (g : ℍ[K]ˣ) (hg : normSq g.val=1)
    (good : ∀ w : PrimeAt K, (∀ i, w≠A.dyadic (some i)) →
      localize w g.val ∈ baseChange A w ∧ localize w g.inv ∈ baseChange A w) :
    g ∈ (group A).group := by
  have sp (m : Mat (O A.three)) (n : Mat (O A.three))
      (a : (group A).incl.mapMatrix m=(group A).split.matrix g.val)
      (b : (group A).incl.mapMatrix n=(group A).split.matrix g.inv) :
      ∃ u : (Mat (O A.three))ˣ, (group A).integral u=(group A).ambient g := by
    have inj : Function.Injective ((group A).incl.mapMatrix : Mat _ →+* Mat _) := by
      intro x y h; ext i j; exact congrArg Subtype.val ((group A).inj (congrFun (congrFun h i) j))
    have ab : m*n=1 := inj (by rw [map_mul,a,b,← map_mul,g.val_inv,map_one,map_one])
    have ba : n*m=1 := inj (by rw [map_mul,b,a,← map_mul,g.inv_val,map_one,map_one])
    exact ⟨⟨m,n,ab,ba⟩,Units.ext a⟩
  refine ⟨?_,?_,?_⟩
  · change nrd g.val=1
    simpa [nrd,normSq_def'] using hg
  · obtain ⟨h,k⟩ := good A.three (three_other A)
    obtain ⟨m,hm⟩ := (three_eq _ _).mpr h
    obtain ⟨n,hn⟩ := (three_eq _ _).mpr k
    exact sp m n hm hn
  · intro M hm
    rw [GJActual.group,(group_exists A).choose_spec.1] at hm
    obtain ⟨v,_,hv,rfl⟩ := hm
    exact good v hv

theorem frame_split (i : I) :
    let v := A.dyadic (some i)
    ∃ Q : Split (-1:L v) (-1) (L v), Q.ι=RingHom.id _ ∧ Function.Bijective Q.matrix ∧
      ∀ x, Q.matrix (localize v x)=(P i).split.matrix x := by
  obtain ⟨Q,_,bij,id,e,_⟩ := selected A ev i
  exact ⟨Q,id,bij,e⟩

def Q (i : I) := (frame_split A ev i).choose

abbrev Frames := ∀ i : I, GJDescent.Frame (L (A.dyadic (some i)))

theorem preframe (x : Frames A) (i : I) :
    ∃ q : ℍ[L (A.dyadic (some i))], normSq q=1 ∧
      (Q A ev i).matrix q=(x i).val.val := by
  obtain ⟨id,bij,_⟩ := (frame_split A ev i).choose_spec
  obtain ⟨q,hq⟩ := bij.2 (x i).val.val
  refine ⟨q,?_,hq⟩
  have e := ((frame_split A ev i).choose.determinant q).symm
  rw [hq,id,(x i).property] at e
  simpa [nrd,normSq_def'] using e


theorem lift_frame (x : Frames A) :
    ∃ u : ℍ[Ad K], normSq u=1 ∧
      (∀ i, (Q A ev i).matrix (proj (A.dyadic (some i)) u)=(x i).val.val) ∧
      ∀ w : PrimeAt K, (∀ i, w≠A.dyadic (some i)) → proj w u=1 := by
  classical
  choose q hq he using preframe A ev x
  let p (i : I) := A.dyadic (some i)
  let f (w : PrimeAt K) : ℍ[L w] :=
    if h : ∃ i, p i=w then (h.choose_spec ▸ q h.choose : ℍ[L w]) else 1
  have yes (i : I) : f (p i)=q i := by
    have h : ∃ j, p j=p i := ⟨i,rfl⟩
    have z : h.choose=i := Option.some.inj (A.distinct h.choose_spec)
    unfold f
    rw [dif_pos h]
    have cast (j : I) (eq : p j=p i) (e : j=i) : (eq ▸ q j : ℍ[L (p i)])=q i := by
      subst j; rfl
    exact cast _ h.choose_spec z
  have no (w : PrimeAt K) (h : ∀ i, w≠p i) : f w=1 :=
    dif_neg (fun ⟨i,e⟩ => h i e.symm)
  have norm (w : PrimeAt K) : normSq (f w)=1 := by
    by_cases h : ∃ i, p i=w
    · obtain ⟨i,rfl⟩ := h
      rw [yes,hq]
    · rw [no w (fun i e => h ⟨i,e.symm⟩),map_one]
  have evf : ∀ᶠ w in cofinite, f w=1 := by
    apply (show ∀ᶠ w in cofinite, w ∉ Set.range p by rw [eventually_cofinite]; simpa using Set.finite_range p).mono
    exact fun w hw => no w (fun i e => hw ⟨i,e.symm⟩)
  let z (g : ∀ w : PrimeAt K, ℍ[L w] → L w) (a : ℕ) (hg : ∀ w, g w 1=a) : Ad K :=
    (a,⟨fun w => g w (f w),by
      filter_upwards [evf] with w hw
      change g w (f w) ∈ O w
      rw [hw,hg]
      rw [← map_natCast (O w).toSubring.subtype]
      exact (a:O w).property⟩)
  let u : ℍ[Ad K] := ⟨z (fun _ x => x.re) 1 (by simp),
    z (fun _ x => x.imI) 0 (by simp),z (fun _ x => x.imJ) 0 (by simp),
    z (fun _ x => x.imK) 0 (by simp)⟩
  have hp (v : PrimeAt K) : proj v u=f v := rfl
  refine ⟨u,?_,fun i => ?_,fun w hw => (hp w).trans (no w hw)⟩
  · apply Prod.ext
    · change (normSq u : Ad K).1=_
      rw [normSq_def']
      change ((1:ℕ):InfiniteAdeleRing K)^2+((0:ℕ):InfiniteAdeleRing K)^2+
        ((0:ℕ):InfiniteAdeleRing K)^2+((0:ℕ):InfiniteAdeleRing K)^2=1
      simp
    apply FiniteAdeleRing.ext
    intro w
    change evalFin w (normSq u)=1
    have h : normSq (proj w u)=1 := norm w
    simpa [normSq_def',proj] using h
  · rw [hp,show f (A.dyadic (some i))=q i from yes i,he]

end
end MemoryProofs.GJTransport

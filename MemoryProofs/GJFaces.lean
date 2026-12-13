import MemoryProofs.GJFixed
import Mathlib.GroupTheory.GroupAction.SubMulAction
import MemoryProofs.GJConjugate
import MemoryProofs.GJQuotient
import MemoryProofs.GJRamification
import MemoryProofs.GJFamily

namespace MemoryProofs.GJFaces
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

open GJTransport GJDescent GJDeck GJDouble GJOrbits
abbrev Mask (I : Type*) := I → Option Bool
def pin (m : Mask I) (c : I → Bool) (i : I) := (m i).getD (c i)
def combine (m l : Mask I) (i : I) := (m i).or (l i)

omit [Fintype I] in
theorem pin_comp (m l : Mask I) (c : I → Bool) :
    pin m (pin l c)=pin (combine m l) c := by
  funext i
  simp only [pin,combine]
  cases m i <;> rfl

def face (x : Frames A) (m : Mask I) (c : I → Bool) := corner P x (pin m c)

def diagrams : SubMulAction (group A).group ((I → Bool) → Vertices P) where
  carrier := {f | ∃ (x : Frames A) (m : Mask I), f=face A ev x m}
  smul_mem' g := by
    rintro f ⟨x,m,rfl⟩
    let y : Frames A := fun i => ⟨localMatrix H (P i) g * (x i).val,by
      rw [Units.val_mul,Matrix.det_mul,special,(x i).property,one_mul]⟩
    refine ⟨y,m,?_⟩
    funext c i
    refine Subtype.ext (Prod.ext rfl ?_)
    exact (move_mul (localMatrix H (P i) g) (x i).val _).symm

def make (x : Frames A) (m : Mask I) : diagrams A ev := ⟨_,x,m,rfl⟩

def restrict (m : Mask I) (s : diagrams A ev) : diagrams A ev := by
  refine ⟨fun c => s.val (pin m c),?_⟩
  obtain ⟨x,l,e⟩ := s.property
  refine ⟨x,combine l m,?_⟩
  change s.val=face A ev x l at e
  funext c
  simp only [e,face,pin_comp]

abbrev Table (n : ℕ) := orbitRel.Quotient ((group A).Gamma n) (diagrams A ev)

theorem reps (n : ℕ) (hn : 1 ≤ n) : Finite (Table A ev n) ∧
    Function.Bijective (fun q : Table A ev n × (group A).Gamma n => q.2 • q.1.out) := by
  classical
  obtain ⟨T,hT⟩ := chambers A ev
  let p (u : T × Mask I) := make A ev u.1.val u.2
  obtain ⟨f,hf⟩ := kernel_reps (reduction (group A).atThree n) p (by
    intro s
    obtain ⟨x,m,h⟩ := s.property
    obtain ⟨t,ht,g,hg⟩ := hT x
    refine ⟨(⟨t,ht⟩,m),g,Subtype.ext ?_⟩
    change s.val=face A ev x m at h
    rw [h]
    exact funext fun c => hg (pin m c))
  letI := pid A.three
  letI := three_finite A
  letI := finite_factor (O A.three) n
  refine ⟨(orbit_table f hf).1,?_,?_⟩
  · rintro ⟨i,g⟩ ⟨j,h⟩ eq
    change g • i.out=h • j.out at eq
    have e : (g⁻¹*h) • j.out=i.out := by rw [mul_smul,← eq,inv_smul_smul]
    have same : i=j := i.out_eq.symm.trans ((Quotient.sound (orbitRel_apply.mpr
      ⟨g⁻¹*h,e⟩)).trans j.out_eq)
    subst j
    have hfix := GJFixed.fixed A ev (i.out.val (fun _ => false)) (g⁻¹*h).val
      (congrFun (congrArg Subtype.val e) _) (level_le _ hn (g⁻¹*h).property)
    exact Prod.ext rfl (inv_mul_eq_one.mp (Subtype.ext hfix))
  · intro s
    let q : Table A ev n := GJDeck.orbit H n s
    obtain ⟨g,e⟩ := orbitRel_apply.mp (Quotient.exact q.out_eq.symm)
    exact ⟨(q,g),e⟩


variable {n : ℕ}

def lower (m : Mask I) (q : Table A ev n) : Table A ev n :=
  GJDeck.orbit H n (restrict A ev m q.out)

theorem restriction (m : Mask I) (s : diagrams A ev) :
    lower A ev (n:=n) m (GJDeck.orbit H n s)=GJDeck.orbit H n (restrict A ev m s) := by
  let q : Table A ev n := GJDeck.orbit H n s
  obtain ⟨g,hg⟩ := orbitRel_apply.mp (Quotient.exact (show GJDeck.orbit H n s = Quotient.mk _ q.out from q.out_eq.symm))
  symm
  apply Quotient.sound
  apply orbitRel_apply.mpr
  refine ⟨g,Subtype.ext ?_⟩
  exact funext fun c => congrFun (congrArg Subtype.val hg) (pin m c)

theorem compose (m l : Mask I) (q : Table A ev n) :
    lower A ev l (lower A ev m q)=lower A ev (combine m l) q := by
  change lower A ev l (GJDeck.orbit H n (restrict A ev m q.out))=_
  rw [restriction]
  apply congrArg (GJDeck.orbit H n)
  apply Subtype.ext
  funext c
  change q.out.val (pin m (pin l c))=q.out.val (pin (combine m l) c)
  rw [pin_comp]

theorem incidence {m : ℕ} (hm : 1 ≤ m) (le : m ≤ n) :
    Finite (Table A ev m) ∧ Finite (Table A ev n) ∧
    ∃ e : Table A ev m × Deck H m n ≃ Table A ev n,
      (∀ q g, e (q,project H m n g)=GJDeck.orbit H n (g • q.out)) ∧
      ∀ (q : Table A ev m) (l : Mask I), ∃! δ : (group A).Gamma m,
        δ • (lower A ev l q).out=restrict A ev l q.out ∧
        ∀ g : (group A).Gamma m, lower A ev l (e (q,project H m n g))=
          e (lower A ev l q,project H m n g * project H m n δ) := by
  obtain ⟨fin,b⟩ := reps A ev m hm
  obtain ⟨e,chart⟩ := GJDeck.table H le (fun q : Table A ev m => q.out) b
  refine ⟨fin,(reps A ev n (hm.trans le)).1,e,chart,fun q l => ?_⟩
  let p := lower A ev l q
  obtain ⟨δ,hδ⟩ := orbitRel_apply.mp (Quotient.exact
    (show GJDeck.orbit H m (restrict A ev l q.out) = Quotient.mk _ p.out from p.out_eq.symm))
  change δ • (lower A ev l q).out=restrict A ev l q.out at hδ
  refine ⟨δ,⟨hδ,fun g => ?_⟩,?_⟩
  · rw [chart,restriction,← map_mul,chart,mul_smul,hδ]
    rfl
  · intro u hu
    have eq : (p,u)=(p,δ) := b.1 (hu.1.trans hδ.symm)
    exact congrArg Prod.snd eq

end
end MemoryProofs.GJFaces

import MemoryProofs.GJOrbits
import MemoryProofs.GJStalk

namespace MemoryProofs.GJDescent
open Matrix MemoryProofs.GJTree MemoryProofs.GJThree MemoryProofs.GJQuaternion
open MemoryProofs.GJStalk
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

variable {K L O : Type*} [Field K] [Field L] [CommRing O] [IsLocalRing O]
  {a b : K} (A : Arithmetic a b L O) {n : ℕ}

section Local
variable {E F k : Type*} [Field E] [Field F] [Field k] [Fintype F] [CharP F 2]
  (P : Place a b E) (f : Reduction P.R F) (φ : F →+* k)

abbrev Frame (E : Type*) [Field E] := {m : (Mat E)ˣ // m.val.det=1}

def endpoint (x : Frame E) (c : Bool) : P.Vertex :=
  ⟨(c,move x.val (Base P c)),x.val,x.property,(move_mul _ _ _).symm⟩

def loc (n : ℕ) := (localMatrix A P).comp (A.Gamma n).subtype

theorem carries (x y : Frame E) (g : A.Gamma n) (c : Bool)
    (h : g • endpoint P x c=endpoint P y c) : Carries P x.val (loc A P n g) y.val c :=
  congrArg (fun v : P.Vertex => v.val.2) h

theorem det_change (x y : Frame E) (g : A.Gamma n) :
    (changeFrame x.val (loc A P n g) y.val).val.det=1 := by
  have inv (m : (Mat E)ˣ) (h : m.val.det=1) : (m⁻¹).val.det=1 := by
    have e := congrArg (fun t : (Mat E)ˣ => t.val.det) (inv_mul_cancel m)
    simpa only [Units.val_mul,det_mul,h,mul_one,Units.val_one,det_one] using e
  have h : (loc A P n g).val.det=1 := special A P g.val
  simp only [changeFrame,Units.val_mul,det_mul,inv _ x.property,inv _ h,y.property,one_mul]

/-- Entry of the quotient restriction in the chosen vertex and edge
frames. The edge is first lifted through the chosen vertex. -/
def row (h : ℕ) (c : Bool) (v e : Frame E) (δ : A.Gamma n) :=
  restrict P f φ h c v.val (loc A P n δ*e.val)

/-- Changing representatives by u and t sends the incidence voltage
to u δ t⁻¹. The diagram commutes with the vertex transport and one
nonzero scalar on the edge, common to both endpoints. -/
theorem rebase (kill : f.val P.π=0) (h : ℕ) (c : Bool)
    (v e w s : Frame E) (δ u t : A.Gamma n)
    (inc : δ • endpoint P e c=endpoint P v c)
    (hv : u • endpoint P v c=endpoint P w c)
    (he : ∀ d, t • endpoint P e d=endpoint P s d) :
    let δ' := u*δ*t⁻¹
    let scalarE := weight P f φ h (changeFrame e.val (loc A P n t) s.val)
    δ' • endpoint P s c=endpoint P w c ∧ scalarE≠0 ∧
      row A P f φ h c w s δ' * transport P f φ h c v.val (loc A P n u) w.val =
        scalarE • row A P f φ h c v e δ := by
  intro δ' scalarE
  have eq : changeFrame (loc A P n δ*e.val) (loc A P n u) (loc A P n δ'*s.val) =
      changeFrame e.val (loc A P n t) s.val := by
    simp only [changeFrame,δ',map_mul,map_inv]
    group
  have edge (d) := carries A P e s t d (he d)
  have good : Edge P (changeFrame e.val (loc A P n t) s.val) :=
    ⟨det_change A P e s t,fun d => chart_fixed _ _ _ _ _ (edge d)⟩
  refine ⟨?_,?_,?_⟩
  · unfold δ'
    rw [← he c,MulAction.mul_smul,inv_smul_smul,MulAction.mul_smul,inc,hv]
  · exact (map_ne_zero φ).mpr (pow_ne_zero _ (residues P f kill _ good).2.2.1)
  · have e₀ : move v.val (Base P c)=move (loc A P n δ*e.val) (Base P c) := by
      rw [move_mul]
      exact (carries A P e v δ c inc).symm
    have e₁ (d) : Carries P (loc A P n δ*e.val) (loc A P n u) (loc A P n δ'*s.val) d := by
      unfold Carries δ'
      rw [move_mul,move_mul,← show _=_ from edge d,← move_mul,← move_mul (loc A P n (u*δ*t⁻¹)),
        ← map_mul,← map_mul,mul_assoc,inv_mul_cancel,mul_one]
    have r := naturality P f φ kill h c _ _ _ _ _ e₀ (carries A P v w u c hv) e₁
      (by rw [eq]; exact good.1)
    rw [eq] at r
    exact r

end Local


open MulAction IsLocalRing MemoryProofs.GJOrbits
variable {D : Type*} {E : D → Type*} [∀ i, Field (E i)] (P : ∀ i, Place a b (E i))

def corner (e : ∀ i, Frame (E i)) (c : D → Bool) : Vertices P :=
  fun i => endpoint (P i) (e i) (c i)

def chooseFrame (i : D) (v : (P i).Vertex) : Frame (E i) :=
  ⟨v.property.choose,v.property.choose_spec.1⟩

theorem recover_corner (v : Vertices P) :
    corner P (fun i => chooseFrame P i (v i)) (fun i => (P i).parity (v i))=v := by
  funext i
  refine Subtype.ext (Prod.ext rfl ?_)
  exact ((move_mul _ _ _).symm.trans ((P i).lattice (v i)).symm)

variable [CharZero L] [IsDomain O] [CharZero O] [CharP (ResidueField O) 3]
  [IsNoetherianRing O] [Finite (ResidueField O)] {F k : Type*} [Field F] [Field k]
  [Fintype F] [CharP F 2]

/-- One finite vertex table for the whole product. For every selected
corner, derive the lift and the one-direction quotient row, including
its transformation under independent changes of representatives. -/
theorem descended {C W : Type*} [TopologicalSpace C] [CompactSpace C] [TopologicalSpace W]
    [TopologicalSpace A.group] [DiscreteTopology A.group]
    (p : C → Vertices P) (cover : ∀ v, ∃ c, ∃ g : A.group, g • p c=v)
    (op : ∀ c, IsOpen {t | ∃ g : A.group, g • p c=p t})
    (d : A.group → W) (emb : Topology.IsClosedEmbedding d)
    (s : Vertices P → Set W) (compact : ∀ v, IsCompact (s v))
    (bound : ∀ (v : Vertices P) (g : A.group),
      (∀ i, let k := ((P i).frame (v i))⁻¹*localMatrix A (P i) g*(P i).frame (v i)
            (∀ j l, k.val j l ∈ (P i).R) ∧ (∀ j l, k.inv j l ∈ (P i).R)) → d g ∈ s v)
    (unram : maximalIdeal O=Ideal.span {(3:O)}) {n : ℕ} (hn : 1 ≤ n)
    (i : D) (f : Reduction (P i).R F) (kill : f.val (P i).π=0) (φ : F →+* k) (h : ℕ) :
    Finite (orbitRel.Quotient (A.Gamma n) (Vertices P)) ∧
    ∃ t : orbitRel.Quotient (A.Gamma n) (Vertices P) → Vertices P,
      ∀ (e : ∀ j, Frame (E j)) (c : D → Bool),
      ∃ (q : orbitRel.Quotient (A.Gamma n) (Vertices P)) (δ : A.Gamma n),
        δ • corner P e c=t q ∧
        (∀ q' (δ' : A.Gamma n), δ' • corner P e c=t q' → q'=q ∧ δ'=δ) ∧
        let v := chooseFrame P i (t q i)
        ∀ (w s' : Frame (E i)) (u r : A.Gamma n),
          u • t q i=endpoint (P i) w (c i) →
          (∀ d, r • endpoint (P i) (e i) d=endpoint (P i) s' d) →
          let θ := weight (P i) f φ h (changeFrame (e i).val (loc A (P i) n r) s'.val)
          θ ≠ 0 ∧ row A (P i) f φ h (c i) w s' (u*δ*r⁻¹) *
            transport (P i) f φ h (c i) v.val (loc A (P i) n u) w.val =
            θ • row A (P i) f φ h (c i) v (e i) δ := by
  obtain ⟨fin,t,inj,sur⟩ := vertices A P p cover op d emb s compact bound unram hn
  refine ⟨fin,t,fun e c => ?_⟩
  obtain ⟨⟨q,g⟩,eq⟩ := sur (corner P e c)
  change g • t q=corner P e c at eq
  have lift : g⁻¹ • corner P e c=t q := by rw [← eq,inv_smul_smul]
  refine ⟨q,g⁻¹,lift,?_,?_⟩
  · intro j y ey
    have z : (j,y⁻¹)=(q,g) := inj (by
      change y⁻¹ • t j=g • t q
      rw [← ey,inv_smul_smul,eq])
    exact ⟨congrArg Prod.fst z,by have h : y⁻¹=g := congrArg Prod.snd z; rw [← h,inv_inv]⟩
  · intro v w s' u r hv he
    have old : g⁻¹ • endpoint (P i) (e i) (c i)=t q i := congrFun lift i
    have par : (P i).parity (t q i)=c i := by rw [← old]; rfl
    have rep : endpoint (P i) v (c i)=t q i := by
      have z := congrFun (recover_corner P (t q)) i
      change endpoint (P i) v ((P i).parity (t q i))=t q i at z
      rwa [par] at z
    exact (rebase A (P i) f φ kill h (c i) v (e i) w s' g⁻¹ u r
      (old.trans rep.symm) (by rw [rep]; exact hv) he).2

end
end MemoryProofs.GJDescent

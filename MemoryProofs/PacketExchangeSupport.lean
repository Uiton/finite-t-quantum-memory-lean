import MemoryProofs.PacketSupport
import MemoryProofs.ResonantPackets

namespace MemoryProofs.PacketExchangeSupport
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Diagonal
open scoped BigOperators Matrix.L2OpNorm Kronecker
noncomputable section
set_option maxHeartbeats 950000

/-- No spectral projector on the full chip is needed. A polynomial tests
the finite list of candidate local energy drops. -/
def indicator (values : Finset ℝ) (ω x : ℝ) : ℂ :=
  ∏ ω' ∈ values.erase ω, (((x-ω')/(ω-ω'):ℝ):ℂ)

theorem indicator_eq (values : Finset ℝ) {ω x : ℝ} (hx : x ∈ values) :
    indicator values ω x = if x = ω then 1 else 0 := by
  classical
  by_cases h : x=ω
  · subst x
    rw [if_pos rfl]
    apply prod_eq_one
    intro y hy
    have hne : ω-y ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_erase.mp hy).1)
    simp [hne]
  · rw [if_neg h]
    exact prod_eq_zero (mem_erase.mpr ⟨h,hx⟩) (by simp)

variable {I : Type*} [Fintype I] [DecidableEq I]

def gapPolynomial (values : Finset ℝ) (ω : ℝ) : Polynomial ℂ :=
  ∏ y ∈ values.erase ω, Polynomial.C ((((ω-y)⁻¹:ℝ):ℂ)) * (Polynomial.X-Polynomial.C (y:ℂ))

theorem evaluate_diag (values : Finset ℝ) (ω : ℝ) (d : I → ℝ) :
    Polynomial.aeval (realDiag d) (gapPolynomial values ω) = Matrix.diagonal (fun i => indicator values ω (d i)) := by
  classical
  have poly (s : Finset ℝ) :
      Polynomial.aeval (realDiag d)
        (∏ y ∈ s, Polynomial.C ((((ω-y)⁻¹:ℝ):ℂ))*(Polynomial.X-Polynomial.C (y:ℂ))) =
        Matrix.diagonal (fun i => ∏ y ∈ s, (((d i-y)/(ω-y):ℝ):ℂ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert y s hy ih =>
      simp only [prod_insert hy,map_mul,ih,map_sub,Polynomial.aeval_C,Polynomial.aeval_X]
      rw [show algebraMap ℂ (Mat I) ((↑((ω-y)⁻¹):ℂ)) *
        (realDiag d - algebraMap ℂ (Mat I) (y:ℂ)) =
        Matrix.diagonal (fun i => (((d i-y)/(ω-y):ℝ):ℂ)) by
          ext i j
          by_cases h : i=j
          · subst j
            simp [Algebra.algebraMap_eq_smul_one,Matrix.diagonal_apply,realDiag,Matrix.smul_mul,div_eq_mul_inv,mul_comm]
          · simp [Algebra.algebraMap_eq_smul_one,Matrix.diagonal_apply,realDiag,Matrix.smul_mul,h,Matrix.one_apply]]
      exact Matrix.diagonal_mul_diagonal _ _
  exact poly _

def lowering (e : I → ℝ) (ω : ℝ) (A : Mat I) : Mat I :=
  fun i j => if e j-e i=ω then A i j else 0

/-- The matrix entries of the local energy drop determine the original
global spectral slice, including degeneracies. -/
theorem lowering_eq (e d : I → ℝ) (ω : ℝ) (A : Mat I) (values : Finset ℝ)
    (all : ∀ i, d i ∈ values)
    (drop : ∀ i j, A i j ≠ 0 → e j-e i=d j) :
    lowering e ω A = A*Polynomial.aeval (realDiag d) (gapPolynomial values ω) := by
  rw [evaluate_diag]
  ext i j
  simp only [lowering,Matrix.mul_diagonal,indicator_eq _ (all j)]
  by_cases a : A i j=0
  · simp [a]
  · rw [drop i j a]
    split <;> simp_all

/-- Signed gaps depend on the incident check energy. For a Pauli involution,
the difference with its conjugation gives that energy drop on each column. -/
theorem incident_drop (near far after : I → ℝ) (A : Mat I) (unit : A*A=1)
    (remote : Commute A (realDiag far))
    (diag : A*realDiag near*A=realDiag after)
    (i j : I) (nonzero : A i j ≠ 0) :
    (near j+far j)-(near i+far i)=near j-after j := by
  have aeq : realDiag near*A = A*realDiag after := by
    rw [← diag,← Matrix.mul_assoc A (A*realDiag near),← Matrix.mul_assoc A A,unit,Matrix.one_mul]
  have a := congrFun (congrFun aeq i) j
  have b := congrFun (congrFun remote.eq i) j
  simp only [realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal] at a b
  have h₁ : (near i:ℂ)=(after j:ℂ) :=
    mul_right_cancel₀ nonzero (a.trans (mul_comm ..))
  have h₂ : (far j:ℂ)=(far i:ℂ) :=
    mul_left_cancel₀ nonzero (b.trans (mul_comm ..))
  have a₁ : near i=after j := by exact_mod_cast h₁
  have b₁ : far j=far i := by exact_mod_cast h₂
  rw [a₁,b₁]; ring

variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

/-- A local polynomial in the incident check energies implements the
frequency selector. The remote energy is absent from the support proof. -/
theorem selector_local (s : Finset X) (A H : PacketSupport.Op X K)
    (a : A ∈ PacketSupport.algebra K s) (h : H ∈ PacketSupport.algebra K s)
    (values : Finset ℝ) (ω : ℝ) :
    A*Polynomial.aeval (H-A*H*A) (gapPolynomial values ω) ∈ PacketSupport.algebra K s := by
  let P := PacketSupport.algebra K s
  let D : P := ⟨H-A*H*A,P.sub_mem h (P.mul_mem (P.mul_mem a h) a)⟩
  have eq : (↑(Polynomial.aeval D (gapPolynomial values ω)) : PacketSupport.Op X K) =
      Polynomial.aeval (H-A*H*A) (gapPolynomial values ω) := by
    change P.val (Polynomial.aeval D _) = _
    exact (Polynomial.aeval_algHom_apply P.val D (gapPolynomial values ω)).symm
  rw [← eq]
  exact P.mul_mem a (Polynomial.aeval D (gapPolynomial values ω)).property

/-- Adjoint preserves the same patch algebra, including for a frequency
component which is not itself Hermitian. -/
theorem adjoint_local (s : Finset X) {P : PacketSupport.Op X K}
    (h : P ∈ PacketSupport.algebra K s) : Pᴴ ∈ PacketSupport.algebra K s := by
  let L := PacketSupport.algebra K s
  induction h using Algebra.adjoin_induction with
  | mem Q hs =>
    obtain ⟨i,hi,B,rfl⟩ := hs
    rw [ModeTensor.local_adjoint]
    exact PacketSupport.site i hi _
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
    exact L.smul_mem L.one_mem _
  | add P Q _ _ hp hq =>
    rw [Matrix.conjTranspose_add]
    exact L.add_mem hp hq
  | mul P Q _ _ hp hq =>
    rw [Matrix.conjTranspose_mul]
    exact L.mul_mem hq hp

theorem exchange_local (s : Finset X) {A R : PacketSupport.Op X K}
    (ha : A ∈ PacketSupport.algebra K s) (hr : R ∈ PacketSupport.algebra K s) :
    A*R+(A*R)ᴴ ∈ PacketSupport.algebra K s :=
  let p := (PacketSupport.algebra K s).mul_mem ha hr
  (PacketSupport.algebra K s).add_mem p (adjoint_local s p)

theorem energy_sum_local {J : Type*} (terms : Finset J) (A : J → PacketSupport.Op X K)
    (patch : J → Finset X) (s : Finset X)
    (term : ∀ i ∈ terms, A i ∈ PacketSupport.algebra K (patch i))
    (inside : ∀ i ∈ terms, patch i ⊆ s) :
    (∑ i ∈ terms, A i) ∈ PacketSupport.algebra K s :=
  (PacketSupport.algebra K s).sum_mem fun i hi => PacketSupport.mono (K := K) (inside i hi) (term i hi)

/-- The support is proved in the physical tensor algebra, while the
comparison with the spectral formula is made in the check eigenbasis. -/
theorem physical_selector (basis : PacketSupport.Op X K ≃ₐ[ℂ] Mat I)
    (s : Finset X) (A N : PacketSupport.Op X K)
    (ha : A ∈ PacketSupport.algebra K s) (hn : N ∈ PacketSupport.algebra K s)
    (near far after : I → ℝ) (values : Finset ℝ) (ω : ℝ)
    (inc : basis N=realDiag near)
    (ss : basis A*basis A=1)
    (remote : Commute (basis A) (realDiag far))
    (changeNear : basis A*realDiag near*basis A=realDiag after)
    (all : ∀ i, near i-after i ∈ values) :
    let P := A*Polynomial.aeval (N-A*N*A) (gapPolynomial values ω)
    P ∈ PacketSupport.algebra K s ∧
      basis P = lowering (fun i => near i+far i) ω (basis A) := by
  refine ⟨selector_local s A N ha hn values ω,?_⟩
  have ed : realDiag near-realDiag after=realDiag (fun i => near i-after i) := by
    ext i j
    by_cases h : i=j <;> simp [realDiag,Matrix.diagonal_apply,h]
  rw [map_mul,← Polynomial.aeval_algHom_apply, map_sub,map_mul,map_mul,inc,changeNear,ed]
  symm
  apply lowering_eq _ _ _ _ values all
  exact fun i j h => incident_drop near far after (basis A) ss remote changeNear i j h

/-- A private packet spin only adds its site to the union of incident
check supports and the support of the Pauli. -/
theorem contact_on_patch (s : Finset X) (A N R : PacketSupport.Op X K)
    (ha : A ∈ PacketSupport.algebra K s) (hn : N ∈ PacketSupport.algebra K s)
    (hr : R ∈ PacketSupport.algebra K s) (values : Finset ℝ) (ω : ℝ) :
    let P := A*Polynomial.aeval (N-A*N*A) (gapPolynomial values ω)
    P*R+(P*R)ᴴ ∈ PacketSupport.algebra K s :=
  exchange_local s (selector_local s A N ha hn values ω) hr

def energyLevels (e : I → ℝ) : Finset ℝ := univ.image e

def energyProjection (e : I → ℝ) (v : ℝ) : Mat I :=
  Matrix.diagonal (fun i => if e i=v then 1 else 0)

/-- The entrywise lowering operator is exactly the energy-projector sum in
S15, irrespective of spectral degeneracy. -/
theorem spectral_slice (e : I → ℝ) (ω : ℝ) (A : Mat I) :
    lowering e ω A =
      ∑ a ∈ energyLevels e, energyProjection e (a-ω)*A*energyProjection e a := by
  ext i j
  simp only [lowering,Matrix.sum_apply,energyProjection,Matrix.diagonal_mul,Matrix.mul_diagonal]
  have row (a : ℝ) : (if e i=a-ω then (1:ℂ) else 0)*A i j*(if e j=a then 1 else 0) =
      if a=e j then (if e j-e i=ω then A i j else 0) else 0 := by
    by_cases h : a=e j
    · subst a
      by_cases ok : e j-e i=ω
      · have eq : e i=e j-ω := by linarith
        simp [ok,eq]
      · have eq : e i≠e j-ω := by intro eq; apply ok; linarith
        simp [ok,eq]
    · simp [h,Ne.symm h]
  simp_rw [row]
  have mem : e j ∈ energyLevels e := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  simp [mem]

/-- Both the positive-gap ladder contact and the zero-gap contact use the
same local selector. A scalar bath normalization never changes its patch. -/
theorem zero_contact_on_patch (s : Finset X) (A N R : PacketSupport.Op X K)
    (ha : A ∈ PacketSupport.algebra K s) (hn : N ∈ PacketSupport.algebra K s)
    (hr : R ∈ PacketSupport.algebra K s) (values : Finset ℝ) (scale : ℂ) :
    scale • ((A*Polynomial.aeval (N-A*N*A) (gapPolynomial values 0))*R) ∈ PacketSupport.algebra K s :=
  (PacketSupport.algebra K s).smul_mem
    ((PacketSupport.algebra K s).mul_mem (selector_local s A N ha hn values 0) hr) scale

/-- A local syndrome pattern fixes the signed drop. This finite list is
constructed from the flipped checks only, and has at most 2^m elements. -/
def candidates {C : Type*} [Fintype C] [DecidableEq C] (weight : C → ℝ) : Finset ℝ :=
  univ.image (fun f : C → Bool => ∑ j, if f j then weight j else -weight j)

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] in
theorem candidate_count {C : Type*} [Fintype C] [DecidableEq C] (weight : C → ℝ) :
    (candidates weight).card ≤ 2^(Fintype.card C) := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_bool]

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] in
theorem local_drop_values {C : Type*} [Fintype C] [DecidableEq C] (weight : C → ℝ) (f : C → Bool) :
    (∑ j : C, ((if f j then weight j else 0) - (if f j then 0 else weight j))) ∈ candidates weight := by
  refine mem_image.mpr ⟨f,mem_univ _,?_⟩
  apply sum_congr rfl
  intro j _
  cases f j <;> simp

/-- Union of the Pauli site, the private packet spin, and the incident
checks. The bound does not count any of the remote checks. -/
def contactPatch {C : Type*} (pauli packet : X) (checks : Finset C) (supp : C → Finset X) :=
  insert pauli (insert packet (checks.biUnion supp))

omit [Fintype X] in
theorem contact_size {C : Type*} (pauli packet : X) (checks : Finset C) (supp : C → Finset X)
    (d q : ℕ) (incidence : checks.card ≤ d) (weight : ∀ i ∈ checks, (supp i).card ≤ q) :
    (contactPatch pauli packet checks supp).card ≤ 2+d*q := by
  have sum : (checks.biUnion supp).card ≤ d*q := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _i ∈ checks, q := sum_le_sum (fun i hi => weight i hi)
         _ = checks.card*q := by simp
         _ ≤ _ := Nat.mul_le_mul_right q incidence
  unfold contactPatch
  have h₁ := card_insert_le pauli (insert packet (checks.biUnion supp))
  have h₂ := card_insert_le packet (checks.biUnion supp)
  omega

theorem incident_on_contact {C : Type*} (pauli packet : X) (checks : Finset C)
    (supp : C → Finset X) (term : C → PacketSupport.Op X K)
    (localTerm : ∀ i ∈ checks, term i ∈ PacketSupport.algebra K (supp i)) :
    (∑ i ∈ checks, term i) ∈ PacketSupport.algebra K (contactPatch pauli packet checks supp) := by
  apply energy_sum_local checks term supp _ localTerm
  intro i hi x hx
  exact mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,hx⟩))

end
end MemoryProofs.PacketExchangeSupport

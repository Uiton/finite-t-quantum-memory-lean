import MemoryProofs.CSSResonantCoordinates
import MemoryProofs.LocalPauliExpansion

namespace MemoryProofs.CSSConePauli
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSSyndromeBasis MemoryProofs.CSSDecodedPauli
open MemoryProofs.CSSMeshCharge (syndromeProjector signOf)
open MemoryProofs.CSSResonantCoordinates (conjugate)
open MemoryProofs.PacketSupport
open MemoryProofs.LocalPauliExpansion (patch_tensor_span tensorsOn)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {I : Type*} [Fintype I] [DecidableEq I]

def factorBasis (b : Bool × Bool) : Mat Bool :=
  (if b.1 then spin .X else 1)*(if b.2 then spin .Z else 1)

private def coefficient (D : Mat Bool) (b : Bool × Bool) : ℂ :=
  if b.1 then
    if b.2 then (D true false-D false true)/2 else (D true false+D false true)/2
  else if b.2 then (D false false-D true true)/2 else (D false false+D true true)/2

private theorem single_expand (D : Mat Bool) : (∑ b, coefficient D b • factorBasis b)=D := by
  ext i j
  cases i <;> cases j <;>
    simp [Fintype.sum_prod_type,Fintype.sum_bool,factorBasis,coefficient,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,spin,PrivatePacket.flip,zSpin,
      Matrix.diagonal_apply,Matrix.one_apply] <;> ring

def patchTensor (s : Finset I) (b : I → Bool × Bool) : Mat (I → Bool) :=
  ModeTensor.tensor (fun i => if i ∈ s then factorBasis (b i) else 1)

theorem patch_expansion (s : Finset I) (D : Mat (I → Bool)) (hs : D ∈ algebra Bool s) :
    ∃ a : (I → Bool × Bool) → ℂ, D=∑ b, a b • patchTensor s b := by
  have span : D ∈ Submodule.span ℂ (Set.range (patchTensor s)) := by
    refine (Submodule.span_le.mpr ?_) (patch_tensor_span s hs)
    rintro _ ⟨f,off,rfl⟩
    let c (i : I) (b : Bool × Bool) :=
      if i ∈ s then coefficient (f i) b else if b=(false,false) then 1 else 0
    have localEq (i : I) :
        (∑ b, c i b • (if i ∈ s then factorBasis b else (1:Mat Bool)))=f i := by
      by_cases h : i ∈ s
      · simpa [c,h] using single_expand (f i)
      · rw [off i h]
        simp [c,h]
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun b => ∏ i, c i (b i),?_⟩
    ext u v
    simp only [patchTensor,ModeTensor.tensor,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => c i b *
      ((if i ∈ s then factorBasis b else (1:Mat Bool)) (u i) (v i)))]
    apply prod_congr rfl
    intro i _
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using
      congrFun (congrFun (localEq i) (u i)) (v i)
  obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp span
  exact ⟨c,h.symm⟩

def siteLetters (i : I) (b : Bool × Bool) : Word I :=
  (if b.1 then [(i,.X)] else []) ++ (if b.2 then [(i,.Z)] else [])

def patchLetters (s : Finset I) (b : I → Bool × Bool) : Word I :=
  s.toList.flatMap (fun i => siteLetters i (b i))

def nativeWord (w : Word I) : Mat (I → Bool) := (w.map raw).prod

private theorem site_word_eq (i : I) (b : Bool × Bool) :
    nativeWord (siteLetters i b)=ModeTensor.localOp i (factorBasis b) := by
  have mul_local (A B : Mat Bool) :
      ModeTensor.localOp i A*ModeTensor.localOp i B=ModeTensor.localOp i (A*B) := by
    unfold ModeTensor.localOp
    rw [ModeTensor.mul]
    apply congrArg ModeTensor.tensor
    funext j
    by_cases h : i=j <;> simp [h]
  have one : ModeTensor.localOp i (1:Mat Bool)=1 := by
    unfold ModeTensor.localOp
    simpa only [ite_self] using (ModeTensor.one (J := I) (K := Bool))
  obtain ⟨x,z⟩ := b
  cases x <;> cases z <;> simp [siteLetters,nativeWord,factorBasis,raw,mul_local,one]

theorem patch_word_eq (s : Finset I) (b : I → Bool × Bool) :
    nativeWord (patchLetters s b)=patchTensor s b := by
  have h (l : List I) (nd : l.Nodup) :
      nativeWord (l.flatMap fun i => siteLetters i (b i))=patchTensor l.toFinset b := by
    induction l with
    | nil => simpa [nativeWord,patchTensor] using (ModeTensor.one (J := I) (K := Bool)).symm
    | cons i l ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      have word_mul (u v : Word I) : nativeWord (u++v)=nativeWord u*nativeWord v := by
        simp only [nativeWord,List.map_append,List.prod_append]
      rw [List.flatMap_cons,word_mul,site_word_eq,ih rest]
      unfold patchTensor ModeTensor.localOp
      rw [ModeTensor.mul]
      apply congrArg ModeTensor.tensor
      funext j
      by_cases eq : i=j
      · subst j
        simp [fresh]
      · simp [eq,Ne.symm eq]
  simpa only [patchLetters,Finset.toList_toFinset] using h s.toList s.nodup_toList

omit [Fintype I] [DecidableEq I] in
theorem patch_word_weight (s : Finset I) (b : I → Bool × Bool) :
    wx (patchLetters s b) ≤ s.card ∧ wz (patchLetters s b) ≤ s.card := by
  have h (l : List I) : wx (l.flatMap fun i => siteLetters i (b i)) ≤ l.length ∧
      wz (l.flatMap fun i => siteLetters i (b i)) ≤ l.length := by
    induction l with
    | nil => simp [wx,wz]
    | cons i l ih =>
      have single : wx (siteLetters i (b i)) ≤ 1 ∧ wz (siteLetters i (b i)) ≤ 1 := by
        obtain ⟨x,z⟩ := b i
        cases x <;> cases z <;> norm_num [siteLetters,wx,wz,xbit,zbit]
      simp only [List.flatMap_cons,DecodedSafety.wx_append,DecodedSafety.wz_append,List.length_cons]
      omega
  simpa only [patchLetters,Finset.length_toList] using h s.toList

variable {X Z : Type*} [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Syn" => syndromeType rx rz

def wordShift (w : Word I) : Syn := ((w.map (shift rx rz)).sum)

def readFrame (C : LabeledBasis rx rz) : Mat (I → Bool) →ₐ[ℂ] Mat (I → Bool) :=
  conjugate C.Uᴴ (by rw [Matrix.conjTranspose_conjTranspose,C.onto])

omit [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
/-- The physical Pauli word transports the incoming syndrome by the
sum of the actual site shifts. -/
theorem word_entry (C : LabeledBasis rx rz) (w : Word I) (i j : I → Bool)
    (different : C.label i ≠ C.label j+wordShift rx rz w) :
    readFrame rx rz C (nativeWord w) i j=0 := by
  induction w generalizing i j with
  | nil =>
    have ne : i≠j := fun eq => different (by simp [eq,wordShift])
    change readFrame rx rz C 1 i j=0
    rw [map_one,Matrix.one_apply_ne ne]
  | cons p w ih =>
    change readFrame rx rz C (raw p*nativeWord w) i j=0
    rw [map_mul,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases zero : readFrame rx rz C (raw p) i k=0
    · rw [zero,zero_mul]
    have h : readFrame rx rz C (raw p)=decoded C.U p := by
      change C.Uᴴ*raw p*(C.Uᴴ)ᴴ=_
      rw [Matrix.conjTranspose_conjTranspose]
      rfl
    rw [h] at zero
    have out := decoded_shift rx rz C.U C.label C.checkAction p i k zero
    have off : C.label k ≠ C.label j+wordShift rx rz w := by
      intro bad
      apply different
      rw [out,bad]
      simp [wordShift,add_left_comm,add_comm,add_assoc]
    rw [ih k j off,mul_zero]

omit [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
/-- The encoded distance can be supplied in its stabilizer-word form.
Lean derives scalar action on each individual sharp syndrome, including
syndromes whose energy is too large for a chosen global decoder. -/
theorem compressed_patch_scalar (C : LabeledBasis rx rz) (a : Syn)
    (R : ℕ) (s : Finset I) (small : s.card<R)
    (distance : ∀ w : Word I, wx w<R → wz w<R → wordShift rx rz w=0 →
      ∃ (z : ℂ) (cs : List (X ⊕ Z)), nativeWord w=z • (cs.map (chipCheck rx rz)).prod)
    (D : Mat (I → Bool)) (localD : D ∈ algebra Bool s) :
    ∃ z : ℂ, syndromeProjector rx rz C a*readFrame rx rz C D*syndromeProjector rx rz C a=
      z • syndromeProjector rx rz C a := by
  let P := syndromeProjector rx rz C a
  have term (c : X ⊕ Z) :
      readFrame rx rz C (chipCheck rx rz c)=Diagonal.realDiag (signOf rx rz C.label c) := by
    change C.Uᴴ*chipCheck rx rz c*(C.Uᴴ)ᴴ=_
    rw [Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,C.checkAction,← Matrix.mul_assoc,C.iso,Matrix.one_mul]
    rfl
  have check_prod (cs : List (X ⊕ Z)) :
      readFrame rx rz C (cs.map (chipCheck rx rz)).prod =
        Matrix.diagonal (fun i => (cs.map fun c => (signOf rx rz C.label c i:ℂ)).prod) := by
    induction cs with
    | nil => simp [map_one,Matrix.diagonal_one]
    | cons c cs ih =>
      simp only [List.map_cons,List.prod_cons,map_mul,term,ih,Diagonal.realDiag,
        Matrix.diagonal_mul_diagonal]
  have each (b : I → Bool × Bool) : ∃ z : ℂ,
      P*readFrame rx rz C (patchTensor s b)*P=z • P := by
    let w := patchLetters s b
    rw [← patch_word_eq]
    by_cases isZero : wordShift rx rz w=0
    · obtain ⟨hwx,hwz⟩ := patch_word_weight s b
      obtain ⟨z,cs,eq⟩ := distance w (hwx.trans_lt small) (hwz.trans_lt small) isZero
      change ∃ u : ℂ, P*readFrame rx rz C (nativeWord w)*P=u • P
      rw [eq,map_smul,check_prod]
      refine ⟨z*(cs.map fun c => (PacketCheckReadout.sign
        (CSSPhysicalReadout.bit (rowMap rx) (rowMap rz) a c):ℂ)).prod,?_⟩
      ext i j
      by_cases same : i=j
      · subst j
        by_cases label : C.label i=a <;>
          simp [P,syndromeProjector,Diagonal.realDiag,signOf,label,Matrix.diagonal_mul_diagonal,
            Matrix.smul_apply]
      · simp [P,syndromeProjector,Diagonal.realDiag,Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply,same]
    · refine ⟨0,?_⟩
      ext i j
      simp only [P,syndromeProjector,Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,
        zero_smul,Matrix.zero_apply]
      by_cases hi : C.label i=a <;> by_cases hj : C.label j=a
      · have ne : C.label i ≠ C.label j+wordShift rx rz w := by simpa [hi,hj,eq_comm] using isZero
        rw [word_entry rx rz C w i j ne]
        simp
      · simp [hj]
      · simp [hi]
      · simp [hi]
  choose z hz using each
  obtain ⟨coeffs,hd⟩ := patch_expansion s D localD
  refine ⟨∑ b, coeffs b*z b,?_⟩
  change P*readFrame rx rz C D*P = _
  rw [hd,map_sum,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_smul]
  apply sum_congr rfl
  intro b _
  rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,hz,smul_smul]

end
end MemoryProofs.CSSConePauli

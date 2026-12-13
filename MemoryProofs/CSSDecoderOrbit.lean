import MemoryProofs.CSSSyndromeCount
import MemoryProofs.CSSFrame

namespace MemoryProofs.CSSDecoderOrbit
open Matrix Finset MemoryProofs.Thermal MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSDecodedPauli MemoryProofs.CSSSyndromeBasis
open MemoryProofs.CSSConePauli MemoryProofs.CSSMeshCharge MemoryProofs.CarrierSwap
open scoped BigOperators ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
local notation "Syndrome" => syndromeType rx rz
local notation "Physical" => (I → Bool)

abbrev Logical (C : LabeledBasis rx rz) := {i : Physical // C.label i=0}

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
private theorem readFrame_adjoint (C : LabeledBasis rx rz) (W : Mat Physical) :
    (readFrame rx rz C W)ᴴ=readFrame rx rz C Wᴴ :=
  CSSResonantCoordinates.conjugate_adjoint C.Uᴴ _ W

private theorem word_unit (w : Word I) : (nativeWord w)ᴴ*nativeWord w=1 := by
  induction w with
  | nil => simp [nativeWord]
  | cons p w ih =>
    change gramUnit (raw p*nativeWord w)
    apply gram_mul (V := nativeWord w) _ ih
    change (raw p)ᴴ*raw p=1
    rw [raw_herm,raw_square]

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
private theorem decoded_word_unit (C : LabeledBasis rx rz) (w : Word I) :
    (readFrame rx rz C (nativeWord w))ᴴ*readFrame rx rz C (nativeWord w)=1 := by
  rw [readFrame_adjoint,← map_mul,word_unit,map_one]

omit [DecidableEq X] [DecidableEq Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
private theorem sector_test (C : LabeledBasis rx rz) (w : Word I)
    (s : Syndrome) (word : wordShift rx rz w=s) :
    syndromeProjector rx rz C s*readFrame rx rz C (nativeWord w)=
      readFrame rx rz C (nativeWord w)*syndromeProjector rx rz C 0 := by
  ext i j
  rw [syndromeProjector,syndromeProjector,Diagonal.realDiag,Diagonal.realDiag,
    Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases ne : readFrame rx rz C (nativeWord w) i j=0
  · simp [ne]
  have h : C.label i=C.label j+s := by
    by_contra a
    exact ne (word_entry rx rz C w i j (word.symm ▸ a))
  have eq : C.label i=s ↔ C.label j=0 := by
    rw [h]
    exact ⟨fun eq => add_right_cancel (eq.trans (zero_add s).symm),fun eq => by rw [eq,zero_add]⟩
  by_cases y : C.label j=0 <;> simp [eq,y]

/-- Transport a basis of the zero-syndrome sector by one physical word
per syndrome. The result has an explicit logical and syndrome index. -/
def sectorFrame (C : LabeledBasis rx rz) (rep : Syndrome → Word I) :
    Matrix Physical (Logical rx rz C × Syndrome) ℂ :=
  fun i j => readFrame rx rz C (nativeWord (rep j.2)) i j.1

omit [DecidableEq X] [DecidableEq Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem sectorFrame_left (C : LabeledBasis rx rz) (rep : Syndrome → Word I)
    (repShift : ∀ s, wordShift rx rz (rep s)=s) :
    let W := sectorFrame rx rz C rep
    Wᴴ*W=1 := by
  intro W
  ext ⟨i,s⟩ ⟨j,t⟩
  by_cases same : s=t
  · subst t
    have h := congrFun (congrFun (decoded_word_unit rx rz C (rep s)) i.val) j.val
    have eq : (i.val=j.val)↔i=j := Subtype.ext_iff.symm
    simpa only [W,sectorFrame,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,Prod.mk.injEq,and_true,eq] using h
  · rw [Matrix.one_apply_ne (fun eq => same (congrArg Prod.snd eq)),Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    by_cases h : C.label k=s
    · have z : W k (j,t)=0 := by
        apply word_entry rx rz C
        rw [repShift,j.property,zero_add,h]
        exact same
      simp [z]
    · have z : W k (i,s)=0 := by
        apply word_entry rx rz C
        rw [repShift,i.property,zero_add]
        exact h
      simp [z]

omit [DecidableEq X] [DecidableEq Z] in
/-- Summing the transported zero-sector projections gives the identity.
The completed frame is onto the physical spin Hilbert space. -/
theorem sectorFrame_right (C : LabeledBasis rx rz) (rep : Syndrome → Word I)
    (repShift : ∀ s, wordShift rx rz (rep s)=s) :
    let W := sectorFrame rx rz C rep
    W*Wᴴ=1 := by
  intro W
  let V (s : Syndrome) := readFrame rx rz C (nativeWord (rep s))
  let P (s : Syndrome) := syndromeProjector rx rz C s
  have prop (s : Syndrome) : V s*P 0*(V s)ᴴ=P s := by
    have move : P s*V s=V s*P 0 := sector_test rx rz C (rep s) s (repShift s)
    rw [← move,Matrix.mul_assoc, mul_eq_one_comm.mp (decoded_word_unit rx rz C (rep s)),Matrix.mul_one]
  have join : (∑ s, P s)=(1:Mat Physical) := by
    ext i j
    by_cases eq : i=j
    · subst j
      simp only [Matrix.sum_apply,P,syndromeProjector,Diagonal.realDiag,Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq,apply_ite,Complex.ofReal_one,Complex.ofReal_zero]
      rw [show (∑ s : Syndrome, if C.label i=s then (1:ℂ) else 0)=1 by simp [Finset.sum_ite_eq]]
    · simp [P,syndromeProjector,Diagonal.realDiag,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply,eq]
  ext i j
  rw [← join,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type,Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← prop,Matrix.mul_apply]
  simp only [W,sectorFrame,Matrix.conjTranspose_apply,
    P,syndromeProjector,Diagonal.realDiag,Matrix.mul_diagonal,V]
  let f (k : Physical) := V s i k * conj (V s j k)
  have eq : (∑ k, (V s i k*(↑(if C.label k=0 then (1:ℝ) else 0):ℂ))*conj (V s j k)) =
      ∑ k ∈ univ.filter (fun v => C.label v=0), f k := by
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases h : C.label k=0 <;> simp [h,f]
  change (∑ x : Logical rx rz C, f x.val) =
    ∑ k, (V s i k*(↑(if C.label k=0 then (1:ℝ) else 0):ℂ))*conj (V s j k)
  rw [eq]
  exact (Finset.sum_subtype _ (fun x => by simp) _).symm

omit [DecidableEq X] [DecidableEq Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
/-- The completed physical decoder basis has the expected energy label
on every column, including correlations using different logical columns. -/
theorem sectorFrame_label (C : LabeledBasis rx rz) (rep : Syndrome → Word I)
    (repShift : ∀ s, wordShift rx rz (rep s)=s)
    (i : Physical) (l : Logical rx rz C) (s : Syndrome)
    (entry : sectorFrame rx rz C rep i (l,s)≠0) :
    C.label i=s := by
  by_contra h
  apply entry
  apply word_entry rx rz C
  simpa only [repShift,l.property,zero_add] using h

open MemoryProofs.SyndromeEnergy (rangeColumn)

private def syndromeOrder (C : LabeledBasis rx rz) :
    (Chip (Logical rx rz C) ((rowMap rz).range) ((rowMap rx).range)) ≃ Logical rx rz C × Syndrome :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
/-- X-generated syndromes come first in the operational decoder. The
native CSS check order lists the X checks first, so the sectors swap. -/
theorem syndrome_order (w : Word I) :
    wordShift rx rz w=(syndrome (rangeColumn (rowMap rz)) (rangeColumn (rowMap rx)) w).swap := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i,a⟩ := p
    change shift rx rz (i,a)+wordShift rx rz w=_
    rw [ih]
    cases a <;>
      simp [syndrome,shift,rangeColumn,SafeSwap.xbit,SafeSwap.zbit,
        Pi.single_zero,Prod.swap,Prod.mk.injEq] <;> first | rfl | exact ⟨rfl,rfl⟩

def decoder (C : LabeledBasis rx rz) (rep : Syndrome → Word I) :
    Matrix Physical ((Chip (Logical rx rz C) ((rowMap rz).range) ((rowMap rx).range))) ℂ :=
  C.U*(sectorFrame rx rz C rep).submatrix id (syndromeOrder rx rz C)

omit [DecidableEq X] [DecidableEq Z] in
theorem decoder_unitary (C : LabeledBasis rx rz) (rep : Syndrome → Word I)
    (repShift : ∀ s, wordShift rx rz (rep s)=s) :
    let F := decoder rx rz C rep
    Fᴴ*F=1 ∧ F*Fᴴ=1 := by
  intro F
  let W := sectorFrame rx rz C rep
  let e := syndromeOrder rx rz C
  let B := W.submatrix id e
  have left : Bᴴ*B=1 := by
    rw [show Bᴴ=Wᴴ.submatrix e id by simp [B,Matrix.conjTranspose_submatrix]]
    have h := Matrix.submatrix_mul_equiv Wᴴ W e (Equiv.refl _) e
    simp only [Equiv.coe_refl] at h
    change Wᴴ.submatrix e id * W.submatrix id e=(1:Mat ((Chip (Logical rx rz C) ((rowMap rz).range) ((rowMap rx).range))))
    rw [h,sectorFrame_left rx rz C rep repShift]
    ext i j
    simp [Matrix.one_apply,e.injective.eq_iff]
  have right : B*Bᴴ=1 := by
    rw [show Bᴴ=Wᴴ.submatrix e id by simp [B,Matrix.conjTranspose_submatrix]]
    have h := Matrix.submatrix_mul_equiv W Wᴴ (Equiv.refl _) e (Equiv.refl _)
    simp only [Equiv.coe_refl] at h
    change W.submatrix id e * Wᴴ.submatrix e id=(1:Mat Physical)
    rw [h,sectorFrame_right rx rz C rep repShift]
    rfl
  constructor
  · change (C.U*B)ᴴ*(C.U*B)=1
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc C.Uᴴ C.U,
      C.iso,Matrix.one_mul,left]
  · change (C.U*B)*(C.U*B)ᴴ=1
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc B Bᴴ,
      right,Matrix.one_mul,C.onto]

private theorem col_apply {P L S T : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (D : Matrix P (Chip L S T) ℂ) (s : S × T) (i : P) (l : L) :
    (D*CSSFrame.selectCol (L := L) s : Matrix P L ℂ) i l=D i (l,s) := by
  simp [Matrix.mul_apply,CSSFrame.selectCol,mul_ite]

omit [DecidableEq X] [DecidableEq Z] in
private theorem decoder_col (C : LabeledBasis rx rz) (rep : Syndrome → Word I) (s : ((rowMap rz).range) × ((rowMap rx).range))
    (i : Physical) (l : Logical rx rz C) :
    (decoder rx rz C rep*CSSFrame.selectCol (L := Logical rx rz C) s : Matrix Physical (Logical rx rz C) ℂ) i l=(nativeWord (rep s.swap)*C.U) i l.val := by
  rw [col_apply]
  have h : C.U*readFrame rx rz C (nativeWord (rep s.swap))=nativeWord (rep s.swap)*C.U := by
    change C.U*(C.Uᴴ*nativeWord (rep s.swap)*(C.Uᴴ)ᴴ)=_
    rw [Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc C.U C.Uᴴ,
      C.onto,Matrix.one_mul]
  change (C.U*readFrame rx rz C (nativeWord (rep s.swap))) i l.val=_
  rw [h]

omit [DecidableEq X] [DecidableEq Z] in
/-- The explicit completed decoder transports each physical
representative to exactly the corresponding syndrome column. -/
theorem representative_column (C : LabeledBasis rx rz) (rep : Syndrome → Word I)
    (zeroRep : rep 0=[]) (s : ((rowMap rz).range) × ((rowMap rx).range)) :
    nativeWord (rep s.swap)*(decoder rx rz C rep*CSSFrame.selectCol (L := Logical rx rz C) (0 : (rowMap rz).range × (rowMap rx).range) : Matrix Physical (Logical rx rz C) ℂ)=
      decoder rx rz C rep*CSSFrame.selectCol s := by
  ext i l
  rw [decoder_col]
  change (∑ j, nativeWord (rep s.swap) i j*(decoder rx rz C rep*CSSFrame.selectCol (L := Logical rx rz C) (0 : (rowMap rz).range × (rowMap rx).range) : Matrix Physical (Logical rx rz C) ℂ) j l)=_
  have zz : (0 : (rowMap rz).range × (rowMap rx).range).swap=(0:Syndrome) := rfl
  simp only [decoder_col,zz,zeroRep,nativeWord,
    List.map_nil,List.prod_nil,Matrix.one_mul]
  rfl
private theorem physical_word (w : Word I) :
    CSSFrame.physicalWord (P := Physical) raw w=nativeWord w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change raw p*CSSFrame.physicalWord raw w=raw p*nativeWord w
    rw [ih]

private theorem word_reverse (w : Word I) : nativeWord w.reverse=(nativeWord w)ᴴ := by
  induction w with
  | nil => simp [nativeWord]
  | cons p w ih =>
    rw [List.reverse_cons]
    simp only [nativeWord,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Matrix.mul_one,Matrix.conjTranspose_mul,raw_herm]
    exact congrArg (fun A : Mat Physical => A*raw p) ih

private theorem word_append (a b : Word I) : nativeWord (a++b)=nativeWord a*nativeWord b := by
  simp [nativeWord,List.map_append,List.prod_append]

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
private theorem word_shift_append (a b : Word I) :
    wordShift rx rz (a++b)=wordShift rx rz a+wordShift rx rz b := by
  simp [wordShift,List.map_append,List.sum_append]

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
private theorem word_shift_reverse (w : Word I) : wordShift rx rz w.reverse=wordShift rx rz w := by
  simp [wordShift,List.map_reverse,List.sum_reverse]

omit [Fintype I] [DecidableEq I] in
private theorem weight_reverse (w : Word I) : wx w.reverse=wx w ∧ wz w.reverse=wz w := by
  induction w with
  | nil => simp
  | cons p w ih =>
    simp [List.reverse_cons,DecodedSafety.wx_append,DecodedSafety.wz_append,wx,wz,ih.1,ih.2,add_comm]

omit [DecidableEq X] [DecidableEq Z] in
private theorem one_check_on_code (C : LabeledBasis rx rz) (rep : Syndrome → Word I)
    (zeroRep : rep 0=[]) (c : X ⊕ Z) :
    chipCheck rx rz c*(decoder rx rz C rep*CSSFrame.selectCol (L := Logical rx rz C) (0 : (rowMap rz).range × (rowMap rx).range) : Matrix Physical (Logical rx rz C) ℂ)=
      decoder rx rz C rep*CSSFrame.selectCol (L := Logical rx rz C) (0 : (rowMap rz).range × (rowMap rx).range) := by
  ext i l
  have basis (k : Physical) : (decoder rx rz C rep*CSSFrame.selectCol (L := Logical rx rz C) (0 : (rowMap rz).range × (rowMap rx).range) : Matrix Physical (Logical rx rz C) ℂ) k l=C.U k l.val := by
    rw [decoder_col]
    simp [Prod.swap,zeroRep,nativeWord]
  change (∑ j, chipCheck rx rz c i j*(decoder rx rz C rep*CSSFrame.selectCol (L := Logical rx rz C) (0 : (rowMap rz).range × (rowMap rx).range) : Matrix Physical (Logical rx rz C) ℂ) j l)=_
  simp only [basis]
  change (chipCheck rx rz c*C.U) i l.val=C.U i l.val
  rw [C.checkAction,Diagonal.realDiag,Matrix.mul_diagonal,l.property]
  simp [CSSPhysicalReadout.bit,LogisticLocal.checkBit,PacketCheckReadout.sign,Diagonal.realDiag]

omit [DecidableEq X] [DecidableEq Z] in
private theorem stabilizers_on_code (C : LabeledBasis rx rz) (rep : Syndrome → Word I)
    (zeroRep : rep 0=[]) (cs : List (X ⊕ Z)) :
    (cs.map (chipCheck rx rz)).prod*(decoder rx rz C rep*CSSFrame.selectCol (L := Logical rx rz C) (0 : (rowMap rz).range × (rowMap rx).range) : Matrix Physical (Logical rx rz C) ℂ)=
      decoder rx rz C rep*CSSFrame.selectCol (L := Logical rx rz C) (0 : (rowMap rz).range × (rowMap rx).range) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.prod_cons,Matrix.mul_assoc,ih,one_check_on_code rx rz C rep zeroRep]

omit [DecidableEq X] [DecidableEq Z] in
/-- The decoder built from actual Pauli representatives obeys the
operational short-word criterion. The discrepancy word is bounded by
twice the original weight in each sector, and acts as a stabilizer. -/
theorem corrects_from_representatives (C : LabeledBasis rx rz) (rep : Syndrome → Word I)
    (repShift : ∀ s, wordShift rx rz (rep s)=s) (zeroRep : rep 0=[])
    (repCost : ∀ w, wx (rep (wordShift rx rz w))≤wx w ∧ wz (rep (wordShift rx rz w))≤wz w)
    (R : ℕ) (r : ℝ) (margin : 2*r≤R)
    (distance : ∀ w : Word I, wx w<R → wz w<R → wordShift rx rz w=0 →
      ∃ (z : ℂ) (cs : List (X ⊕ Z)), nativeWord w=z • (cs.map (chipCheck rx rz)).prod) :
    Corrects (CSSFrame.decoded (decoder rx rz C rep) raw)
      (rangeColumn (rowMap rz)) (rangeColumn (rowMap rx)) r := by
  obtain ⟨left,right⟩ := decoder_unitary rx rz C rep repShift
  apply CSSFrame.corrects_of_stabilizer_section _ _ _ _ r left right (fun s => nativeWord (rep s.swap))
    (representative_column rx rz C rep zeroRep)
  intro w wxr wzr
  let a := rep (wordShift rx rz w)
  let D := a.reverse++w
  have cost := repCost w
  have coef := weight_reverse a
  have x : wx D<R := by
    have h₁ : (wx a:ℝ)≤wx w := by exact_mod_cast cost.1
    have h₂ : (wx D:ℝ)=(wx a:ℝ)+wx w := by simp [D,DecodedSafety.wx_append,coef.1]
    exact_mod_cast (show (wx D:ℝ)<R by linarith)
  have z : wz D<R := by
    have h₁ : (wz a:ℝ)≤wz w := by exact_mod_cast cost.2
    have h₂ : (wz D:ℝ)=(wz a:ℝ)+wz w := by simp [D,DecodedSafety.wz_append,coef.2]
    exact_mod_cast (show (wz D:ℝ)<R by linarith)
  have neutral : wordShift rx rz D=0 := by
    unfold D
    rw [word_shift_append,word_shift_reverse,show wordShift rx rz a=wordShift rx rz w from repShift _]
    have h := CSSReferenceMean.translate_involutive rx rz (wordShift rx rz w) (0:Syndrome)
    simpa only [zero_add] using h
  obtain ⟨u,cs,eq⟩ := distance D x z neutral
  have nz : u≠0 := by
    rintro rfl
    have h := word_unit D
    rw [eq,zero_smul,Matrix.mul_zero] at h
    have eq := congrFun (congrFun h (fun _ : I => false)) (fun _ : I => false)
    exact zero_ne_one (by simpa only [Matrix.zero_apply,Matrix.one_apply_eq] using eq)
  refine ⟨u,nz,(cs.map (chipCheck rx rz)).prod,stabilizers_on_code rx rz C rep zeroRep cs,?_⟩
  rw [physical_word,← syndrome_order]
  have A : nativeWord a*(nativeWord a)ᴴ=1 := mul_eq_one_comm.mp (word_unit a)
  have h : nativeWord D=(nativeWord a)ᴴ*nativeWord w := by
    unfold D
    rw [word_append,word_reverse]
  calc
    _ = nativeWord a*nativeWord D := by rw [h,← Matrix.mul_assoc,A,Matrix.one_mul]
    _ = _ := by rw [eq,Matrix.mul_smul]
section Minimum
open MemoryProofs.BinarySection (supp support_syndrome)
open MemoryProofs.CSSFrame (xword zword separate_representatives)

omit [DecidableEq I] in
/-- A concrete minimum-weight binary representative with a fixed
(classical) choice for ties and the identity representative at zero. -/
private theorem min_exists {A : Type*} (H : Bits I →+ Bits A) (s : H.range) :
    ∃ u, H.rangeRestrict u=s ∧ ∀ v, H.rangeRestrict v=s → weight u≤weight v := by
  obtain ⟨x,hx⟩ := H.rangeRestrict_surjective s
  obtain ⟨u,hs,hu⟩ := MemoryProofs.BinarySection.attained H x
  refine ⟨u,?_,?_⟩
  · exact (Subtype.ext hs).trans hx
  · intro v hv
    rw [hu,MemoryProofs.Barrier.min_syndrome_weight]
    exact Nat.sInf_le ⟨v,congrArg Subtype.val (hv.trans hx.symm),rfl⟩

private def minRep {A : Type*} (H : Bits I →+ Bits A) (s : H.range) : Bits I := by
  classical
  exact if s=0 then 0 else Classical.choose (min_exists H s)

omit [DecidableEq I] in
private theorem minRep_spec {A : Type*} (H : Bits I →+ Bits A) (s : H.range) :
    H.rangeRestrict (minRep H s)=s ∧ ∀ v, H.rangeRestrict v=s → weight (minRep H s)≤weight v := by
  classical
  by_cases h : s=0
  · simp [minRep,h,weight]
  · simpa only [minRep,if_neg h] using Classical.choose_spec (min_exists H s)

private theorem weight_add (x y : Bits I) : weight (x+y)≤weight x+weight y := by
  classical
  have h : supp (x+y) ⊆ supp x ∪ supp y := by
    intro i hi
    simp only [supp,mem_filter,mem_univ,true_and,Finset.mem_union,Pi.add_apply] at hi ⊢
    by_contra! no
    exact hi (by rw [no.1,no.2,zero_add])
  exact (card_le_card h).trans (card_union_le ..)

private theorem single_weight (i : I) (a : Axis) :
    weight (Pi.single i (xbit a:ZMod 2))≤xbit a ∧
      weight (Pi.single i (zbit a:ZMod 2))≤zbit a := by
  classical
  have h : weight (Pi.single i (1:ZMod 2))=1 := by
    have eq : (univ : Finset I).filter (fun j => (Pi.single i (1:ZMod 2):Bits I) j≠0)=({i} : Finset I) := by
      ext j
      by_cases e : j=i <;> simp [e,Pi.single_apply]
    exact congrArg Finset.card eq
  have zero : weight (0:Bits I)=0 := by simp [weight]
  cases a <;> simp only [xbit,zbit,Nat.cast_one,Nat.cast_zero,Pi.single_zero,zero,h,le_rfl, and_self]

def bitsX (w : Word I) : Bits I := (w.map (fun p => Pi.single p.1 (xbit p.2:ZMod 2))).sum
def bitsZ (w : Word I) : Bits I := (w.map (fun p => Pi.single p.1 (zbit p.2:ZMod 2))).sum

theorem bits_weight (w : Word I) : weight (bitsX w)≤wx w ∧ weight (bitsZ w)≤wz w := by
  induction w with
  | nil => simp [bitsX,bitsZ,weight,wx,wz]
  | cons p w ih =>
    have h := single_weight p.1 p.2
    exact ⟨(weight_add _ _).trans (Nat.add_le_add h.1 ih.1),
      (weight_add _ _).trans (Nat.add_le_add h.2 ih.2)⟩

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem bits_shift (w : Word I) :
    wordShift rx rz w=((rowMap rx).rangeRestrict (bitsZ w),(rowMap rz).rangeRestrict (bitsX w)) := by
  induction w with
  | nil => simp [bitsX,bitsZ,wordShift]
  | cons p w ih =>
    change shift rx rz p+wordShift rx rz w=_
    rw [ih]
    simp only [bitsX,bitsZ,List.map_cons,List.sum_cons,map_add]
    rfl

/-- The minimum representatives are constructed from both actual parity
maps of the finite CSS row list. X and Z supports are joined as an ordered
physical Pauli word. -/
def minimumWords (s : Syndrome) : Word I :=
  xword (supp (minRep (rowMap rz) s.2)).toList ++
    zword (supp (minRep (rowMap rx) s.1)).toList

private theorem support_range_map {A : Type*} (H : Bits I →+ Bits A) (a : Bits I) :
    (((supp a).toList).map (rangeColumn H)).sum=H.rangeRestrict a := by
  apply Subtype.ext
  change H.range.subtype (((supp a).toList.map (rangeColumn H)).sum)=H a
  rw [map_list_sum,List.map_map]
  exact support_syndrome H a

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem minimum_words_shift (s : Syndrome) :
    wordShift rx rz (minimumWords rx rz s)=s := by
  rw [syndrome_order]
  let a := minRep (rowMap rz) s.2
  let b := minRep (rowMap rx) s.1
  have h := (separate_representatives (rangeColumn (rowMap rz)) (rangeColumn (rowMap rx))
    (supp a).toList (supp b).toList).1
  change (syndrome (rangeColumn (rowMap rz)) (rangeColumn (rowMap rx))
    (xword (supp a).toList++zword (supp b).toList)).swap = s
  rw [h,support_range_map,support_range_map,(minRep_spec (rowMap rz) s.2).1,(minRep_spec (rowMap rx) s.1).1]
  rfl

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] [DecidableEq I] in
theorem minimum_words_zero : minimumWords rx rz 0=[] := by
  have eq : (supp (0:Bits I)).toList=[] := by simp [supp]
  simp only [minimumWords,minRep,Prod.fst_zero,Prod.snd_zero,if_pos rfl,if_true,eq,
    xword,zword,List.map_nil,List.nil_append]

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype (rowMap rx).range] [Fintype (rowMap rz).range] in
theorem minimum_words_cost (w : Word I) :
    wx (minimumWords rx rz (wordShift rx rz w))≤wx w ∧
      wz (minimumWords rx rz (wordShift rx rz w))≤wz w := by
  let s := wordShift rx rz w
  have h := bits_shift rx rz w
  have hX : (rowMap rz).rangeRestrict (bitsX w)=s.2 := (congrArg Prod.snd h).symm
  have hZ : (rowMap rx).rangeRestrict (bitsZ w)=s.1 := (congrArg Prod.fst h).symm
  have mx := (minRep_spec (rowMap rz) s.2).2 (bitsX w) hX
  have mz := (minRep_spec (rowMap rx) s.1).2 (bitsZ w) hZ
  have p := separate_representatives (rangeColumn (rowMap rz)) (rangeColumn (rowMap rx))
    (supp (minRep (rowMap rz) s.2)).toList (supp (minRep (rowMap rx) s.1)).toList
  change wx (xword (supp (minRep (rowMap rz) s.2)).toList++
      zword (supp (minRep (rowMap rx) s.1)).toList)≤wx w ∧ _
  rw [p.2.1]
  refine ⟨?_,?_⟩
  · simpa only [Finset.length_toList] using mx.trans (bits_weight w).1
  · change wz (xword (supp (minRep (rowMap rz) s.2)).toList++
      zword (supp (minRep (rowMap rx) s.1)).toList)≤wz w
    rw [p.2.2]
    simpa only [Finset.length_toList] using mz.trans (bits_weight w).2

omit [DecidableEq X] [DecidableEq Z] in
/-- The finite row list determines a completed physical decoder whose
operational radius needs only the given short zero-syndrome distance. -/
theorem minimum_decoder_corrects (C : LabeledBasis rx rz) (R : ℕ) (r : ℝ) (margin : 2*r≤R)
    (dist : ∀ w : Word I, wx w<R → wz w<R → wordShift rx rz w=0 →
      ∃ (z : ℂ) (cs : List (X ⊕ Z)), nativeWord w=z • (cs.map (chipCheck rx rz)).prod) :
    Corrects (CSSFrame.decoded (decoder rx rz C (minimumWords rx rz)) raw)
      (rangeColumn (rowMap rz)) (rangeColumn (rowMap rx)) r :=
  corrects_from_representatives rx rz C (minimumWords rx rz) (minimum_words_shift rx rz)
    (minimum_words_zero rx rz) (minimum_words_cost rx rz) R r margin dist

end Minimum
open MemoryProofs.SyndromeEnergy (penaltyEnergy)

omit [DecidableEq X] [DecidableEq Z] in
/-- The same constructed decoder diagonalizes the actual occupied-check
energy. The two basis labelings can therefore be used interchangeably for
a physical energy collar. -/
theorem decoder_energy (orth : ∀ x z, ∑ i, rx x i*rz z i=0) (rep : Syndrome → Word I)
    (shiftEq : ∀ s, wordShift rx rz (rep s)=s) :
    let C := labeledBasis rx rz orth
    let F := decoder rx rz C rep
    let E := penaltyEnergy (rowMap rx) (rowMap rz)
    Fᴴ*CSSPacketSchedule.chipEnergy rx rz*F =
      Diagonal.realDiag (fun i : Chip (Logical rx rz C) (rowMap rz).range (rowMap rx).range => E i.2.swap) := by
  intro C F E
  let W := (sectorFrame rx rz C rep).submatrix id (syndromeOrder rx rz C)
  let Q := Diagonal.realDiag (E ∘ C.label)
  let D := Diagonal.realDiag (fun i : Chip (Logical rx rz C) (rowMap rz).range (rowMap rx).range => E i.2.swap)
  have eq : Q*W=W*D := by
    ext i ⟨l,s⟩
    simp only [Q,D,Diagonal.realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,Function.comp_apply]
    by_cases h : C.label i=s.swap
    · rw [h,mul_comm]
    · have zero : W i (l,s)=0 := by
        by_contra nz
        exact h (sectorFrame_label rx rz C rep shiftEq i l s.swap nz)
      rw [zero,zero_mul,mul_zero]
  have left : Fᴴ*F=1 := (decoder_unitary rx rz C rep shiftEq).1
  have H : CSSPacketSchedule.chipEnergy rx rz*F=F*D := by
    rw [CSSPacketSchedule.chip_energy_basis rx rz orth]
    change (C.U*Q*C.Uᴴ)*(C.U*W)=(C.U*W)*D
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc C.Uᴴ C.U,C.iso,Matrix.one_mul,eq]
  change Fᴴ*CSSPacketSchedule.chipEnergy rx rz*F=D
  rw [Matrix.mul_assoc,H,← Matrix.mul_assoc,left,Matrix.one_mul]
end
end MemoryProofs.CSSDecoderOrbit

import MemoryProofs.DecodedPulse
import MemoryProofs.DecodedCNOT

namespace MemoryProofs.LocalPauliExpansion
open Matrix Finset MemoryProofs.Thermal MemoryProofs.CNOT
open MemoryProofs.SafeSwap MemoryProofs.PacketSupport
open scoped BigOperators Kronecker
noncomputable section
set_option maxHeartbeats 4000000

section Tensors
variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

def tensorsOn (s : Finset X) : Set (Op X K) :=
  {A | ∃ f : X → Mat K, (∀ x, x ∉ s → f x=1) ∧ A=ModeTensor.tensor f}

private theorem tensor_on_mul (s : Finset X) {A B : Op X K}
    (ha : A ∈ tensorsOn s) (hb : B ∈ tensorsOn s) : A*B ∈ tensorsOn s := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  exact ⟨fun x => a x*b x,fun x hx => by simp [ha x hx,hb x hx],ModeTensor.mul a b⟩

/-- The generated tensor patch algebra is contained in the linear span
of products with identity outside the patch. -/
theorem patch_tensor_span (s : Finset X) {A : Op X K} (ha : A ∈ algebra K s) :
    A ∈ Submodule.span ℂ (tensorsOn s) := by
  let M := Submodule.span ℂ (tensorsOn (K := K) s)
  have mul {U V : Op X K} (hu : U ∈ M) (hv : V ∈ M) : U*V ∈ M := by
    refine Submodule.span_induction₂ (p := fun U V _ _ => U*V ∈ M) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
    · exact fun _ _ h k => Submodule.subset_span (tensor_on_mul s h k)
    · intro V _
      rw [zero_mul]
      exact M.zero_mem
    · intro U _
      rw [mul_zero]
      exact M.zero_mem
    · intro a b c _ _ _ h k
      rw [Matrix.add_mul]
      exact M.add_mem h k
    · intro a b c _ _ _ h k
      rw [Matrix.mul_add]
      exact M.add_mem h k
    · intro a U V _ _ h
      rw [Matrix.smul_mul]
      exact M.smul_mem a h
    · intro a U V _ _ h
      rw [Matrix.mul_smul]
      exact M.smul_mem a h
  induction ha using Algebra.adjoin_induction with
  | mem U hu =>
    obtain ⟨x,hx,D,rfl⟩ := hu
    exact Submodule.subset_span
      ⟨fun y => if x=y then D else 1,fun y hy => if_neg (fun eq : x=y => hy (eq ▸ hx)),rfl⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact M.smul_mem r (Submodule.subset_span ⟨fun _ => 1,by simp,ModeTensor.one.symm⟩)
  | add U V _ _ h k => exact M.add_mem h k
  | mul U V _ _ h k => exact mul h k

/-- A tensor with identity factors outside its patch belongs to the
generated local algebra. -/
theorem tensor_supported (s : Finset X) (f : X → Mat K)
    (off : ∀ x, x ∉ s → f x=1) : ModeTensor.tensor f ∈ algebra K s := by
  have trunc (t : Finset X) :
      ModeTensor.tensor (fun x => if x ∈ t then f x else 1) ∈ algebra K t := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.not_mem_empty,if_false,ModeTensor.one] using (algebra K ∅).one_mem
    | @insert i t fresh ih =>
      have eq : ModeTensor.tensor (fun x => if x ∈ insert i t then f x else 1) =
          ModeTensor.localOp i (f i)*ModeTensor.tensor (fun x => if x ∈ t then f x else 1) := by
        rw [ModeTensor.localOp,ModeTensor.mul]
        apply congrArg ModeTensor.tensor
        funext x
        by_cases h : i=x
        · subst x
          simp [fresh]
        · simp [Finset.mem_insert,Ne.symm h,h]
      rw [eq]
      exact (algebra K _).mul_mem (site i (mem_insert_self _ _) _)
        (PacketSupport.mono (Finset.subset_insert _ _) ih)
  have eq : (fun x => if x ∈ s then f x else 1)=f := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx,off]
  simpa only [eq] using trunc s

end Tensors

def xMat : Mat Bit := PhysicalCNOT.mono (fun v => if v=0 then 1 else 0) (fun _ => 1)
def zMat : Mat Bit := PhysicalCNOT.mono id PhysicalCNOT.sign

def siteBasis (b : Bool × Bool) : Mat Bit :=
  (if b.1 then xMat else 1)*(if b.2 then zMat else 1)

private def coeff (D : Mat Bit) (b : Bool × Bool) : ℂ :=
  if b.1 then
    if b.2 then (D 1 0-D 0 1)/2 else (D 1 0+D 0 1)/2
  else if b.2 then (D 0 0-D 1 1)/2 else (D 0 0+D 1 1)/2

/-- The four matrices I, Z, X and XZ span every complex qubit matrix. -/
theorem single_site_expansion (D : Mat Bit) : (∑ b, coeff D b • siteBasis b)=D := by
  classical
  have bits : (univ : Finset Bit)={0,1} := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_prod_type,Fintype.univ_bool,siteBasis,coeff,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,bits,xMat,zMat,
      PhysicalCNOT.mono,PhysicalCNOT.sign,Matrix.one_apply] <;> ring

variable {X : Type*} [Fintype X] [DecidableEq X]

def pauliTensor (s : Finset X) (b : X → Bool × Bool) : Mat (X → Bit) :=
  ModeTensor.tensor (fun x => if x ∈ s then siteBasis (b x) else 1)

private theorem tensor_expand (s : Finset X) (f : X → Mat Bit)
    (off : ∀ x, x ∉ s → f x=1) :
    ModeTensor.tensor f ∈ Submodule.span ℂ (Set.range (pauliTensor s)) := by
  classical
  let c (x : X) (b : Bool × Bool) := if x ∈ s then coeff (f x) b else if b=(false,false) then 1 else 0
  have localEq (x : X) : (∑ b, c x b • (if x ∈ s then siteBasis b else (1:Mat Bit)))=f x := by
    by_cases h : x ∈ s
    · simpa [c,h] using single_site_expansion (f x)
    · rw [off x h]
      simp [c,h]
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun b => ∏ x, c x (b x),?_⟩
  ext u v
  simp only [pauliTensor,ModeTensor.tensor,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun x b => c x b *
    ((if x ∈ s then siteBasis b else (1:Mat Bit)) (u x) (v x)))]
  apply prod_congr rfl
  intro x _
  have h := congrFun (congrFun (localEq x) (u x)) (v x)
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using h

/-- Every operator supported on the patch has an exact Pauli tensor
expansion. Nothing is required of the entries outside its support. -/
theorem supported_expansion (s : Finset X) (D : Mat (X → Bit)) (h : D ∈ algebra Bit s) :
    ∃ c : (X → Bool × Bool) → ℂ, D=∑ b, c b • pauliTensor s b := by
  have span := patch_tensor_span s h
  have sub : Submodule.span ℂ (tensorsOn (K := Bit) s) ≤
      Submodule.span ℂ (Set.range (pauliTensor s)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,off,rfl⟩
    exact tensor_expand s f off
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (sub span)
  exact ⟨c,hc.symm⟩

section Native
open MemoryProofs.NativeCNOTSupport MemoryProofs.PhysicalCNOT MemoryProofs.DecodedCNOT
open MemoryProofs.CSSFrame MemoryProofs.Gibbs
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem chart_x (i : Bool × I) :
    chart I (pauli (i,.X))=ModeTensor.localOp i xMat := by
  obtain ⟨b,i⟩ := i
  have flip : (fun v : Bit => if v=0 then 1 else 0)=(fun v => v+1) := by
    funext v
    fin_cases v <;> decide
  simp only [pauli,stabilizer,xMat,flip,chart_mono,local_mono]
  apply congrArg₂ mono
  · funext u y
    obtain ⟨d,j⟩ := y
    by_cases h : j=i
    · subst j
      cases b <;> cases d <;>
        simp [NativeCNOTSupport.qubitChart,Function.update,PhysicalCNOT.action,xSeed,Pi.add_apply,Pi.single_apply]
    · have hj : i≠j := Ne.symm h
      cases b <;> cases d <;>
        simp [NativeCNOTSupport.qubitChart,Function.update,PhysicalCNOT.action,xSeed,Pi.add_apply,Pi.single_apply,h,hj]
  · funext u
    cases b <;> rfl

theorem chart_z (i : Bool × I) :
    chart I (pauli (i,.Z))=ModeTensor.localOp i zMat := by
  obtain ⟨b,i⟩ := i
  simp only [pauli,stabilizer,zMat,chart_mono,local_mono]
  apply congrArg₂ mono
  · funext u y
    have idu : Function.update u (b,i) (u (b,i))=u := Function.update_eq_self _ _
    change (qubitChart I ((qubitChart I).symm u)) y=Function.update u (b,i) (u (b,i)) y
    rw [idu,(qubitChart I).apply_symm_apply]
  · funext u
    cases b <;> rfl

private def siteWord {Y : Type*} (i : Y) (b : Bool × Bool) : Word Y :=
  (if b.1 then [(i,.X)] else []) ++ (if b.2 then [(i,.Z)] else [])

private theorem site_word_tensor (i : Bool × I) (b : Bool × Bool) :
    chart I (physicalWord pauli (siteWord i b))=ModeTensor.localOp i (siteBasis b) := by
  have product (A B : Mat Bit) :
      ModeTensor.localOp i A*ModeTensor.localOp i B=ModeTensor.localOp i (A*B) := by
    unfold ModeTensor.localOp
    rw [ModeTensor.mul]
    apply congrArg ModeTensor.tensor
    funext j
    by_cases h : i=j <;> simp [h]
  have one : ModeTensor.localOp i (1:Mat Bit)=1 := by
    unfold ModeTensor.localOp
    simpa only [ite_self] using (ModeTensor.one (J := Bool × I) (K := Bit))
  obtain ⟨a,b⟩ := b
  cases a <;> cases b <;>
    simp only [siteWord,siteBasis,Prod.fst,Prod.snd,Bool.false_eq_true,if_false,if_true,
      List.nil_append,List.append_nil,List.cons_append,physicalWord,Matrix.mul_one,Matrix.one_mul,
      map_one,map_mul,chart_x,chart_z,product,one]

private theorem chart_word_append (w v : Word (Bool × I)) :
    chart I (physicalWord pauli (w++v)) =
      chart I (physicalWord pauli w)*chart I (physicalWord pauli v) := by
  induction w with
  | nil => simp [physicalWord]
  | cons a w ih => simp only [List.cons_append,physicalWord,map_mul,ih,Matrix.mul_assoc]

private theorem chart_patch_word (xs : List (Bool × I)) (n : xs.Nodup) (b : Bool × I → Bool × Bool) :
    chart I (physicalWord pauli (xs.flatMap (fun x => siteWord x (b x))))=pauliTensor xs.toFinset b := by
  induction xs with
  | nil => simpa [physicalWord,pauliTensor] using
      (ModeTensor.one (J := Bool × I) (K := Bit)).symm
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp n
    rw [List.flatMap_cons,chart_word_append,site_word_tensor,ih nd]
    unfold pauliTensor ModeTensor.localOp
    rw [ModeTensor.mul]
    apply congrArg ModeTensor.tensor
    funext y
    by_cases eq : x=y
    · subst y
      simp [fresh]
    · simp [eq,Ne.symm eq]

private theorem patch_word_cost {Y : Type*} (xs : List Y) (b : Y → Bool × Bool) :
    wx (xs.flatMap (fun x => siteWord x (b x))) ≤ xs.length ∧
      wz (xs.flatMap (fun x => siteWord x (b x))) ≤ xs.length := by
  induction xs with
  | nil => simp [wx,wz]
  | cons x xs ih =>
    simp only [List.flatMap_cons,DecodedSafety.wx_append,DecodedSafety.wz_append,List.length_cons]
    have small : wx (siteWord x (b x))≤1 ∧ wz (siteWord x (b x))≤1 := by
      obtain ⟨a,c⟩ := b x
      cases a <;> cases c <;> norm_num [siteWord,wx,wz,xbit,zbit]
    omega

/-- The local physical support gives an expansion in the actual native
X and Z Pauli letters, with at most one letter of each type per site. -/
theorem native_short_expansion (s : Finset (Bool × I)) (D : Mat (Space I))
    (h : chart I D ∈ algebra Bit s) :
    ∃ (w : (Bool × I → Bool × Bool) → Word (Bool × I)) (coef : (Bool × I → Bool × Bool) → ℂ),
      (∀ a, wx (w a) ≤ s.card ∧ wz (w a) ≤ s.card) ∧ D=∑ a, coef a • physicalWord pauli (w a) := by
  classical
  obtain ⟨coef,hexp⟩ := supported_expansion s (chart I D) h
  refine ⟨fun b => s.toList.flatMap (fun x => siteWord x (b x)),coef,?_,?_⟩
  · intro b
    simpa only [Finset.length_toList] using patch_word_cost s.toList b
  · apply (chart I).injective
    rw [map_sum]
    simp only [map_smul,chart_patch_word _ s.nodup_toList,Finset.toList_toFinset]
    exact hexp

variable {L S T B : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T] [AddCommGroup S] [AddCommGroup T] [Fintype B] [DecidableEq B]

open MemoryProofs.CarrierSwap MemoryProofs.DecodedHold

/-- The actual moving spin letter therefore satisfies the safe-band swap
identity once the physical support radius fits the decoder promise. -/
theorem moving_letter_safe (s : Finset (Bool × I)) (A : Mat (Space I)) (τ t : ℝ)
    (h : chart I A ∈ algebra Bit s) (U : Matrix (Space I) (Chip L S T) ℂ)
    (left : Uᴴ*U=1) (right : U*Uᴴ=1)
    (hx : Bool × I → S) (hz : Bool × I → T) {r R : ℝ}
    (margin : r+2*(s.card:ℝ)<R) (dec : Corrects (decoded U pauli) hx hz R)
    (base : L) (G : Mat L) (good : S × T → Prop) (band : ∀ v, good v → Safe hx hz r v)
    (V : Mat B) :
    let M := WorkSamples.spinAt (NativeDrive.control I τ) A DrivenContour.Chip.negI t
    let F := (1:Mat L) ⊗ₖ safeGauge (B := B) good
    let W := lift L (siteTensor (Uᴴ*M*U) V)
    (W*twist G-twist G*W)*lift L F=0 := by
  dsimp only
  let M := WorkSamples.spinAt (NativeDrive.control I τ) A DrivenContour.Chip.negI t
  obtain ⟨w,coef,cost,eq⟩ := native_short_expansion (spread s) M (real_letter_support s A τ t h)
  have bound : ((spread s).card:ℝ) ≤ 2*(s.card:ℝ) := by exact_mod_cast spread_card s
  have shortX (a) : r+(wx (w a):ℝ)<R := by
    exact (add_le_add_left ((by exact_mod_cast (cost a).1 : (wx (w a):ℝ) ≤ (spread s).card).trans bound) _).trans_lt margin
  have shortZ (a) : r+(wz (w a):ℝ)<R := by
    exact (add_le_add_left ((by exact_mod_cast (cost a).2 : (wz (w a):ℝ) ≤ (spread s).card).trans bound) _).trans_lt margin
  have expansion : Uᴴ*M*U=∑ a, coef a • wordMatrix (decoded U pauli) (w a) := by
    rw [eq]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      change_frame U pauli left right]
  exact DecodedPulse.expanded_twist_safe (decoded U pauli) hx hz dec base G good band
    w coef shortX shortZ _ expansion V

end Native
end
end MemoryProofs.LocalPauliExpansion

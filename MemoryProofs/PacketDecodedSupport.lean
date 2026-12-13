import MemoryProofs.CSSConePauli
import MemoryProofs.PacketQubitStream
import MemoryProofs.DecodedHold
import MemoryProofs.PacketSwap
import MemoryProofs.PacketProtocolPath

namespace MemoryProofs.PacketDecodedSupport
open Matrix Finset MemoryProofs.Thermal MemoryProofs.PacketSupport
open MemoryProofs.SafeSwap MemoryProofs.CarrierSwap MemoryProofs.DecodedHold MemoryProofs.TensorDynamics
open MemoryProofs.CSSDecodedPauli (raw)
open MemoryProofs.PacketHamiltonianVolterra MemoryProofs.PacketProtocolPath MemoryProofs.PacketMeshClosure

open MemoryProofs.CSSConePauli (patch_expansion patch_word_eq patch_word_weight patchLetters nativeWord patchTensor)
open MemoryProofs.LocalPauliExpansion (patch_tensor_span tensor_supported)
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

variable {I J L S T : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  [AddCommGroup S] [AddCommGroup T]
local notation "Bath" => (J → Bool)

/-- Encode the physical chip and keep all the physical packet sites in the
same order when expressing a joint operator on the decoded carrier. -/
def jointDecoder (U : Matrix (I → Bool) (Chip L S T) ℂ) :
    Op (I ⊕ J) Bool →ₗ[ℂ] Mat (L × Gauge S T Bath) where
  toFun A := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc L (S × T) Bath)
    ((Uᴴ ⊗ₖ (1:Mat Bath)) * PacketQubitStream.splitOperator A * (U ⊗ₖ (1:Mat Bath)))
  map_add' X Y := by simp only [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' z A := by simp only [map_smul,Matrix.mul_smul,Matrix.smul_mul, RingHom.id_apply]

omit [AddCommGroup S] [AddCommGroup T] in
private theorem decoder_tensor (U : Matrix (I → Bool) (Chip L S T) ℂ) (a : I ⊕ J → Mat Bool) :
    jointDecoder U (ModeTensor.tensor a) =
      siteTensor (Uᴴ*ModeTensor.tensor (fun i => a (.inl i))*U)
        (ModeTensor.tensor (fun i => a (.inr i))) := by
  change Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc L (S × T) Bath)
    ((Uᴴ ⊗ₖ (1:Mat Bath)) * _ * (U ⊗ₖ (1:Mat Bath)))=_
  have split : PacketQubitStream.splitOperator (ModeTensor.tensor a) =
      ModeTensor.tensor (fun i => a (.inl i)) ⊗ₖ ModeTensor.tensor (fun i => a (.inr i)) :=
    CSSJointBasis.tensor_split a
  change Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc L (S × T) Bath)
    ((Uᴴ ⊗ₖ (1:Mat Bath)) * PacketQubitStream.splitOperator (ModeTensor.tensor a) * (U ⊗ₖ (1:Mat Bath)))=_
  rw [split,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl


section Flow
omit [AddCommGroup S] [AddCommGroup T]
theorem jointDecoder_one (U : Matrix (I → Bool) (Chip L S T) ℂ) (unit : Uᴴ*U=1) :
    jointDecoder U (1 : Op (I ⊕ J) Bool)=1 := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc L (S × T) Bath)
  let R := (PacketQubitStream.splitOperator (I := I) (J := J))
  change E ((Uᴴ ⊗ₖ (1:Mat Bath))*R 1*(U ⊗ₖ (1:Mat Bath)))=1
  rw [map_one R,Matrix.mul_one,← Matrix.mul_kronecker_mul,unit,Matrix.one_mul,Matrix.one_kronecker_one,map_one E]

omit [AddCommGroup S] [AddCommGroup T]
theorem jointDecoder_mul (U : Matrix (I → Bool) (Chip L S T) ℂ) (onto : U*Uᴴ=1)
    (A D : Op (I ⊕ J) Bool) :
    jointDecoder U (A*D)=jointDecoder U A*jointDecoder U D := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc L (S × T) Bath)
  let F := PacketQubitStream.splitOperator (I := I) (J := J)
  let V := U ⊗ₖ (1:Mat Bath)
  let L₀ := Uᴴ ⊗ₖ (1:Mat Bath)
  change E (L₀*F (A*D)*V)=E (L₀*F A*V)*E (L₀*F D*V)
  have inv : V*L₀=1 := by
    change (U ⊗ₖ (1:Mat Bath))*(Uᴴ ⊗ₖ (1:Mat Bath))=1
    rw [← Matrix.mul_kronecker_mul,onto,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [← map_mul,map_mul]
  apply congrArg E
  calc
    _ = L₀*F A*(V*L₀)*F D*V := by simp only [inv,Matrix.mul_one,Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

omit [AddCommGroup S] [AddCommGroup T]
theorem jointDecoder_adj (U : Matrix (I → Bool) (Chip L S T) ℂ) (A : Op (I ⊕ J) Bool) :
    (jointDecoder U A)ᴴ=jointDecoder U Aᴴ := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc L (S × T) Bath)
  let F := PacketQubitStream.splitOperator (I := I) (J := J)
  let V := U ⊗ₖ (1:Mat Bath)
  have adjE (M : Mat (Chip L S T × Bath)) : (E M)ᴴ=E Mᴴ := by
    ext x y
    rfl
  have adjF : (F A)ᴴ=F Aᴴ := by
    ext x y
    rfl
  have adjV : Vᴴ=Uᴴ ⊗ₖ (1:Mat Bath) := by
    ext ⟨i,b⟩ ⟨j,c⟩
    simp only [V,Matrix.kronecker_apply,Matrix.conjTranspose_apply,star_mul']
    by_cases h : b=c
    · subst c
      simp
    · simp [Matrix.one_apply,h,Ne.symm h]
  change (E ((Uᴴ ⊗ₖ (1:Mat Bath))*F A*V))ᴴ=E ((Uᴴ ⊗ₖ (1:Mat Bath))*F Aᴴ*V)
  rw [← adjV,adjE,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,adjF,Matrix.mul_assoc]

omit [AddCommGroup S] [AddCommGroup T]
/-- Transport the exact physical path and its right generator through
the decoder and the spectator lift. -/
def jointDecodedFlow (U : Matrix (I → Bool) (Chip L S T) ℂ)
    (unit : Uᴴ*U=1) (onto : U*Uᴴ=1) (H : ℝ → Op (I ⊕ J) Bool)
    (P : Flow H) : Flow (fun t => lift L (jointDecoder U (H t))) where
  U := fun t => lift L (jointDecoder U (P.U t))
  continuous_U := by
    let F := (reservoir (B := L × Gauge S T Bath) L).toLinearMap.comp (jointDecoder U)
    exact F.continuous_of_finiteDimensional.comp P.continuous_U
  start := by rw [P.start,jointDecoder_one U unit]; exact (reservoir (B := L × Gauge S T Bath) L).map_one
  unitary_U := by
    intro t
    have adj (A : Op (I ⊕ J) Bool) :
        (lift L (jointDecoder U A))ᴴ=lift L (jointDecoder U Aᴴ) := by
      simp only [lift,adj_tensor,Matrix.conjTranspose_one,jointDecoder_adj]
    rw [adj,← lift_product,← jointDecoder_mul U onto,P.unitary_U,jointDecoder_one U unit]
    exact (reservoir (B := L × Gauge S T Bath) L).map_one
  equation := by
    intro t
    let F := (reservoir (B := L × Gauge S T Bath) L).toLinearMap.comp (jointDecoder U)
    let G := (F.restrictScalars ℝ).toContinuousLinearMap
    have g := G.hasFDerivAt.comp_hasDerivWithinAt t (P.equation t)
    change HasDerivWithinAt (fun s => F (P.U s))
      (F ((DrivenContour.Chip.negI • H t)*P.U t)) (Set.Ici t) t at g
    change HasDerivWithinAt (fun s => F (P.U s)) ((DrivenContour.Chip.negI • F (H t))*F (P.U t)) (Set.Ici t) t
    have eq (A D : Op (I ⊕ J) Bool) : F (A*D)=F A*F D := by
      change lift L (jointDecoder U (A*D))=lift L (jointDecoder U A)*lift L (jointDecoder U D)
      rw [jointDecoder_mul U onto,lift_product]
    simpa only [eq,map_smul] using g
end Flow
private theorem physicalWord_eq (w : Word I) : CSSFrame.physicalWord raw w=nativeWord w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [CSSFrame.physicalWord,ih,nativeWord,List.map_cons,List.prod_cons]

/-- Any physical check-controlled exchange on a bounded joint patch is
safe on the decoder band, including exchanges with coherent packet
matrix elements. Only the chip part of the support spends distance. -/
theorem local_twist_safe (U : Matrix (I → Bool) (Chip L S T) ℂ)
    (unit : Uᴴ*U=1) (onto : U*Uᴴ=1)
    (hx : I → S) (hz : I → T) (r R : ℝ)
    (corr : Corrects (CSSFrame.decoded U raw) hx hz R)
    (good : S × T → Prop) (live : ∀ s, good s → Safe hx hz r s)
    (base : L) (G : Mat L) (patch : Finset (I ⊕ J))
    (small : r+(patch.card:ℝ)<R)
    (D : Op (I ⊕ J) Bool) (localD : D ∈ algebra Bool patch) :
    let P := (1:Mat L) ⊗ₖ safeGauge (B := Bath) good
    let A := lift L (jointDecoder U D)
    (A*twist G-twist G*A)*lift L P=0 := by
  intro P A
  let allow (O : Mat (L × Gauge S T Bath)) : Prop :=
    (lift L O*twist G-twist G*lift L O)*lift L P=0
  have add (O Q : Mat (L × Gauge S T Bath)) (hO : allow O) (hQ : allow Q) : allow (O+Q) := by
    have eq : lift L (O+Q)=lift L O+lift L Q := by
      exact map_add (reservoir L) O Q
    unfold allow at *
    rw [eq]
    rw [show ((lift L O+lift L Q)*twist G-twist G*(lift L O+lift L Q))*lift L P =
      (lift L O*twist G-twist G*lift L O)*lift L P+
        (lift L Q*twist G-twist G*lift L Q)*lift L P by
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul]; abel,hO,hQ,add_zero]
  have scale (a : ℂ) (O : Mat (L × Gauge S T Bath)) (hO : allow O) : allow (a • O) := by
    have eq : lift L (a • O)=a • lift L O := map_smul (reservoir L) a O
    unfold allow at *
    rw [eq,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,Matrix.smul_mul,hO,smul_zero]
  have factor (Q : Mat (I → Bool)) (V : Mat Bath) {s : Finset I}
      (localQ : Q ∈ algebra Bool s) (hs : r+(s.card:ℝ)<R) :
      allow (siteTensor (Uᴴ*Q*U) V) := by
    obtain ⟨a,eq⟩ := patch_expansion s Q localQ
    have part (b : I → Bool × Bool) :
        allow (siteTensor (Uᴴ*patchTensor s b*U) V) := by
      have hw := patch_word_weight s b
      rw [← patch_word_eq,← physicalWord_eq,← CSSFrame.change_frame U raw unit onto]
      apply site_twist_safe _ V G base good
      intro u hu
      obtain ⟨t,v,hv⟩ := DecodedSafety.safe_word (CSSFrame.decoded U raw) hx hz (patchLetters s b)
        (lt_of_le_of_lt (add_le_add_left (by exact_mod_cast hw.1) r) hs)
        (lt_of_le_of_lt (add_le_add_left (by exact_mod_cast hw.2) r) hs) corr (live u hu)
      exact ⟨t,v,hv⟩
    have expand : siteTensor (Uᴴ*Q*U) V=∑ b, a b • siteTensor (Uᴴ*patchTensor s b*U) V := by
      rw [eq]
      ext ⟨i,j,k⟩ ⟨l,m,n⟩
      simp only [siteTensor_apply,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
      apply sum_congr rfl
      intro b _
      ring
    rw [expand]
    apply Finset.sum_induction _ _ add
    · simp [allow,lift,Matrix.zero_kronecker,Matrix.kronecker_zero]
    · intro b _
      exact scale _ _ (part b)
  have h : allow (jointDecoder U D) := by
    refine Submodule.span_induction (p := fun O _ => allow (jointDecoder U O)) ?_ ?_ ?_ ?_
      (patch_tensor_span patch localD)
    · rintro O ⟨f,off,rfl⟩
      let s := univ.filter (fun i : I => Sum.inl i ∈ patch)
      have sub : s.map (Function.Embedding.inl : I ↪ I ⊕ J) ⊆ patch := by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
        exact (mem_filter.mp hj).2
      have size : s.card≤patch.card := (Finset.card_map _).symm.trans_le (card_le_card sub)
      have localQ : ModeTensor.tensor (fun i => f (.inl i)) ∈ algebra Bool s :=
        tensor_supported s _ (fun i hi => off _ (fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)))
      rw [decoder_tensor]
      exact factor _ _ localQ ((add_le_add_left (by exact_mod_cast size) r).trans_lt small)
    · change allow (jointDecoder U 0)
      rw [map_zero]
      simp [allow,lift,Matrix.kronecker_zero]
    · intro X Y _ _ Xh Yh
      change allow (jointDecoder U (X+Y))
      rw [map_add]
      exact add _ _ Xh Yh
    · intro z X _ Xh
      change allow (jointDecoder U (z • X))
      rw [map_smul]
      exact scale _ _ Xh
  exact h

/-- The verified local decoder identity sums over the actual instantaneous
terms of a hold. The number of terms enters only the generator-norm bound. -/
theorem generator_twist_safe {K : Type*} [Fintype K]
    (U : Matrix (I → Bool) (Chip L S T) ℂ)
    (unit : Uᴴ*U=1) (onto : U*Uᴴ=1)
    (hx : I → S) (hz : I → T) (r R : ℝ)
    (corr : Corrects (CSSFrame.decoded U raw) hx hz R)
    (good : S × T → Prop) (live : ∀ s, good s → Safe hx hz r s)
    (base : L) (G : Mat L) (patch : K → Finset (I ⊕ J))
    (small : ∀ k, r+((patch k).card:ℝ)<R) (D : K → Op (I ⊕ J) Bool)
    (localD : ∀ k, D k ∈ algebra Bool (patch k)) :
    let P := (1:Mat L) ⊗ₖ safeGauge (B := Bath) good
    let A := ∑ k, lift L (jointDecoder U (D k))
    (A*twist G-twist G*A)*lift L P=0 := by
  intro P A
  have h (k : K) := local_twist_safe U unit onto hx hz r R corr good live base G
    (patch k) (small k) (D k) (localD k)
  change (((∑ k, lift L (jointDecoder U (D k)))*twist G)-
    (twist G*(∑ k, lift L (jointDecoder U (D k)))))*lift L P=0
  rw [Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib,Matrix.sum_mul]
  exact Finset.sum_eq_zero (fun k _ => h k)

/-- The safe-column identities for supported microscopic terms control
the actual chronological decoder-frame swap, provided the collar
amplitude supplied by the energy estimate holds on that orbit. -/
theorem supported_flow_twist {K : Type*} [Fintype K]
    (U : Matrix (I → Bool) (Chip L S T) ℂ)
    (unit : Uᴴ*U=1) (onto : U*Uᴴ=1)
    (hx : I → S) (hz : I → T) (r R : ℝ)
    (corr : Corrects (CSSFrame.decoded U raw) hx hz R)
    (good : S × T → Prop) (live : ∀ s, good s → Safe hx hz r s)
    (base : L) (G : Mat L) (patch : K → Finset (I ⊕ J))
    (small : ∀ k, r+((patch k).card:ℝ)<R) (D : ℝ → K → Op (I ⊕ J) Bool)
    (H : ℝ → Mat (L × (L × Gauge S T Bath)))
    (eq : ∀ s, H s=∑ k, lift L (jointDecoder U (D s k)))
    (path : PacketHamiltonianVolterra.Flow H) (herm : ∀ s, (H s)ᴴ=H s)
    (C : Matrix (L × (L × Gauge S T Bath)) L ℂ)
    (t h leak : ℝ) (ht : 0≤t) (hh : 0≤h)
    (norm : ‖twist (B := Gauge S T Bath) G‖≤1)
    (localD : ∀ s∈Set.Ico 0 t, ∀ k, D s k ∈ algebra Bool (patch k))
    (strength : ∀ s∈Set.Ico 0 t, ‖H s‖≤h) :
    let F := (1:Mat L) ⊗ₖ safeGauge (B := Bath) good
    let Q := 1-lift L F
    (∀ s∈Set.Ico 0 t, ‖Q*(path.U s*C)‖≤leak) →
    ‖(path.U t*twist G-twist G*path.U t)*C‖≤2*h*leak*t := by
  intro F Q amp
  apply PacketSwap.flow_collar H path herm (twist G) Q C ht hh norm _ amp strength
  intro s hs
  rw [show 1-Q=lift L F by unfold Q; abel,eq]
  exact generator_twist_safe U unit onto hx hz r R corr good live base G patch small (D s) (localD s hs)

/-- The chronological physical collision schedule, with a static sum of
local field terms, inherits the decoded swap estimate. The required
collar amplitude is evaluated on the exact decoded trajectory. -/
theorem physical_schedule_twist {K Y : Type*} [Fintype K] [DecidableEq K] [Fintype Y]
    (U : Matrix (I → Bool) (Chip L S T) ℂ)
    (unit : Uᴴ*U=1) (onto : U*Uᴴ=1)
    (hx : I → S) (hz : I → T) (r R : ℝ)
    (corr : Corrects (CSSFrame.decoded U raw) hx hz R)
    (good : S × T → Prop) (live : ∀ s, good s → Safe hx hz r s)
    (base : L) (G : Mat L) (patch : K ⊕ Y → Finset (I ⊕ J))
    (small : ∀ k, r+((patch k).card:ℝ)<R)
    (H : K → Op (I ⊕ J) Bool) (V : Y → Op (I ⊕ J) Bool)
    (hH : ∀ k, (H k)ᴴ=H k) (hV : ∀ y, (V y)ᴴ=V y)
    (suppH : ∀ k, H k ∈ algebra Bool (patch (.inl k)))
    (suppV : ∀ y, V y ∈ algebra Bool (patch (.inr y)))
    (packets : Mesh K) (times : ∀ l ∈ packets, 0 ≤ l.1)
    (C : Matrix (L × (L × Gauge S T Bath)) L ℂ)
    (h leak : ℝ) (hh : 0≤h) (norm : ‖twist (B := Gauge S T Bath) G‖≤1) :
    let sched := physicalSchedule (physicalPhase H (∑ y, V y)) packets
    let W s := lift L (jointDecoder U (propagate sched s))
    let F := (1:Mat L) ⊗ₖ safeGauge (B := Bath) good
    let Q := 1-lift L F
    (∀ s ∈ Set.Ico 0 (duration packets), ‖Q*(W s*C)‖≤leak) →
    (∀ s ∈ Set.Ico 0 (duration packets),
      ‖lift L (jointDecoder U (layerGenerator sched s))‖≤h) →
    ‖(W (duration packets)*twist G-twist G*W (duration packets))*C‖≤
      2*h*leak*duration packets := by
  intro sched W F Q amp strength
  have timeS (l : ℝ × Op (I ⊕ J) Bool) (hl : l ∈ sched) : 0≤l.1 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact times j hj
  have activeHerm (bs : List (Finset K)) (k : K) :
      (activeContact H bs k)ᴴ=activeContact H bs k := by
    unfold activeContact
    split <;> simp [hH]
  have hermS (l : ℝ × Op (I ⊕ J) Bool) (hl : l ∈ sched) : l.2ᴴ=l.2 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    simp [physicalPhase,Matrix.conjTranspose_add,Matrix.conjTranspose_sum,activeHerm,hV]
  have hermGen (s : ℝ) : (layerGenerator sched s)ᴴ=layerGenerator sched s := by
    have gen (Q : List (ℝ × Op (I ⊕ J) Bool)) (hQ : ∀ l ∈ Q, l.2ᴴ=l.2) (t : ℝ) :
        (layerGenerator Q t)ᴴ=layerGenerator Q t := by
      induction Q generalizing t with
      | nil => simp [layerGenerator]
      | cons l rest ih =>
        obtain ⟨d,A⟩ := l
        by_cases before : d≤t
        · simpa only [layerGenerator,if_pos before] using
            ih (fun _ hl => hQ _ (List.mem_cons_of_mem _ hl)) (t-d)
        · simpa only [layerGenerator,if_neg before] using hQ (d,A) List.mem_cons_self
    exact gen sched hermS s
  have ht : 0≤duration packets := List.sum_nonneg (fun t ht => by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
    exact times l hl)
  let path := jointDecodedFlow U unit onto (layerGenerator sched) (scheduleFlow sched timeS hermS)
  apply PacketSwap.flow_collar _ path _ (twist G) Q C ht hh norm _ amp strength
  · intro s
    simp only [lift,adj_tensor,Matrix.conjTranspose_one,jointDecoder_adj,hermGen]
  intro s hs
  rw [show 1-Q=lift L F by unfold Q; abel]
  obtain ⟨pre,l,rest,hp,hl⟩ := locate packets hs.1 hs.2
  have eq := physical_generator_at (physicalPhase H (∑ y, V y)) pre l rest
    (fun p hp' => times p (hp.symm ▸ List.mem_append_left _ hp')) hl
  have atStep : layerGenerator sched s=physicalPhase H (∑ y, V y) l := by
    change layerGenerator (physicalSchedule (physicalPhase H (∑ y, V y)) packets) s = _
    rwa [hp]
  let D : K ⊕ Y → Op (I ⊕ J) Bool := Sum.elim (activeContact H l.2) V
  have localD (k : K ⊕ Y) : D k ∈ algebra Bool (patch k) := by
    cases k with
    | inl k =>
      change activeContact H l.2 k ∈ _
      unfold activeContact
      split
      · exact suppH k
      · exact (algebra Bool _).zero_mem
    | inr y => exact suppV y
  change (lift L (jointDecoder U (layerGenerator sched s))*twist G-
    twist G*lift L (jointDecoder U (layerGenerator sched s)))*lift L F=0
  have total : lift L (jointDecoder U (layerGenerator sched s))=
      ∑ k, lift L (jointDecoder U (D k)) := by
    rw [atStep,Fintype.sum_sum_type,physicalPhase,map_add,map_sum,map_sum]
    change (reservoir L) ((∑ k, jointDecoder U (activeContact H l.2 k))+
      (∑ y, jointDecoder U (V y)))=_
    rw [map_add,map_sum,map_sum]
    rfl
  rw [total]
  exact generator_twist_safe U unit onto hx hz r R corr good live base G patch small D localD

end
end MemoryProofs.PacketDecodedSupport

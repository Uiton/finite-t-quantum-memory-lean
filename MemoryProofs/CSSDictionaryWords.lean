import MemoryProofs.CSSSyndromeCount

namespace MemoryProofs.CSSDictionaryWords
open Finset MemoryProofs.Barrier MemoryProofs.SafeSwap
open MemoryProofs.CSSPauliChecks MemoryProofs.CSSDecodedPauli MemoryProofs.CSSSyndromeBasis
open MemoryProofs.CSSConePauli MemoryProofs.CSSSyndromeCount
open MemoryProofs.LogisticLocal MemoryProofs.LogisticPaths MemoryProofs.LogisticSemigroup
open MemoryProofs.CSSPhysicalContacts (incidentEnergy incident_drop)
open MemoryProofs.SyndromeEnergy (penaltyEnergy)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {I X Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
variable (rx : X → Bits I) (rz : Z → Bits I)
local notation "Syndrome" => syndromeType rx rz
local notation "E" => penaltyEnergy (rowMap rx) (rowMap rz)
local notation "M" => (Fintype.card I : ℝ)
local notation "sites" => CSSReferenceMean.sites rx rz

omit [Fintype X] [Fintype Z] in
/-- The syndrome walk along an ordered Pauli support equals the
action of its truncated word, with any unused slots padded by identity. -/
theorem prefix_as_word (w : Word I) (x : Syndrome) (k : ℕ) :
    walk sites (fun i => w[i]?) k x=x+wordShift rx rz (w.take k) := by
  induction k with
  | zero => simp [walk,wordShift]
  | succ k ih =>
    rw [walk,ih,List.take_succ]
    by_cases h : k<w.length
    · rw [List.getElem?_eq_getElem h]
      simp only [Option.elim,Option.toList,wordShift,List.map_append,List.map_cons,List.map_nil,
        List.sum_append,List.sum_cons,List.sum_nil,add_zero,CSSReferenceMean.sites,add_assoc]
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
      simp

/-- The true local check incidence bounds the energy rise of each
physical Pauli, independently of the packet realization. -/
theorem site_energy_rise (d : ℕ)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i≠0)).card≤d)
    (p : I × Axis) (x : Syndrome) :
    E (sites p x)-E x≤(d:ℝ) := by
  let δ := shift rx rz p
  have sz : (changedChecks (rowMap rx) (rowMap rz) δ).card≤d := by
    have h := CSSPauliComparison.changed_degree rx rz (Function.Embedding.refl I) p
    have r (c : X ⊕ Z) : (Function.Embedding.refl I) p.1 ∈ CSSPauliChecks.patch (Function.Embedding.refl I)
        (CSSPauliChecks.row rx rz c) ↔ CSSPauliChecks.row rx rz c p.1≠0 :=
      chip_mem_patch (Function.Embedding.refl I) _ _
    exact h.trans (by simpa only [r] using degree p.1)
  have low : 0 ≤ incidentEnergy (rowMap rx) (rowMap rz) δ x :=
    sum_nonneg (fun _ _ => ite_nonneg zero_le_one le_rfl)
  have high : incidentEnergy (rowMap rx) (rowMap rz) δ (x+δ)≤(d:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ changedChecks (rowMap rx) (rowMap rz) δ, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        split <;> norm_num
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast sz
  have diff := incident_drop (rowMap rx) (rowMap rz) δ x
  change E (x+δ)-E x≤(d:ℝ)
  linarith

theorem prefix_energy_rise (d : ℕ)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i≠0)).card≤d)
    (w : Word I) (x : Syndrome) (k : ℕ) :
    E (walk sites (fun i => w[i]?) k x)-E x≤(k:ℝ)*d := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk]
    cases h : w[k]? with
    | none =>
      simp only [Option.elim,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) d]
    | some p =>
      simp only [Option.elim,Nat.cast_succ]
      have jump := site_energy_rise rx rz d degree p (walk sites (fun i => w[i]?) k x)
      linarith

omit [Fintype I] in
/-- At a fixed physical Pauli, each dictionary word contributes at most
one distinct prefix to the path congestion. -/
theorem word_congestion {D : Type*} [Fintype D] (word : D → Word I) (n B : ℕ)
    (simple : ∀ j, (word j).Nodup)
    (incidence : ∀ p, (univ.filter fun j => p ∈ word j).card≤B) :
    ∀ p, (univ.filter (fun j : D × Fin n => (word j.1)[j.2.val]?=some p)).card≤B := by
  classical
  intro p
  let s := univ.filter (fun j : D × Fin n => (word j.1)[j.2.val]?=some p)
  have valid (j : D × Fin n) (h : j ∈ s) : j.2.val < (word j.1).length := by
    by_contra hb
    have no := List.getElem?_eq_none (l := word j.1) (Nat.le_of_not_gt hb)
    exact Option.noConfusion ((mem_filter.mp h).2.symm.trans no)
  have sub : s.card≤(univ.filter (fun j => p ∈ word j)).card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro j hj
      have eq := (mem_filter.mp hj).2
      rw [List.getElem?_eq_getElem (valid j hj),Option.some_inj] at eq
      exact mem_filter.mpr ⟨mem_univ _,eq ▸ List.getElem_mem _⟩
    · rintro ⟨i,a⟩ hi ⟨j,b⟩ hj e
      change i=j at e
      subst j
      have ea := (mem_filter.mp hi).2
      have eb := (mem_filter.mp hj).2
      rw [List.getElem?_eq_getElem (valid (i,a) hi),Option.some_inj] at ea
      rw [List.getElem?_eq_getElem (valid (i,b) hj),Option.some_inj] at eb
      exact congrArg (Prod.mk i) (Fin.ext ((simple i).getElem_inj_iff.mp (ea.trans eb.symm)))
  exact sub.trans (incidence p)

/-- The physical CSS dictionary supplies the actual path and prefix
budget of the reference clock. The remaining descent-count input is
the strict-downhill count on the chosen dilute annulus. -/
theorem reference_mean_from_pauli_words
    [Fintype (rowMap rx).range] [Fintype (rowMap rz).range]
    (C : LabeledBasis rx rz) {D : Type*} [Fintype D] (word : D → Word I)
    (β t l m b u Jmax h lower upper : ℝ) (d n B : ℕ)
    (hb : 0≤β) (ht : 0≤t) (hm : 0≤m) (hbu : b≤u) (hJmax : 0≤Jmax)
    (hh : 0<h) (hn : 0<n) (hB : 0<B)
    (checks : (Fintype.card (X ⊕ Z):ℝ)≤Jmax*M)
    (degree : ∀ i, (univ.filter (fun c => CSSPauliChecks.row rx rz c i≠0)).card≤d)
    (length : ∀ j, (word j).length≤n) (simple : ∀ j, (word j).Nodup)
    (incidence : ∀ p, (univ.filter (fun j => p ∈ word j)).card≤B)
    (many : ∀ x, l*M<E x ∧ E x≤u*M →
      lower*M ≤ ((univ.filter fun j => E (x+wordShift rx rz (word j))-E x≤-1).card:ℝ))
    (total : (Fintype.card D:ℝ)≤upper*M)
    (x : Syndrome) (hx : E x≤b*M) :
    let s := Real.log 2
    let cost := (n:ℝ)*(Real.exp (β*((n:ℝ)*d))*(1+Real.exp (β*d)))*B
    let v := (1-Real.exp (-h*1))/2*lower-Real.exp (-β*1)*Real.exp (h*((n:ℝ)*d))*upper
    let γ := v/cost
    clock E sites β t E x ≤
      (m+Jmax*(Real.exp (-(β*(m-l)-s)*M) +
        t*3*Real.exp (β*d)*M*Real.exp (-(β*(u-b)-s)*M) +
        Real.exp (-(γ*t-(s+β*Jmax)/2)*M)))*M := by
  dsimp only
  let w (j : D) (k : ℕ) := (word j)[k]?
  have endpoint (j : D) (y : Syndrome) : walk sites (w j) n y=y+wordShift rx rz (word j) := by
    unfold w
    rw [prefix_as_word,List.take_of_length_le (length j)]
  have maxJump (j : D) (y : Syndrome) : E (y+wordShift rx rz (word j))-E y≤(n:ℝ)*d := by
    rw [← endpoint]
    exact prefix_energy_rise rx rz d degree (word j) y n
  have gap (j : D) (y : Syndrome) (rise : E y<E (y+wordShift rx rz (word j))) :
      (1:ℝ)≤E (y+wordShift rx rz (word j))-E y := by
    let z := y+wordShift rx rz (word j)
    let N (a : Syndrome) := weight a.1.val+weight a.2.val
    have same (a : Syndrome) : E a=(N a:ℝ) := by simp [N,penaltyEnergy]
    rw [same,same] at rise ⊢
    have hN : N y<N z := by exact_mod_cast rise
    have one : (N y:ℝ)+1 ≤ (N z:ℝ) := by exact_mod_cast hN
    linarith
  have prefixCost (j : D) (k : Fin n) (y : Syndrome) :
      E (walk sites (w j) k y)-E y≤(n:ℝ)*d :=
    (prefix_energy_rise rx rz d degree (word j) y k).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) (Nat.cast_nonneg _))
  exact reference_mean_from_dictionary rx rz C (fun j => wordShift rx rz (word j)) β t l m b u
    ((n:ℝ)*d) d ((n:ℝ)*d) Jmax 1 h lower upper hb ht hm hbu hJmax zero_lt_one hh
    n B hn hB checks maxJump gap many total w endpoint (word_congestion word n B simple incidence)
    prefixCost (site_energy_rise rx rz d degree) x hx

end
end MemoryProofs.CSSDictionaryWords

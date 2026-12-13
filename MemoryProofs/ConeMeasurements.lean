import MemoryProofs.PacketConcentration
import MemoryProofs.ModeTensor

namespace MemoryProofs.ConeMeasurements
open Matrix Finset MemoryProofs.Thermal
open scoped BigOperators Kronecker Matrix.L2OpNorm
noncomputable section

variable {S B J A : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
  [Fintype J] [DecidableEq J] [Fintype A]

/-- A pulled-back check test on the chip and one block of packet spins.
The finite sum permits an arbitrary joint operator on that block. -/
def joint (X : J → A → Mat S) (Y : J → A → Mat B) (j : J) : Mat (S × (J → B)) :=
  ∑ a, X j a ⊗ₖ ModeTensor.localOp j (Y j a)

def reduced (η : J → Mat B) (X : J → A → Mat S) (Y : J → A → Mat B) (j : J) :=
  ∑ a, (η j * Y j a).trace • X j a

/-- Expose an arbitrary joint operator in bath matrix units. -/
def unit (i j : B) : Mat B := fun a b => if a=i ∧ b=j then 1 else 0

omit [Fintype S] [DecidableEq S] in
theorem expand_block (T : Mat (S × B)) :
    (∑ a : B × B, (fun i j : S => T (i,a.1) (j,a.2)) ⊗ₖ unit a.1 a.2) = T := by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp [Matrix.sum_apply,Matrix.kronecker_apply,unit,Fintype.sum_prod_type,mul_ite,
    and_comm,ite_and]

private theorem factor_aux (η : J → Mat B) (norm : ∀ j, (η j).trace=1)
    (X : J → A → Mat S) (Y : J → A → Mat B) (todo : List J) :
    ∀ (used : Finset J) (b : J → Mat B) (ρ : Mat S), todo.Nodup →
    (∀ j ∈ todo, j ∉ used) → (∀ j, j ∉ used → b j=η j) →
    ((ρ ⊗ₖ ModeTensor.tensor b) * (todo.map (joint X Y)).prod).trace =
      (ρ * (todo.map (reduced η X Y)).prod).trace * ∏ j ∈ used, (b j).trace := by
  induction todo with
  | nil =>
    intro used b ρ _ _ fresh
    simp only [List.map_nil,List.prod_nil,Matrix.mul_one,Matrix.trace_kronecker,ModeTensor.trace]
    congr 1
    exact (prod_subset (subset_univ used) (fun j _ hj => by rw [fresh j hj,norm])).symm
  | cons j js ih =>
    intro used b ρ hlist unseen fresh
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hlist
    have absent := unseen j (by simp)
    let next := fun (a : A) (i : J) => b i * (if j=i then Y j a else 1)
    have step (a : A) : (ρ ⊗ₖ ModeTensor.tensor b) * (X j a ⊗ₖ ModeTensor.localOp j (Y j a)) =
        (ρ * X j a) ⊗ₖ ModeTensor.tensor (next a) := by
      rw [← Matrix.mul_kronecker_mul,ModeTensor.localOp,ModeTensor.mul]
    have remain (i : J) (hi : i ∈ js) : i ∉ insert j used := by
      simp only [mem_insert,not_or]; exact ⟨fun eq => hj (eq ▸ hi),unseen i (List.mem_cons_of_mem _ hi)⟩
    have unchanged (a : A) (i : J) (hi : i ∉ insert j used) : next a i=η i := by
      simp only [mem_insert,not_or] at hi
      simp [next,Ne.symm hi.1,fresh i hi.2]
    have mult (a : A) : (∏ i ∈ insert j used, ((next a) i).trace) =
        (η j*Y j a).trace * ∏ i ∈ used, (b i).trace := by
      rw [prod_insert absent]; congr 1
      · simp [next,fresh j absent]
      · apply prod_congr rfl; intro i hi
        have ne : j ≠ i := fun eq => absent (eq ▸ hi)
        simp [next,ne]
    simp only [List.map_cons,List.prod_cons,← Matrix.mul_assoc]
    rw [joint,Matrix.mul_sum,Finset.sum_mul,Matrix.trace_sum]
    simp_rw [step,ih _ _ _ hn remain (unchanged _),mult]
    rw [reduced,Matrix.mul_sum,Finset.sum_mul,Matrix.trace_sum,Finset.sum_mul]
    apply sum_congr rfl; intro a _
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]; ring

theorem factor (η : J → Mat B) (norm : ∀ j, (η j).trace=1)
    (X : J → A → Mat S) (Y : J → A → Mat B) (js : List J) (distinct : js.Nodup) (ρ : Mat S) :
    ((ρ ⊗ₖ ModeTensor.tensor η) * (js.map (joint X Y)).prod).trace =
      (ρ * (js.map (reduced η X Y)).prod).trace := by
  simpa using factor_aux η norm X Y js ∅ η ρ distinct (by simp) (by simp)

omit [Fintype J] [DecidableEq J] in
private theorem scalar_word (T : J → Mat S) (eigen : J → ℂ) (P : Mat S)
    (scalar : ∀ j, T j * P = eigen j • P) (js : List J) :
    (js.map T).prod * P = (js.map eigen).prod • P := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.prod_cons,Matrix.mul_assoc,ih,Matrix.mul_smul,scalar,smul_smul]
    rw [mul_comm]

/-- The spin state may be entangled with spectator degrees of freedom.
Only the column on its sharp syndrome is used. -/
theorem syndrome_product (η : J → Mat B) (norm : ∀ j, (η j).trace=1)
    (X : J → A → Mat S) (Y : J → A → Mat B) (P ρ : Mat S) (support : P*ρ=ρ)
    (trace_one : ρ.trace=1) (eigen : J → ℂ) (scalar : ∀ j, reduced η X Y j * P=eigen j • P)
    (js : List J) (distinct : js.Nodup) :
    ((ρ ⊗ₖ ModeTensor.tensor η) * (js.map (joint X Y)).prod).trace = (js.map eigen).prod := by
  rw [factor η norm X Y js distinct,Matrix.trace_mul_comm]
  have h : (js.map (reduced η X Y)).prod * ρ = (js.map eigen).prod • ρ := calc
    _ = (js.map (reduced η X Y)).prod * (P*ρ) := by rw [support]
    _ = _ := by rw [← Matrix.mul_assoc,scalar_word _ _ _ scalar,Matrix.smul_mul,support]
  rw [h,Matrix.trace_smul,smul_eq_mul,trace_one,mul_one]

variable {L N : Type*} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]

def sector (s : N) : Mat (N × L) := diagonal fun i => if i.1=s then 1 else 0

/-- Commutation with matrix units of the logical algebra on the given sector
forces a scalar column there, even when the full observable has other sectors. -/
theorem scalar_column (T : Mat (N × L)) (s : N) (base : L)
    (co : ∀ l : L, Commute T (unit (s,l) (s,base))) :
    T * sector s = T (s,base) (s,base) • sector s := by
  have column (i : N × L) (l : L) : T i (s,l) = if i=(s,l) then T (s,base) (s,base) else 0 := by
    have h := congrFun (congrFun (co l).eq i) (s,base)
    simpa [Matrix.mul_apply,unit,mul_ite,ite_mul,ite_and,Finset.sum_ite_irrel] using h
  ext i ⟨n,l⟩
  by_cases ns : n=s
  · subst n
    by_cases eq : i=(s,l)
    · subst i; simpa [sector,Matrix.mul_diagonal] using column (s,l) l
    · simpa [sector,Matrix.mul_diagonal,Matrix.diagonal_apply,eq] using column i l
  · by_cases eq : i=(n,l)
    · subst i; simp [sector,Matrix.mul_diagonal,ns]
    · simp [sector,Matrix.mul_diagonal,ns,Matrix.diagonal_apply,eq]

/-- A whole row of the measured same-color marginal, from the Born trace of
the disjoint-cone outcome effects and the logical matrix-unit symmetries. -/
theorem born_row (η : J → Mat B) (norm : ∀ j, (η j).trace=1)
    (X : J → A → Mat (N × L)) (Y : J → A → Mat B) (s : N) (base : L)
    (ρ : Mat (N × L)) (hs : sector s * ρ=ρ) (hρ : ρ.trace=1)
    (self : ∀ j, (reduced η X Y j).IsHermitian)
    (symmetry : ∀ j l, Commute (reduced η X Y j) (unit (s,l) (s,base))) :
    (((ρ ⊗ₖ ModeTensor.tensor η) * (univ.toList.map (joint X Y)).prod).trace).re =
      ∏ j, (reduced η X Y j (s,base) (s,base)).re := by
  classical
  rw [syndrome_product η norm X Y (sector s) ρ hs hρ _
    (fun j => scalar_column _ s base (symmetry j)) univ.toList univ.nodup_toList,univ.prod_map_toList]
  have heq (j : J) := (self j).coe_re_apply_self (s,base)
  have eq : (∏ j, reduced η X Y j (s,base) (s,base)) =
      ((∏ j, (reduced η X Y j (s,base) (s,base)).re : ℝ):ℂ) := by
    rw [Complex.ofReal_prod]; exact prod_congr rfl (fun j _ => (heq j).symm)
  rw [eq,Complex.ofReal_re]

variable {Ω C : Type*} [Fintype Ω] {K : C → Type*} [∀ c, Fintype (K c)] [∀ c, DecidableEq (K c)]

/-- Recover arbitrary within-color tests from the measured marginal rows.
Other colors may be dependent and the full experiment can have extra outcomes. -/
theorem within_of_rows (p : Ω → ℝ) (hit : (c : C) → K c → Ω → Bool)
    (q : (c : C) → K c → Bool → ℝ) (total : ∀ c j, ∑ b, q c j b=1)
    (row : ∀ c (y : K c → Bool),
      (∑ o, if (fun j => hit c j o)=y then p o else 0) = ∏ j, q c j (y j)) :
    PacketConcentration.WithinColor p hit := by
  classical
  intro c f
  have tests (g : K c → Bool → ℝ) :
      PacketConcentration.avg p (fun o => ∏ j, g j (hit c j o)) =
      ∏ j, ∑ b, q c j b*g j b := by
    rw [Fintype.prod_sum]
    calc
      _ = ∑ y : K c → Bool, (∑ o, if (fun j => hit c j o)=y then p o else 0) * ∏ j, g j (y j) := by
        simp only [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro o _
        simp [ite_mul,Finset.sum_ite_eq]
      _ = _ := by simp only [row,prod_mul_distrib]
  have single (j : K c) : PacketConcentration.avg p (fun o => f j (hit c j o)) = ∑ b, q c j b*f j b := by
    let g := fun (i : K c) b => if i=j then f j b else 1
    have test (o : Ω) : (∏ i, g i (hit c i o)) = f j (hit c j o) := by
      rw [prod_eq_single j] <;> simp_all [g]
    have one (i : K c) (_ : i ∈ univ) (ne : i≠j) : (∑ b, q c i b*g i b)=1 := by simpa only [g,if_neg ne,mul_one] using total c i
    have res := tests g
    simp_rw [test] at res
    rw [prod_eq_single j one (by simp)] at res
    simpa [g] using res
  simp_rw [single]; exact tests f

/-- The physical hypotheses imply the independence premise used by the
colored concentration theorem. Each color may have its own grouping of bath
factors. The row hypothesis identifies its measured marginal with a Born
trace and imposes no factorization on the outcome distribution. -/
theorem within_of_cones (p : Ω → ℝ) (hit : (c : C) → K c → Ω → Bool)
    (η : (c : C) → K c → Mat B) (norm : ∀ c j, (η c j).trace=1)
    (X : (c : C) → K c → Bool → A → Mat (N × L)) (Y : (c : C) → K c → Bool → A → Mat B)
    (s : N) (base : L) (ρ : Mat (N × L)) (hs : sector s * ρ=ρ) (hρ : ρ.trace=1)
    (self : ∀ c j b, (reduced (η c) (fun i => X c i b) (fun i => Y c i b) j).IsHermitian)
    (complete : ∀ c j, (∑ b : Bool, reduced (η c) (fun i => X c i b) (fun i => Y c i b) j)=1)
    (symmetry : ∀ c j b l, Commute (reduced (η c) (fun i => X c i b) (fun i => Y c i b) j)
      (unit (s,l) (s,base)))
    (row : ∀ c (y : K c → Bool), (∑ o, if (fun j => hit c j o)=y then p o else 0) =
      (((ρ ⊗ₖ ModeTensor.tensor (η c)) *
        (univ.toList.map (joint (fun j => X c j (y j)) (fun j => Y c j (y j)))).prod).trace).re) :
    PacketConcentration.WithinColor p hit := by
  let q (c : C) (j : K c) (b : Bool) := (reduced (η c) (fun i => X c i b) (fun i => Y c i b) j
      (s,base) (s,base)).re
  apply within_of_rows p hit q
  · intro c j
    have eq := congrArg (fun T : Mat (N × L) => (T (s,base) (s,base)).re) (complete c j)
    simpa [q,Matrix.sum_apply] using eq
  · intro c y
    exact (row c y).trans (born_row (η c) (norm c) (fun j => X c j (y j)) (fun j => Y c j (y j))
      s base ρ hs hρ (fun j => self c j (y j)) (fun j l => symmetry c j (y j) l))

end
end MemoryProofs.ConeMeasurements

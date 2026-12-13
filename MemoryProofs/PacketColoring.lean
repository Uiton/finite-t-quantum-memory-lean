import MemoryProofs.PacketSupport

namespace MemoryProofs.PacketColoring
open Finset MemoryProofs.PacketSupport
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {S X : Type*} [Fintype S] [DecidableEq S] [DecidableEq X]

/-- Greedy finite coloring using at most one more color than the
number of conflicting labels at any vertex. -/
theorem greedy (conflict : S → S → Prop) [DecidableRel conflict]
    (symm : Symmetric conflict) (q : ℕ)
    (deg : ∀ i, (univ.filter (fun j => conflict i j)).card ≤ q) :
    ∃ color : S → Fin (q+1), ∀ i j, conflict i j → i≠j → color i≠color j := by
  have build (s : Finset S) :
      ∃ color : S → Fin (q+1), ∀ i ∈ s, ∀ j ∈ s, conflict i j → i≠j → color i≠color j := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c,hc⟩ := ih
      let used := (s.filter (conflict a)).image c
      have smaller : used.card < (univ : Finset (Fin (q+1))).card := by
        rw [card_univ,Fintype.card_fin]
        have sub : s.filter (conflict a) ⊆ univ.filter (conflict a) :=
          fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
        exact Nat.lt_succ_of_le ((card_image_le.trans (card_le_card sub)).trans (deg a))
      obtain ⟨k,_,hk⟩ := Finset.exists_mem_not_mem_of_card_lt_card smaller
      let next := fun i => if i=a then k else c i
      refine ⟨next,?_⟩
      intro i hi j hj h ij
      by_cases ia : i=a
      · subst i
        have ja : j≠a := ij.symm
        have j' : j ∈ s := (mem_insert.mp hj).resolve_left ja
        have nj : c j ∈ used := mem_image.mpr ⟨j,mem_filter.mpr ⟨j',h⟩,rfl⟩
        simp only [next,if_pos rfl,if_neg ja]
        exact fun eq => hk (eq.symm ▸ nj)
      · have i' : i ∈ s := (mem_insert.mp hi).resolve_left ia
        by_cases ja : j=a
        · subst j
          have ni : c i ∈ used := mem_image.mpr ⟨i,mem_filter.mpr ⟨i',symm h⟩,rfl⟩
          simp only [next,if_neg ia,if_pos rfl]
          exact fun eq => hk (eq ▸ ni)
        · have j' : j ∈ s := (mem_insert.mp hj).resolve_left ja
          simpa only [next,if_neg ia,if_neg ja] using hc i i' j j' h ij
  obtain ⟨h,hgood⟩ := build univ
  exact ⟨h,fun i j => hgood i (mem_univ _) j (mem_univ _)⟩

/-- For a family of bounded patches, the number of patches conflicting
with one patch is controlled by its size times the site incidence. -/
theorem overlap_count (patch : S → Finset X) (v d : ℕ)
    (size : ∀ i, (patch i).card ≤ v)
    (degree : ∀ x, (univ.filter fun i => x ∈ patch i).card ≤ d) (i : S) :
    (univ.filter fun j => ¬Disjoint (patch i) (patch j)).card ≤ v*d := by
  let f (x : X) := univ.filter fun i => x ∈ patch i
  have sub : (univ.filter fun j => ¬Disjoint (patch i) (patch j)) ⊆ (patch i).biUnion f := by
    intro j hj
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  refine ((card_le_card sub).trans Finset.card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _x ∈ patch i, d := sum_le_sum (fun x _ => degree x)
    _ = (patch i).card*d := by simp
    _ ≤ _ := Nat.mul_le_mul_right d (size i)

/-- One color witnesses pairwise disjoint support. The number of colors
depends on local sizes and incidence only. -/
theorem disjoint_colors (patch : S → Finset X) (v d : ℕ)
    (size : ∀ i, (patch i).card ≤ v)
    (degree : ∀ x, (univ.filter fun i => x ∈ patch i).card ≤ d) :
    ∃ color : S → Fin (v*d+1),
      ∀ i j, i≠j → color i=color j → Disjoint (patch i) (patch j) := by
  obtain ⟨color,h⟩ := greedy (fun i j => ¬Disjoint (patch i) (patch j))
    (fun _ _ h h' => h h'.symm) (v*d) (overlap_count patch v d size degree)
  exact ⟨color,fun i j neq eq => Classical.byContradiction (fun bad => h i j bad neq eq)⟩

theorem mem_neighborhood (near : X → Finset X) (r : ℕ) (s : Finset X) (x : X) :
    x ∈ (neighbors near)^[r] s ↔ ∃ y ∈ s, x ∈ (neighbors near)^[r] {y} := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    simp only [Function.iterate_succ_apply',neighbors,mem_biUnion]
    constructor
    · rintro ⟨u,hu,hx⟩
      obtain ⟨y,hy,huy⟩ := (ih u).mp hu
      exact ⟨y,hy,u,huy,hx⟩
    · rintro ⟨y,hy,u,hu,hx⟩
      exact ⟨u,(ih u).mpr ⟨y,hy,hu⟩,hx⟩

/-- Reversing a path in the site graph preserves its allowed length. -/
theorem neighborhood_symm (near : X → Finset X) (symm : ∀ {x y}, x ∈ near y → y ∈ near x)
    (r : ℕ) (x y : X) (h : x ∈ (neighbors near)^[r] {y}) :
    y ∈ (neighbors near)^[r] {x} := by
  induction r generalizing x y with
  | zero => simpa only [Function.iterate_zero,id_eq,mem_singleton] using (mem_singleton.mp h).symm
  | succ r ih =>
    rw [Function.iterate_succ_apply',neighbors] at h
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h
    rw [Function.iterate_succ_apply]
    apply (mem_neighborhood near r _ y).mpr
    refine ⟨u,?_,ih u y hu⟩
    exact mem_biUnion.mpr ⟨x,mem_singleton_self _,symm hx⟩

/-- Cone incidence stays bounded on a symmetric bounded-degree graph.
This bounds the number of colors needed for all final checks. -/
theorem color_neighborhoods (near : X → Finset X)
    (symm : ∀ {x y}, x ∈ near y → y ∈ near x)
    (patch : S → Finset X) (v b d r : ℕ)
    (size : ∀ i, (patch i).card ≤ v)
    (degree : ∀ x, (univ.filter fun i => x ∈ patch i).card ≤ b)
    (nearSize : ∀ x, (near x).card ≤ d) :
    let cone := fun j => (neighbors near)^[r] (patch j)
    ∃ color : S → Fin ((v*d^r)*(d^r*b)+1),
      ∀ i j, i≠j → color i=color j → Disjoint (cone i) (cone j) := by
  intro cone
  have cSize (j : S) : (cone j).card ≤ v*d^r :=
    (ball_size near (patch j) d r nearSize).trans (Nat.mul_le_mul_right _ (size j))
  have inc (x : X) : (univ.filter fun j => x ∈ cone j).card ≤ d^r*b := by
    let ball := (neighbors near)^[r] {x}
    let f (y : X) := univ.filter fun j => y ∈ patch j
    have sub : (univ.filter fun j => x ∈ cone j) ⊆ ball.biUnion f := by
      intro j hj
      have hj' : x ∈ (neighbors near)^[r] (patch j) := (mem_filter.mp hj).2
      obtain ⟨y,hy,h⟩ := (mem_neighborhood near r (patch j) x).mp hj'
      exact mem_biUnion.mpr ⟨y,neighborhood_symm near symm r x y h,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
    have card₀ : ball.card ≤ d^r := by simpa only [card_singleton,one_mul] using ball_size near {x} d r nearSize
    calc
      _ ≤ ∑ y ∈ ball,(f y).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _y ∈ ball,b := sum_le_sum (fun y _ => degree y)
      _ = ball.card*b := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ card₀
  exact disjoint_colors cone (v*d^r) (d^r*b) cSize inc

end
end MemoryProofs.PacketColoring

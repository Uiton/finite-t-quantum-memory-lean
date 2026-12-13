import MemoryProofs.CSSQuotientChecks

namespace MemoryProofs.CSSCubeStars
open Finset Matrix MemoryProofs.CSSCongruenceLift MemoryProofs.CSSQuotientChecks
open scoped Pointwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {D G V : Type*} [Group G] [MulAction G V]

/-- A product face is represented by the endpoint sets of its factors.
The action is diagonal, with the same deck element in each factor. -/
abbrev Face (D V : Type*) := D → Set V

def Wide (S : Set V) := ∃ a ∈ S, ∃ b ∈ S, a ≠ b

def Step (x y : Face D V) : Prop :=
  x ≤ y ∧ ∃ r, ¬ Wide (x r) ∧ Wide (y r) ∧ ∀ i, i ≠ r → x i = y i

theorem translate_mono (g : G) : Monotone (fun x : Face D V => g • x) :=
  fun _ _ h i => Set.smul_set_mono (h i)

theorem wide_translate (g : G) (S : Set V) : Wide (g • S) ↔ Wide S := by
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,ne⟩
    exact ⟨a,ha,b,hb,fun e => ne (congrArg (g • ·) e)⟩
  · rintro ⟨a,ha,b,hb,ne⟩
    exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,fun e => ne (MulAction.injective g e)⟩

theorem Step.translate {x y : Face D V} (h : Step x y) (g : G) : Step (g • x) (g • y) := by
  obtain ⟨le,i,a,b,rest⟩ := h
  exact ⟨translate_mono g le,i,mt (wide_translate g _).mp a,(wide_translate g _).mpr b,
    fun k hk => congrArg (g • ·) (rest k hk)⟩

/-- It suffices that the action be free on vertices of the product.
Individual factor actions may have stabilizers. -/
theorem star_unique (col : D → V → Bool)
    (pres : ∀ (g : G) i v, col i (g • v)=col i v)
    (free : ∀ (v : D → V) (g h : G), g • v=h • v → g=h)
    {x z : Face D V} (live : ∀ i, (x i).Nonempty)
    (proper : ∀ i, Set.InjOn (col i) (z i))
    {g h : G} (a : x ≤ g • z) (b : x ≤ h • z) : g=h := by
  choose v hv using live
  choose p hp ep using fun i => Set.mem_smul_set.mp (a i (hv i))
  choose q hq eq using fun i => Set.mem_smul_set.mp (b i (hv i))
  apply free p
  funext i
  have e : p i=q i := proper i (hp i) (hq i) (by
    rw [← pres g i (p i),← pres h i (q i),ep,eq])
  exact (ep i).trans (by rw [Pi.smul_apply,e]; exact (eq i).symm)

section Cube
variable [DecidableEq D]

/-- The other intermediate face is obtained by growing the second
factor first. Every intermediate face is one of the two. -/
theorem diamond {x y z : Face D V} (a : Step x y) (b : Step y z) :
    ∃ w, Step x w ∧ Step w z ∧ w ≠ y ∧ ∀ t, Step x t → Step t z → t=y ∨ t=w := by
  obtain ⟨xy,r,xr,yr,ar⟩ := a
  obtain ⟨yz,s,ys,zs,bs⟩ := b
  have rs : r ≠ s := by rintro rfl; exact ys yr
  have xs : ¬ Wide (x s) := by rwa [ar _ rs.symm]
  have zr : Wide (z r) := by rwa [← bs _ rs]
  let w := Function.update x s (z s)
  have ws : w s = z s := Function.update_self ..
  have wr (k) (hk : k ≠ s) : w k=x k := Function.update_of_ne hk _ _
  have away (k) (kr : k≠r) (ks : k≠s) : x k=z k := (ar k kr).trans (bs k ks)
  have wz (k) (kr : k≠r) : w k=z k := by
    by_cases ks : k=s
    · exact ks.symm ▸ ws
    · exact (wr k ks).trans (away k kr ks)
  refine ⟨w,⟨?_,s,xs,ws.symm ▸ zs,fun k hk => (wr k hk).symm⟩,
    ⟨?_,r,by rwa [wr _ rs],zr,wz⟩,?_,?_⟩
  · intro k
    by_cases e : k=s
    · subst k; rw [ws]; exact (xy.trans yz) s
    · rw [wr k e]
  · intro k
    by_cases e : k=s
    · subst k; rw [ws]
    · rw [wr k e]; exact (xy.trans yz) k
  · intro e
    apply ys
    rw [← e,ws]
    exact zs
  · rintro t ⟨_,i,xi,ti,ai⟩ ⟨_,j,tj,_,bj⟩
    have ij : i ≠ j := by rintro rfl; exact tj ti
    have iz := bj i ij
    by_cases ir : i=r
    · left
      funext k
      by_cases ki : k=i
      · subst k; rw [iz,bs _ (ir ▸ rs : i ≠ s)]
      · rw [← ai k ki,ar k (by rwa [← ir])]
    · have is' : i=s := by
        by_contra h
        apply xi
        rw [away i ir h,← iz]
        exact ti
      right
      funext k
      by_cases ki : k=i
      · subst k; rw [iz,is',ws]
      · rw [← ai k ki,wr k (by rwa [← is'])]


end Cube

variable {I J L : Type*} {x : I → Face D V} {y : J → Face D V} {z : L → Face D V}

/-- Fundamental-domain data. Only the intermediate rank needs to be
exhaustive, and only over the intervals used by the two differentials. -/
structure Domain (G : Type*) [Group G] [MulAction G V]
    (x : I → Face D V) (y : J → Face D V) (z : L → Face D V) where
  col : D → V → Bool
  pres : ∀ (g : G) i v, col i (g • v)=col i v
  free : ∀ (v : D → V) (g h : G), g • v=h • v → g=h
  live : ∀ i k, (x i k).Nonempty
  middle : ∀ j k, Set.InjOn (col k) (y j k)
  top : ∀ l k, Set.InjOn (col k) (z l k)
  sep : ∀ j k (g h : G), g • y j=h • y k → j=k
  cover : ∀ i l (g : G) t, Step (x i) t → Step t (g • z l) → ∃ j, ∃ h : G, h • y j=t

def Inc (G : Type*) [Group G] [MulAction G V] (p q : Face D V) := ∃ g : G, Step p (g • q)

open scoped Classical in
def shift (G : Type*) [Group G] [MulAction G V] (p q : Face D V) : G :=
  if h : Inc G p q then h.choose else 1

theorem realize {p q : Face D V} (h : Inc G p q) : Step p (shift G p q • q) := by
  unfold shift
  rw [dif_pos h]
  exact h.choose_spec

def Path (G : Type*) [Group G] [MulAction G V] (p q t : Face D V) :=
  Inc G p q ∧ Inc G q t

theorem path_lift {p q t : Face D V} (h : Path G p q t) :
    Step p (shift G p q • q) ∧ Step (shift G p q • q) ((shift G p q*shift G q t) • t) := by
  rw [MulAction.mul_smul]
  exact ⟨realize h.1,(realize h.2).translate _⟩

theorem Domain.composite (A : Domain G x y z) (i : I) (j : J) (l : L)
    (h : Path G (x i) (y j) (z l)) :
    ∀ g : G, x i ≤ g • z l → g=shift G (x i) (y j)*shift G (y j) (z l) := by
  intro g hg
  obtain ⟨a,b⟩ := path_lift h
  exact star_unique A.col A.pres A.free (A.live i) (A.top l) hg (a.1.trans b.1)

/-- A quotient interval containing a path contains exactly two
intermediate representatives, with no multiplicities or fixed points. -/
theorem Domain.two (A : Domain G x y z) (i : I) (j : J) (l : L)
    (h : Path G (x i) (y j) (z l)) :
    ∃ k, k ≠ j ∧ Path G (x i) (y k) (z l) ∧
      ∀ r, Path G (x i) (y r) (z l) → r=j ∨ r=k := by
  classical
  obtain ⟨a,b⟩ := path_lift h
  obtain ⟨w,c,d,ne,all⟩ := diamond a b
  obtain ⟨k,g,e⟩ := A.cover i l _ w c d
  refine ⟨k,?_,⟨⟨g,e.symm ▸ c⟩,?_⟩,?_⟩
  · rintro rfl
    apply ne
    rw [← e]
    have eq := star_unique A.col A.pres A.free (A.live i) (A.middle k)
      (show x i ≤ g • y k by rw [e]; exact c.1) a.1
    rw [eq]
  · have t := d.translate g⁻¹
    rw [← e,inv_smul_smul,← MulAction.mul_smul] at t
    exact ⟨_,t⟩
  · intro r hr
    obtain ⟨u,v⟩ := path_lift hr
    rw [A.composite i j l h _ (u.1.trans v.1)] at v
    rcases all _ u v with eq|eq
    · exact Or.inl (A.sep _ _ _ _ eq)
    · exact Or.inr (A.sep _ _ _ _ (eq.trans e.symm))


variable {K : Type*} [Field K] [CharP K 2] [Fintype J]
  {T : J → Type*} [∀ j, Fintype (T j)]
variable (a : Matrix (Sigma T) I K) (b : Matrix L (Sigma T) K)
  (lower : ∀ j i, a j i ≠ 0 → Inc G (x i) (y j.1))
  (upper : ∀ l j, b l j ≠ 0 → Inc G (y j.1) (z l))

def through (l : L) (i : I) (j : J) := ∑ t, b l ⟨j,t⟩ * a ⟨j,t⟩ i

variable (flat : ∀ l i j k, Path G (x i) (y j) (z l) → Path G (x i) (y k) (z l) →
  through a b l i j = through a b l i k)

include lower upper flat in
theorem Domain.chain (A : Domain G x y z) : b*a=0 := by
  classical
  ext l i
  rw [Matrix.mul_apply,Matrix.zero_apply,Fintype.sum_sigma]
  change ∑ j, through a b l i j = 0
  have outside (j : J) (h : ¬ Path G (x i) (y j) (z l)) : through a b l i j=0 := by
    apply sum_eq_zero
    intro t _
    by_contra nz
    obtain ⟨u,v⟩ := mul_ne_zero_iff.mp nz
    exact h ⟨lower _ _ v,upper _ _ u⟩
  by_cases p : ∃ j, Path G (x i) (y j) (z l)
  · obtain ⟨j,hj⟩ := p
    obtain ⟨k,ne,hk,pair⟩ := A.two i j l hj
    rw [← sum_subset (subset_univ ({k,j} : Finset J)),sum_pair ne,flat l i k j hk hj,
      ← two_mul,show (2:K)=0 from CharP.cast_eq_zero K 2,zero_mul]
    intro r _ hr
    apply outside
    intro path
    exact hr (by simpa [or_comm] using pair r path)
  · exact sum_eq_zero fun j _ => outside _ fun h => p ⟨j,h⟩

variable {S Q : Type*} [Fintype S] [DecidableEq S] [Algebra (ZMod 2) K]
  [Group Q] [DecidableEq Q] [Fintype Q]

include lower upper flat in
/-- Construct the voltages from face orbits. No lift, involution or
vanishing base product is supplied by the caller. -/
theorem Domain.binary_rows (A : Domain G x y z) (π : G →* Q) (basis : Basis S (ZMod 2) K) :
    let X := (binary basis (liftTable a (fun j i => π (shift G (x i) (y j.1)))))ᵀ
    let Z := binary basis (liftTable b (fun l j => π (shift G (y j.1) (z l))))
    ∀ c d, ∑ i, X c i * Z d i=0 := by
  classical
  have pick (l : L) (i : I) : ∃ u : G, ∀ g : G, x i ≤ g • z l → g=u := by
    by_cases e : ∃ g : G, x i ≤ g • z l
    · obtain ⟨u,hu⟩ := e
      exact ⟨u,fun _ hg => star_unique A.col A.pres A.free (A.live i) (A.top l) hg hu⟩
    · exact ⟨1,fun g hg => (e ⟨g,hg⟩).elim⟩
  choose u hu using pick
  exact binary_orth basis _ _ (lift_from_stars π translate_mono x (fun j => y j.1) z a b
    (fun j i => shift G (x i) (y j.1)) (fun l j => shift G (y j.1) (z l)) u
    (fun j i h => (realize (lower j i h)).1) (fun l j h => (realize (upper l j h)).1)
    hu (A.chain a b lower upper flat))

end
end MemoryProofs.CSSCubeStars

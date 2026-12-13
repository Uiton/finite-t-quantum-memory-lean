import MemoryProofs.CSSDegreeHomology

namespace MemoryProofs.CSSPhysicalCylinder
open LinearMap CSSDegreeHomology
noncomputable section
set_option autoImplicit false

variable {F A₀ A₁ A₂ A₃ B₁ B₂ B₃ E : Type*} [Field F] [CharP F 2]
  [AddCommGroup A₀] [Module F A₀] [AddCommGroup A₁] [Module F A₁]
  [AddCommGroup A₂] [Module F A₂] [AddCommGroup A₃] [Module F A₃]
  [AddCommGroup B₁] [Module F B₁] [AddCommGroup B₂] [Module F B₂]
  [AddCommGroup B₃] [Module F B₃] [AddCommGroup E] [Module F E]

variable {A : Window F A₃ A₂ A₁} {B : Window F B₃ B₂ B₁}
  (f : ChainMap A B) (a₁ : A₁ →ₗ[F] A₀)

abbrev QubitSpace (A₂ B₂ A₁ E : Type*) := A₂ × B₂ × A₁ × E
abbrev UpperSpace (A₃ B₃ A₂ E : Type*) := A₃ × B₃ × A₂ × E
abbrev LowerSpace (A₁ B₁ A₀ : Type*) := A₁ × B₁ × A₀

private theorem twice_zero {V : Type*} [AddCommGroup V] [Module F V] (v : V) :
    v+v=0 := by rw [← two_smul F,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_smul]

private theorem cancel_middle {V : Type*} [AddCommGroup V] [Module F V] (x y z : V) :
    x+y+(z+y)=x+z := by
  calc
    _ = (x+z)+(y+y) := by abel
    _ = _ := by rw [(twice_zero (F:=F)),add_zero]

/-- The two-sided cylinder boundary from degree three. The last
component is the degree-three to degree-two identity disk. -/
def up : UpperSpace A₃ B₃ A₂ E →ₗ[F] QubitSpace A₂ B₂ A₁ E :=
  let a := fst F A₃ (B₃ × A₂ × E)
  let b := (fst F B₃ (A₂ × E)).comp (snd F A₃ _)
  let t := (fst F A₂ E).comp ((snd F B₃ _).comp (snd F A₃ _))
  let e := (snd F A₂ E).comp ((snd F B₃ _).comp (snd F A₃ _))
  (A.up.comp a+t).prod ((B.up.comp b+f.mid.comp t).prod ((A.down.comp t).prod e))

/-- The disk has zero boundary out of degree two. -/
def down : QubitSpace A₂ B₂ A₁ E →ₗ[F] LowerSpace A₁ B₁ A₀ :=
  let a := fst F A₂ (B₂ × A₁ × E)
  let b := (fst F B₂ (A₁ × E)).comp (snd F A₂ _)
  let t := (fst F A₁ E).comp ((snd F B₂ _).comp (snd F A₂ _))
  (A.down.comp a+t).prod ((B.down.comp b+f.minus.comp t).prod (a₁.comp t))

omit [CharP F 2] in
theorem up_apply (a : A₃) (b : B₃) (t : A₂) (e : E) :
    up f (a,b,t,e)=(A.up a+t,B.up b+f.mid t,A.down t,e) := rfl

omit [CharP F 2] in
theorem down_apply (a : A₂) (b : B₂) (t : A₁) (e : E) :
    down f a₁ (a,b,t,e)=(A.down a+t,B.down b+f.minus t,a₁ t) := rfl

theorem square (sq : a₁.comp A.down=0) :
    (down f a₁).comp (up (E:=E) f)=0 := by
  apply LinearMap.ext
  rintro ⟨a,b,t,e⟩
  have ha : A.down (A.up a)=0 := DFunLike.congr_fun A.square a
  have hb : B.down (B.up b)=0 := DFunLike.congr_fun B.square b
  have hc : B.down (f.mid t)=f.minus (A.down t) := DFunLike.congr_fun f.lower_comm t
  have hd : a₁ (A.down t)=0 := DFunLike.congr_fun sq t
  change (A.down (A.up a+t)+A.down t,
    B.down (B.up b+f.mid t)+f.minus (A.down t),a₁ (A.down t))=(0,0,0)
  simp only [map_add,ha,hb,hc,hd,zero_add,(twice_zero (F:=F))]

def window (sq : a₁.comp A.down=0) :
    Window F (UpperSpace A₃ B₃ A₂ E) (QubitSpace A₂ B₂ A₁ E) (LowerSpace A₁ B₁ A₀) :=
  ⟨up f,down f a₁,square f a₁ sq⟩

private def toBPlus : UpperSpace A₃ B₃ A₂ E →ₗ[F] B₃ :=
  (fst F B₃ (A₂ × E)).comp (snd F A₃ _) + f.plus.comp (fst F A₃ _)

def toBMid : QubitSpace A₂ B₂ A₁ E →ₗ[F] B₂ :=
  (fst F B₂ (A₁ × E)).comp (snd F A₂ _) + f.mid.comp (fst F A₂ _)

private def toBMinus : LowerSpace A₁ B₁ A₀ →ₗ[F] B₁ :=
  (fst F B₁ A₀).comp (snd F A₁ _) + f.minus.comp (fst F A₁ _)

def projectB (sq : a₁.comp A.down=0) : ChainMap (window (E:=E) f a₁ sq) B where
  plus := toBPlus f
  mid := toBMid f
  minus := toBMinus f
  upper_comm := by
    apply LinearMap.ext
    rintro ⟨a,b,t,e⟩
    have c : B.up (f.plus a)=f.mid (A.up a) := DFunLike.congr_fun f.upper_comm a
    change B.up (b+f.plus a)=(B.up b+f.mid t)+f.mid (A.up a+t)
    simp only [map_add,c]
    rw [(cancel_middle (F:=F))]
  lower_comm := by
    apply LinearMap.ext
    rintro ⟨a,b,t,e⟩
    have c : B.down (f.mid a)=f.minus (A.down a) := DFunLike.congr_fun f.lower_comm a
    change B.down (b+f.mid a)=(B.down b+f.minus t)+f.minus (A.down a+t)
    simp only [map_add,c]
    rw [(cancel_middle (F:=F))]

def includeB (sq : a₁.comp A.down=0) : ChainMap B (window (E:=E) f a₁ sq) where
  plus := (0 : B₃ →ₗ[F] A₃).prod ((id : B₃ →ₗ[F] B₃).prod 0)
  mid := (0 : B₂ →ₗ[F] A₂).prod ((id : B₂ →ₗ[F] B₂).prod 0)
  minus := (0 : B₁ →ₗ[F] A₁).prod ((id : B₁ →ₗ[F] B₁).prod 0)
  upper_comm := by
    apply LinearMap.ext
    intro b
    change (A.up 0+0,B.up b+f.mid 0,A.down 0,(0:E))=(0,B.up b,0,0)
    simp
  lower_comm := by
    apply LinearMap.ext
    intro b
    change (A.down 0+0,B.down b+f.minus 0,a₁ 0)=(0,B.down b,0)
    simp

/-- The retraction is explicit on the disk as well as the two
cylinder coordinates, so it computes the quotient of the actual maps. -/
def homologyToB (sq : a₁.comp A.down=0) :
    Homology (window (E:=E) f a₁ sq) ≃ₗ[F] Homology B := by
  let H : QubitSpace A₂ B₂ A₁ E →ₗ[F] UpperSpace A₃ B₃ A₂ E :=
    (0 : _ →ₗ[F] A₃).prod ((0 : _ →ₗ[F] B₃).prod
      ((fst F A₂ _).prod ((snd F A₁ E).comp ((snd F B₂ _).comp (snd F A₂ _)))))
  let L : LowerSpace A₁ B₁ A₀ →ₗ[F] QubitSpace A₂ B₂ A₁ E :=
    (0 : _ →ₗ[F] A₂).prod ((0 : _ →ₗ[F] B₂).prod ((fst F A₁ _).prod 0))
  refine homologyEquiv _ _ (projectB f a₁ sq) (includeB f a₁ sq) H L 0 0 ?_ ?_
  · apply LinearMap.ext
    rintro ⟨a,b,t,e⟩
    change (A.up 0+a,B.up 0+f.mid a,A.down a,e)+(0,0,A.down a+t,0)
      =(a,b,t,e)+(0,b+f.mid a,0,0)
    simp only [map_zero,zero_add,Prod.mk_add_mk,add_zero,← add_assoc,(twice_zero (F:=F))]
  · apply LinearMap.ext
    intro b
    simp [projectB,includeB,toBMid,(twice_zero (F:=F))]

/-- The downward readout of S13.6 is the actual degree-two boundary
in the B splitting, with its zero component suppressed. -/
def downwardReadout : QubitSpace A₂ B₂ A₁ E →ₗ[F] B₁ × A₁ :=
  (B.down.comp (toBMid f)).prod ((A.down.comp (fst F A₂ _))+
    (fst F A₁ E).comp ((snd F B₂ _).comp (snd F A₂ _)))

theorem downward_split (sq : a₁.comp A.down=0) (a : A₂) (b : B₂) (t : A₁) (e : E) :
    let y := down f a₁ (a,b,t,e)
    (toBMinus f y,y.1,y.2.2+a₁ y.1) =
      ((downwardReadout f (a,b,t,e)).1,(downwardReadout f (a,b,t,e)).2,0) := by
  intro y
  change (B.down b+f.minus t+f.minus (A.down a+t),A.down a+t,
    a₁ t+a₁ (A.down a+t))=(B.down (b+f.mid a),A.down a+t,0)
  have hc : B.down (f.mid a)=f.minus (A.down a) := DFunLike.congr_fun f.lower_comm a
  have hs : a₁ (A.down a)=0 := DFunLike.congr_fun sq a
  simp only [map_add,hc,hs,zero_add,(twice_zero (F:=F)),(cancel_middle (F:=F))]

theorem downward_kernel (sq : a₁.comp A.down=0) (v : QubitSpace A₂ B₂ A₁ E) :
    downwardReadout f v=0 ↔ down f a₁ v=0 := by
  obtain ⟨a,b,t,e⟩ := v
  have h := downward_split f a₁ sq a b t e
  dsimp only at h
  constructor
  · intro z
    rw [z] at h
    have a0 : (down f a₁ (a,b,t,e)).1=0 := congrArg (fun x : B₁ × A₁ × A₀ => x.2.1) h
    have b0 := congrArg Prod.fst h
    change (down f a₁ (a,b,t,e)).2.1+f.minus (down f a₁ (a,b,t,e)).1=0 at b0
    rw [a0,map_zero,add_zero] at b0
    have c0 := congrArg (fun x : B₁ × A₁ × A₀ => x.2.2) h
    change (down f a₁ (a,b,t,e)).2.2+a₁ (down f a₁ (a,b,t,e)).1=0 at c0
    rw [a0,map_zero,add_zero] at c0
    exact Prod.ext a0 (Prod.ext b0 c0)
  · intro z
    rw [z] at h
    have r₁ := congrArg Prod.fst h
    have r₂ := congrArg (fun x : B₁ × A₁ × A₀ => x.2.1) h
    change (0:B₁)+f.minus 0=(downwardReadout f (a,b,t,e)).1 at r₁
    rw [map_zero,add_zero] at r₁
    exact Prod.ext r₁.symm r₂.symm

section Shear

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z]

/-- The A-side cylinder coordinates retain both cone coordinates and
the disk. The shear is its own inverse in the displayed ordering. -/
def aShear (g : Y →ₗ[F] X) (h : Z →ₗ[F] X) : (X × Y × Z × E) ≃ₗ[F] (X × Y × Z × E) := by
  let k : (X × Y × Z × E) →ₗ[F] X :=
    fst F X _ + g.comp ((fst F Y _).comp (snd F X _)) +
      h.comp ((fst F Z E).comp ((snd F Y _).comp (snd F X _)))
  let T := k.prod (snd F X _)
  have invol : Function.Involutive T := by
    rintro ⟨a,b,t,e⟩
    change (a+g b+h t+g b+h t,b,t,e)=(a,b,t,e)
    have eq : a+g b+h t+g b+h t=a+((g b+g b)+(h t+h t)) := by abel
    rw [eq,(twice_zero (F:=F)),(twice_zero (F:=F)),add_zero,add_zero]
  exact LinearEquiv.ofLinear T T (LinearMap.ext invol) (LinearMap.ext invol)

theorem aShear_apply (g : Y →ₗ[F] X) (h : Z →ₗ[F] X) (a : X) (b : Y) (t : Z) (e : E) :
    aShear g h (a,b,t,e)=(a+g b+h t,b,t,e) := rfl

end Shear

/-- The S13.3 A-coordinates split the degree-three boundary into
the A differential, the cone differential, and the disk identity. -/
theorem upward_split (g : ChainMap B A) (h₃ : A₂ →ₗ[F] A₃) (h₂ : A₁ →ₗ[F] A₂)
    (hh : A.up.comp h₃+h₂.comp A.down=LinearMap.id+g.mid.comp f.mid)
    (a : A₃) (b : B₃) (t : A₂) (e : E) :
    aShear g.mid h₂ (up f (a,b,t,e)) =
      (A.up (a+g.plus b+h₃ t),B.up b+f.mid t,A.down t,e) := by
  rw [up_apply,aShear_apply]
  have gc : A.up (g.plus b)=g.mid (B.up b) := DFunLike.congr_fun g.upper_comm b
  have hc : A.up (h₃ t)+h₂ (A.down t)=t+g.mid (f.mid t) := DFunLike.congr_fun hh t
  have h : t+g.mid (f.mid t)+h₂ (A.down t)=A.up (h₃ t) := by
    rw [← hc,add_assoc,(twice_zero (F:=F)),add_zero]
  refine congrArg (fun x => (x,B.up b+f.mid t,A.down t,e)) ?_
  simp only [map_add,gc]
  rw [show A.up a+t+(g.mid (B.up b)+g.mid (f.mid t))+h₂ (A.down t)=
    A.up a+g.mid (B.up b)+(t+g.mid (f.mid t)+h₂ (A.down t)) by abel,h]

end
end MemoryProofs.CSSPhysicalCylinder

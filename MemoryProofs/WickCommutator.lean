import MemoryProofs.WickLists
namespace MemoryProofs.WickCommutator
open MemoryProofs.WickLists
noncomputable section
variable {A : Type*}
theorem select_add (w : List A) (f g : A → List A → ℂ) :
    select (fun i q => f i q+g i q) w=select f w+select g w := by
  induction w generalizing f g with
  | nil => simp [select]
  | cons i w ih => simp only [select,ih]; ring
theorem select_sub (w : List A) (f g : A → List A → ℂ) :
    select (fun i q => f i q-g i q) w=select f w-select g w := by
  induction w generalizing f g with
  | nil => simp [select]
  | cons i w ih => simp only [select,ih]; ring
theorem select_mul (w : List A) (c : ℂ) (f : A → List A → ℂ) :
    select (fun i q => c*f i q) w=c*select f w := by
  induction w generalizing f with
  | nil => simp [select]
  | cons i w ih => simp only [select,ih]; ring

theorem select_append (p s : List A) (f : A → List A → ℂ) :
    select f (p++s)=select (fun i q => f i (q++s)) p+select (fun i q => f i (p++q)) s := by
  induction p generalizing f with
  | nil => simp [select]
  | cons x p ih => simp only [List.cons_append,select,ih,add_assoc]

/-- Commuting the two choices of distinct contraction positions preserves
the multiplicity of coincident field labels. -/
theorem exchange (w : List A) (f : A → A → List A → ℂ) :
    select (fun a u => select (fun b v => f a b v) u) w=
      select (fun a u => select (fun b v => f b a v) u) w := by
  induction w generalizing f with
  | nil => rfl
  | cons x w ih =>
    simp only [select,select_add]
    rw [ih (fun a b v => f a b (x::v))]; ring

variable (C : A → A → ℂ)
theorem head (a b : A) (w : List A) :
    eval C (a::b::w)-eval C (b::a::w)=(C a b-C b a)*eval C w := by
  have flip (a b : A) : select (fun j u => C a j*eval C (b::u)) w=
      select (fun j u => select (fun i v => C a j*(C b i*eval C v)) u) w := by
    apply select_congr; intro j u _
    rw [eval_cons,select_mul]
  rw [eval_cons C a (b::w),eval_cons C b (a::w),select,select,flip,flip,
    exchange w (fun j i v => C a j*(C b i*eval C v))]
  have e (j i : A) (v : List A) : C a i*(C b j*eval C v)=C b j*(C a i*eval C v) := by ring
  simp_rw [e]; ring

private theorem expand (x a b : A) (p s : List A) :
    eval C ((x::p)++a::b::s)=select (fun i q => C x i*eval C (q++a::b::s)) p+
      (C x a*eval C (p++b::s)+(C x b*eval C (p++a::s)+select (fun i q => C x i*eval C (p++a::b::q)) s)) := by
  rw [List.cons_append,eval_cons,select_append,select,select]

theorem adjacent (a b : A) (p s : List A) :
    eval C (p++a::b::s)-eval C (p++b::a::s)=(C a b-C b a)*eval C (p++s) := by
  cases p with
  | nil => exact head C a b s
  | cons x p =>
    let d := C a b-C b a
    have move (w : List A) (f g h : A → List A → ℂ)
        (eq : ∀ i q, q.length+1=w.length → f i q-g i q=d*h i q) :
        select f w-select g w=d*select h w := by
      rw [← select_sub,← select_mul]; exact select_congr w _ _ eq
    have hp := move p (fun i q => C x i*eval C (q++a::b::s)) (fun i q => C x i*eval C (q++b::a::s))
      (fun i q => C x i*eval C (q++s)) (fun i q hq => by
        rw [← mul_sub,adjacent a b q s]; dsimp only [d]; ring)
    have hs := move s (fun i q => C x i*eval C (p++a::b::q)) (fun i q => C x i*eval C (p++b::a::q))
      (fun i q => C x i*eval C (p++q)) (fun i q _ => by
        rw [← mul_sub,adjacent a b p q]; dsimp only [d]; ring)
    rw [expand,expand,List.cons_append,eval_cons,select_append]
    change _=d*_
    linear_combination hp+hs
termination_by p.length
decreasing_by all_goals (simp_all <;> omega)

end
end MemoryProofs.WickCommutator

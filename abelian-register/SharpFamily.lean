import SlopeSpan
import SlopeLocal
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]


structure Row (G : Type) [Group G] where
  n : Nat
  long : 3≤n
  p : Nat → G
  start : p 0=0
  distinct : ∀ i j, i<j → j≤n → p i≠p j

variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}

def Row.set (a : Row G) (x : G) :=
  x=0 ∨ ∃ i j, i<j ∧ j≤a.n ∧ a.p j=x+a.p i

theorem base (a : Row G) : a.set 0 := .inl rfl

theorem pref (a : Row G) {i : Nat} (h : i≤a.n) : a.set (a.p i) := by
  rcases Nat.eq_zero_or_pos i with rfl|u
  · rw [a.start]; exact base _
  exact .inr ⟨0,i,u,h,by rw [a.start,rightZero]⟩

theorem rowSize (a : Row G) : a.n+1≤card a.set :=
  Nat.le_trans (imageLower a.p (a.n+1) (fun i j h g => a.distinct i j h (by omega)))
    (mono (by rintro _ ⟨i,h,rfl⟩; exact pref _ (by omega)))

def apart (A B : G → Prop) := ∀ x y, A x → B y → x+y=0 → x=0 ∧ y=0

theorem apart.symm (h : apart A B) : apart B A :=
  fun x y hx hy z => (h y x hy hx ((add_comm _ _).trans z)).symm

theorem apart.sub (h : apart A B) (s : ∀ x, C x → B x) : apart A C :=
  fun _ _ hx hy => h _ _ hx (s _ hy)

def reach : List (Row G) → G → Prop
  | [],x => x=0
  | a::l,x => plus a.set (reach l) x

def safe : List (Row G) → Prop
  | [] => True
  | a::l => safe l ∧ apart a.set (reach l)

def mass (l : List (Row G)) := (l.map Row.n).sum
@[simp] theorem massNil : mass ([] : List (Row G))=0 := rfl
@[simp] theorem massCons : mass (a::l)=a.n+mass l := rfl
@[simp] theorem massAppend : mass (l++r)=mass l+mass r := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.cons_append,massCons,massCons,ih,Nat.add_assoc]
theorem massPerm (p : l.Perm r) : mass l=mass r := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [massCons,massCons,ih]
  | swap a b l => simp only [massCons]; omega
  | trans _ _ h k => exact h.trans k

theorem massFloor (l : List (Row G)) : 3*l.length≤mass l := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons,massCons]; have := a.long; omega

theorem member (l : List (Row G)) : reach l 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ⟨0,0,base a,ih,zero_add _⟩

theorem one (a : Row G) : reach [a]=a.set := by
  funext x
  apply propext
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    change v=0 at hv
    rwa [hv,rightZero]
  intro h
  exact ⟨_,0,h,rfl,rightZero _⟩

theorem addReach (l r : List (Row G)) : reach (l++r)=plus (reach l) (reach r) := by
  funext x; apply propext
  induction l generalizing x with
  | nil =>
    constructor
    · exact fun h => ⟨0,x,rfl,h,zero_add _⟩
    rintro ⟨u,v,h,g,rfl⟩
    change u=0 at h
    simpa [h,zero_add] using g
  | cons a l ih =>
    constructor
    · rintro ⟨u,v,hu,hv,rfl⟩
      obtain ⟨b,c,hb,hc,rfl⟩ := (ih v).mp hv
      exact ⟨u+b,c,⟨u,b,hu,hb,rfl⟩,hc,add_assoc _ _ _⟩
    rintro ⟨u,v,⟨b,c,hb,hc,rfl⟩,hv,rfl⟩
    exact ⟨b,c+v,hb,(ih _).mpr ⟨c,v,hc,hv,rfl⟩,(add_assoc _ _ _).symm⟩

theorem safeAppend : safe (l++r) ↔ safe l ∧ safe r ∧ apart (reach l) (reach r) := by
  induction l with
  | nil =>
    simp only [List.nil_append,safe, true_and]
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    rintro x y (z : x=0) _ e
    exact ⟨z,by rwa [z,zero_add] at e⟩
  | cons a l ih =>
    simp only [List.cons_append,safe,ih,addReach]
    constructor
    · rintro ⟨⟨hl,hr,ap⟩,s⟩
      refine ⟨⟨hl,s.sub (fun x hx => ⟨x,0,hx,member _,rightZero _⟩)⟩,hr,?_⟩
      rintro _ y ⟨u,v,hu,hv,rfl⟩ hy z
      rw [add_assoc] at z
      obtain ⟨rfl,h⟩ := s _ _ hu ⟨v,y,hv,hy,rfl⟩ z
      obtain ⟨rfl,rfl⟩ := ap _ _ hv hy h
      exact ⟨zero_add _,rfl⟩
    rintro ⟨⟨hl,g⟩,hr,s⟩
    have sub : apart (reach l) (reach r) := (s.symm.sub (fun x hx =>
      ⟨0,x,base _,hx,zero_add _⟩)).symm
    refine ⟨⟨hl,hr,sub⟩,?_⟩
    rintro x _ hx ⟨u,v,hu,hv,rfl⟩ z
    rw [←add_assoc] at z
    obtain ⟨t,rfl⟩ := s _ _ ⟨x,u,hx,hu,rfl⟩ hv z
    obtain ⟨rfl,rfl⟩ := g _ _ hx hu t
    exact ⟨rfl,zero_add _⟩

theorem reachPerm (p : l.Perm r) : reach l=reach r := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [show ∀ a : Row G, ∀ l, reach (a::l)=plus a.set (reach l) from fun _ _ => rfl,ih]
  | swap a b l =>
    funext x; apply propext
    constructor <;> rintro ⟨u,_,hu,⟨v,w,hv,hw,rfl⟩,rfl⟩ <;>
      exact ⟨v,u+w,hv,⟨u,w,hu,hw,rfl⟩,by rw [←add_assoc,add_comm v u,add_assoc]⟩
  | trans _ _ ih ik => exact ih.trans ik

theorem safePerm (p : l.Perm r) (h : safe l) : safe r := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    rw [safe] at h ⊢
    exact ⟨ih h.1,by rw [←reachPerm p]; exact h.2⟩
  | swap a b l =>
    have u := (safeAppend (l:=[b,a]) (r:=l)).mp h
    apply (safeAppend (l:=[a,b])).mpr
    have flip := (safeAppend (l:=[b]) (r:=[a])).mp u.1
    exact ⟨safeAppend.mpr ⟨flip.2.1,flip.1,flip.2.2.symm⟩,u.2.1,
      by rw [←reachPerm (List.Perm.swap a b [])]; exact u.2.2⟩
  | trans _ _ ih ik => exact ik (ih h)

theorem grow (h : safe (l++r)) :
    card (reach l)+card (reach r)≤card (reach (l++r))+1 := by
  rw [addReach]
  exact scherk _ _ (member _) (member _) (safeAppend.mp h).2.2

theorem singleGrow (h : safe (a::l)) :
    card a.set+card (reach l)≤card (reach (a::l))+1 :=
  scherk _ _ (base _) (member _) h.2

theorem minimum (h : safe l) : mass l+1≤card (reach l) := by
  induction l with
  | nil => exact positive (member _)
  | cons a l ih =>
    have := ih h.1
    have := singleGrow h
    have := rowSize a
    rw [massCons]; omega

end WordSum

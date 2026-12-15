import TopMoves
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a b c : Row G} {l r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}


def Uniform (d : G) (l : List (Row G)) := ∀ a∈l, Window d a.f 8
def Supply (d : G) (a : Row G) :=
  (∃ x y, Turn d a 2 0 x y ∧ y+85≤x) ∧ (∃ x y, Turn d a 0 2 x y ∧ y≤x+29)

theorem Ready.supply (h : Ready d l) (m : a∈l) (no : ¬Window d a.f 8) : Supply d a := by
  obtain ⟨_,p⟩ := expose m
  exact ⟨(h.perm p).upTwo,(h.perm p).downTwo no⟩

theorem Ready.few (h : Ready d (l++r)) (no : ¬Uniform d (l++r))
    (all : Uniform d l) : l.length≤1 := by
  match l with
  | [] | [_] => simp
  | a::b::t =>
    apply False.elim
    apply no
    intro c hc
    rcases List.mem_append.mp hc with u|u
    · exact all _ u
    obtain ⟨s,p⟩ := expose u
    have perm : ((a::b::t)++r).Perm (c::((a::b::t)++s)) :=
      (p.append_left _).trans List.perm_middle
    exact noMix (h.perm perm) (all _ (by simp)) (all _ (by simp))

theorem reserve (h : Ready d (r++l)) (no : ¬Uniform d (r++l)) :
    ∃ t s, l.Perm (t++s) ∧ t.length+1≥l.length ∧ ∀ a∈t, Supply d a := by
  obtain ⟨s,t,p,a,b⟩ := cut (fun y : Row G => Window d y.f 8) l
  have perm : (r++l).Perm (s++(t++r)) := by
    rw [←List.append_assoc]
    exact List.perm_append_comm.trans (p.append_right _)
  have lim := (h.perm perm).few (fun u => no (fun v m => u _ (perm.mem_iff.mp m))) a
  have z := p.length_eq
  rw [List.length_append] at z
  exact ⟨t,s,p.trans List.perm_append_comm,by omega,fun v m => h.supply
    (List.mem_append_right _ (p.mem_iff.mpr (List.mem_append_right _ m))) (b _ m)⟩

theorem changeTwo (rows : ∀ a∈t++s, Top d a) (stock : ∀ a∈t, Supply d a) (p q : Nat)
    (room : p+q≤t.length) :
    ∃ x y, Flow d (t++s) (2*p) (2*q) x y ∧
      28*(t++s).length+y+57*p≤x+57*q := by
  induction t generalizing p q with
  | nil =>
    simp at room
    obtain ⟨x,y,f,u⟩ := plainFlow d rows
    have z : p=0 := by omega
    have w : q=0 := by omega
    rw [z,w]
    exact ⟨_,_,f,by omega⟩
  | cons a t ih =>
    have sub (v) (m : v∈t++s) := rows v (List.mem_cons_of_mem _ m)
    have h := ih sub (fun v m => stock v (List.mem_cons_of_mem _ m))
    have supply := stock a (by simp)
    simp only [List.length_cons] at room
    rw [List.cons_append,List.length_cons]
    cases p with
    | succ p =>
      obtain ⟨x,y,r,c⟩ := supply.1
      obtain ⟨u,v,s,z⟩ := h p q (by omega)
      rw [show 2*(p+1)=2+2*p by omega,show 2*q=0+2*q by omega]
      exact ⟨_,_,Flow.cons r s,by omega⟩
    | zero =>
      cases q with
      | zero =>
        obtain ⟨x,y,f,u⟩ := plainFlow d rows
        simp only [List.cons_append,List.length_cons] at f u
        exact ⟨_,_,f,by omega⟩
      | succ q =>
        obtain ⟨x,y,r,c⟩ := supply.2
        obtain ⟨u,v,s,z⟩ := h 0 q (by omega)
        rw [show 2*(q+1)=2+2*q by omega]
        exact ⟨_,_,Flow.cons r s,by omega⟩

theorem balanceMoves (inj : Long d) (rows : ∀ a∈t++s, Top d a)
    (stock : ∀ a∈t, Supply d a) (room : 20≤t.length) (hi : i≤16) (hj : j≤16) :
    ∃ p q x y, Flow d (t++s) p q x y ∧ i+p=j+q ∧
      56*(t++s).length+2*y+57*p≤2*x+57*q+1 := by
  let w := (i+j)%2
  have ar : ∃ p q b : Nat, p+q+b≤20 ∧ b≤1 ∧ i+2*p=j+(b+2*q) := by
    refine ⟨(j+1)/2,(i+(j%2))/2,w,?_⟩
    unfold w; omega
  obtain ⟨p,q,b,u,v,e⟩ := ar
  rcases Nat.eq_zero_or_pos b with rfl|g
  · obtain ⟨x,y,h,r⟩ := changeTwo rows stock p q (by omega)
    exact ⟨_,_,_,_,h,by omega,by omega⟩
  cases t with
  | nil => simp at room
  | cons a t =>
    obtain ⟨x,y,r,z⟩ := (rows a (by simp)).down inj
    obtain ⟨k,m,h,c⟩ := changeTwo (t:=t) (s:=s)
      (fun b u => rows b (List.mem_cons_of_mem _ u))
      (fun b u => stock b (List.mem_cons_of_mem _ u)) p q (by simp at room; omega)
    rw [List.cons_append,List.length_cons]
    exact ⟨_,_,_,_,Flow.cons r h,by omega,by omega⟩

#print axioms balanceMoves

end Slope.Grid

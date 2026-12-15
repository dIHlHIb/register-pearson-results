import SharpMin
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}

theorem unit (f : Free d L) (h : 1≤L) : d≠0 := by
  have := f 1 (by omega) h
  rwa [mulRight,show mul d 0=0 from rfl,zero_add] at this

private theorem link (u : Letters d l L) (f : Free d L) (x : reach l=ray d L)
    (v : Letters e r J) (g : Free e J) (y : reach r=ray e J) (p : 1≤J)
    (ok : apart (ray d L) (ray e J)) (rel : ray d L e) : Straight (l++r) := by
  obtain ⟨k,h,rfl⟩ := rel
  have pos : 0<k := by
    rcases Nat.eq_zero_or_pos k with rfl|pos
    · exact (unit g p rfl).elim
    exact pos
  obtain ⟨w,q⟩ := stride f g ok (by omega)
  exact ⟨_,_,lettersApp u (scale v pos),w,by rw [addReach,x,y,q]⟩

theorem combine (h : safe (l++r)) (s : Straight l) (t : Straight r)
    (pl : 1≤mass l) (pr : 1≤mass r) (bad : ¬Straight (l++r)) :
    2*(mass l+mass r)≤card (reach (l++r)) := by
  obtain ⟨d,L,u,f,x⟩ := s
  obtain ⟨e,J,v,g,y⟩ := t
  obtain ⟨sl,sr,ok⟩ := safeAppend.mp h
  have ml := minimum sl
  have mr := minimum sr
  rw [x,raySize f] at ml
  rw [y,raySize g] at mr
  rw [x,y] at ok
  have a : ¬ray d L e := fun b => bad (link u f x v g y (by omega) ok b)
  have b : ¬ray e J d := fun a => bad (straightPerm List.perm_append_comm
    (link v g y u f x (by omega) ok.symm a))
  rw [addReach,x,y]
  have := strips f g ok (by omega) (by omega) a b
  omega

private theorem same (f : Free d L) (g : Free d J) (x : a.set=ray d L)
    (y : b.set=ray d J) (ok : apart (ray d L) (ray d J))
    (top : L≤a.n+1) (bot : J≤b.n+1) : Straight [a,b] := by
  have m := rowSize a
  have n := rowSize b
  rw [x,raySize f] at m
  rw [y,raySize g] at n
  have := a.long
  have := b.long
  have add : Free d (L+J) ∧ plus (ray d L) (ray d J)=ray d (L+J) := by
    have id : mul d 1=d := rightZero _
    have g' : Free (mul d 1) J := by rwa [id]
    have v := stride f g' (by rwa [id]) (by omega)
    simpa only [id,Nat.mul_one] using v
  have size := congrArg card add.2
  rw [raySize add.1] at size
  obtain ⟨w,c,p,q⟩ := extension (a:=a) g (by rw [x]; exact ok.symm)
    (by rw [x,plusSwap,size]; omega)
  obtain ⟨z,l,h,r⟩ := extension (a:=b) f (by rw [y]; exact ok)
    (by rw [y,size]; omega)
  have first := congrArg card q
  have last := congrArg card r
  rw [x,plusSwap,size,raySize p] at first
  rw [y,size,raySize h] at last
  have ew : w=L := by omega
  have ez : z=J := by omega
  subst w z
  exact ⟨_,_,.cons c (lettersOne l),add.1,by rw [pairSet,x,y,add.2]⟩

private theorem linkedCost (f : Free d L) (g : Free e J) (x : a.set=ray d L)
    (y : b.set=ray e J) (ok : apart (ray d L) (ray e J))
    (top : L≤a.n+1) (bot : J≤b.n+1) (oneOff : a.n+b.n<L+J)
    (bad : ¬Straight [a,b]) (rel : ray d L e) :
    a.n+b.n+5≤card (plus (ray d L) (ray e J)) := by
  have n := rowSize b
  rw [y,raySize g] at n
  have := b.long
  obtain ⟨k,h,rfl⟩ := rel
  by_cases sm : k≤1
  · rcases Nat.eq_zero_or_pos k with rfl|pos
    · exact (unit g (by omega) rfl).elim
    have id : mul d k=d := by rw [show k=1 by omega]; exact rightZero _
    rw [id] at g y ok
    exact (bad (same f g x y ok top bot)).elim
  obtain ⟨u,v⟩ := stride f g ok (by omega)
  rw [v,raySize u]
  have := Nat.mul_le_mul_left J (show 2≤k by omega)
  omega

theorem pairCost (h : safe [a,b]) (s : Directed a.set) (t : Directed b.set)
    (top : card a.set≤a.n+2) (bot : card b.set≤b.n+2)
    (oneOff : a.n+b.n+2<card a.set+card b.set) (bad : ¬Straight [a,b]) :
    a.n+b.n+5≤card (reach [a,b]) := by
  obtain ⟨d,L,f,x⟩ := s
  obtain ⟨e,J,g,y⟩ := t
  have m := rowSize a
  have n := rowSize b
  have ok := pairApart h
  rw [x,raySize f] at m top oneOff
  rw [y,raySize g] at n bot oneOff
  rw [x,y] at ok
  rw [pairSet,x,y]
  have := a.long
  have := b.long
  by_cases c : ray d L e
  · exact linkedCost f g x y ok (by omega) (by omega) (by omega) bad c
  by_cases u : ray e J d
  · rw [plusSwap,Nat.add_comm a.n]
    exact linkedCost g f y x ok.symm (by omega) (by omega) (by omega)
      (fun h => bad (straightPerm (List.Perm.swap a b []) h)) u
  have := strips f g ok (by omega) (by omega) c u
  omega

#print axioms combine
#print axioms pairCost

end WordSum

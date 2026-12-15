import BoostWrap
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}
variable {q : G → Int} {a b Z U z : Int} {t c m d L K : Nat}

def Cash (N : Nat) (w : List (Nat → G)) (x : G) :=
  ∃ y z i j, Send N w y i ∧ Send N w z j ∧ y=x+z

theorem Cash.zero (N : Nat) (w : List (Nat → G)) : Cash N w 0 :=
  ⟨_,_,_,_,zeroSend N w,zeroSend N w,(zero_add _).symm⟩

theorem Cash.neg (h : Cash N w g) : Cash N w (-g) := by
  obtain ⟨y,z,i,j,a,b,e⟩ := h
  exact ⟨_,_,_,_,b,a,by rw [e,←add_assoc,neg_add,zero_add]⟩

theorem Cash.join (h : Cash N w x) (e : Cash N r y) : Cash N (w++r) (x+y) := by
  obtain ⟨_,_,_,_,a,b,v⟩ := h
  obtain ⟨_,_,_,_,a',b',v'⟩ := e
  exact ⟨_,_,_,_,a.join a',b.join b',by rw [v,v',shuffle]⟩

def Safe (N D : Nat) (w : List (Nat → G)) :=
  ∀ y i j, Send N w y i → Send N w y j → i≤j+2*D

theorem Safe.perm (s : Safe N D w) (h : w.Perm l) : Safe N D l :=
  fun _ _ _ p r => s _ _ _ (p.reorder h.symm) (r.reorder h.symm)

def BankOk (N E : Nat) (l r : List (Nat → G)) (q : G → Int) (b : Int) :=
  ∃ u, Correct (alphabet N l) u E q b ∧
    ∀ x, Ball (alphabet N l) (20*u) x → Cash N r x

def expense (N D m r : Nat) : Int := ((2*D+N*m+N*r:Nat):Int)

theorem applyShift (o : Safe N D (l++w++r)) (ok : BankOk N E l r q b)
    (c : Cash N w g) (h : Track (alphabet N l) q g Z) (k : Int) :
    LimitAt N (labels q l) b (k*E+Z) (expense N D w.length r.length) := by
  obtain ⟨u,co,small⟩ := ok
  intro i j p a d
  obtain ⟨x,y,m,n,hx,hy,z,tr⟩ := readPairs p
    (fun f hf x hx => Or.inr ⟨f,hf,x,hx,Or.inl rfl⟩) (letters N l) co.2.2.1
  have j' := tr.join (h.opp (letters N l) co.2.2.1)
  have path := co.2.2.2.2 _ _ k j' (by omega) (by omega)
  have total := c.join (small _ path)
  rw [add_comm g,add_assoc,neg_add,rightZero] at total
  obtain ⟨v,t,h',k',f,s,eq⟩ := total
  have u' := hx.join s
  have v' := hy.join f
  rw [eq,←add_assoc y,add_comm x (-y),←add_assoc,opposite,zero_add] at v'
  rw [List.append_assoc] at o
  have z' := o _ _ _ u' v'
  have lim := f.countBound
  rw [List.length_append,Nat.mul_add] at lim
  unfold expense;omega

theorem shiftWindow (o : Safe N D (l++w++r)) (ok : BankOk N E l r q b)
    (c : Cash N w g) (h : Track (alphabet N l) q g Z) :
    Movable N E (labels q l) b Z (expense N D w.length r.length) := by
  intro k
  have a := applyShift o ok (Cash.zero N w) .nil k
  rw [Int.add_zero] at a
  have odd := ok.choose_spec.1.2.2.1
  exact ⟨a,applyShift o ok c h k,applyShift o ok c.neg (h.opp (letters N l) odd) k⟩
#print axioms shiftWindow
theorem Track.change (e : Track S (fun y => -q y) x z) : Track S q x (-z) := by
  induction e with
  | nil => simp only [Int.neg_zero];exact .nil
  | @cons y z t h _ ih =>
    rw [Int.neg_add]
    change Track S q (y+z) (- -q y+ -t)
    rw [Int.neg_neg];exact .cons h ih

theorem Correct.reverse (e : Correct S u E q b) : Correct S u E (fun y => -q y) b := by
  refine ⟨e.1,by dsimp only;rw [e.2.1,Int.neg_zero],?_,?_,?_⟩
  · intro x hx;dsimp only;rw [e.2.2.1 x hx]
  · intro x hx;have := e.2.2.2.1 x hx;dsimp only;omega
  intro x z k p a b'
  exact e.2.2.2.2 _ _ (-k) p.change (by rw [Int.neg_mul k];omega) (by rw [Int.neg_mul k];omega)

theorem openBank (e : Ready N E l r) :
    ∃ q b, BankOk N E l r q b ∧ 0≤direction N (labels q l) := by
  obtain ⟨_,q,b,u,h,g⟩ := e
  have c (x) (h : Ball (alphabet N l) (20*u) x) : Cash N r x := by
    obtain ⟨y,⟨a,p⟩,⟨d,w⟩⟩ := g x h
    exact ⟨_,_,_,_,w,p,rfl⟩
  by_cases v : 0≤direction N (labels q l)
  · exact ⟨q,b,⟨u,h,c⟩,v⟩
  refine ⟨_,_,⟨u,h.reverse,c⟩,?_⟩
  have eq : labels (fun x => -q x) l=flipRows (labels q l) := by
    simp [labels,flipRows,Function.comp_def]
  rw [eq,flipDirection];omega
#print axioms openBank
end RegisterLimit

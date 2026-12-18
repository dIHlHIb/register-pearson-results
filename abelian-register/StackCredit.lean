import TopFill
import HalfCells
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


theorem Stack.mid (p : Stack s b) (l : 0≤d) (u : d≤2*(s.length:Int)) :
    Bid s d b (51*(s.length:Int)+50*d) := by
  induction p generalizing d with
  | nil =>
    simp at u;rw [show d=0 by omega];exact Bid.nil
  | @cons f b s c a q ih =>
    rw [List.length_cons] at u
    by_cases m : d=0
    · rw [m];exact ((Stack.cons a q).base).down (by omega)
    by_cases j : d=1
    · rw [j];exact (a.one.add q.base).down (by rw [List.length_cons];omega)
    have t := a.two.add (ih (d:=d-2) (by omega) (by omega))
    rw [show 2+(d-2)=d by omega] at t
    exact t.down (by rw [List.length_cons];omega)

def credit (d : Int) :=
  if d≤0 then 52*d else if d≤128 then 51*d-d%2 else
    if d≤256 then 50*d else 38*d-165

theorem Stack.creditBid (p : Stack s b) (l : 128≤s.length) (a : -512≤d) (v : d≤512) :
    Bid s d b (51*(s.length:Int)+credit d) := by
  unfold credit;split
  · have := p.negative (d:=-d) (by omega) (by omega)
    rw [Int.neg_neg] at this
    exact this.down (by omega)
  split
  · exact (p.positive (d:=d) (by omega) (by omega)).down (by omega)
  split
  · exact p.mid (by omega) (by omega)
  exact (p.long (d:=d) (by omega) (by omega)).down (by omega)

theorem unblank (p : Run (s.map blank) x d b) : ∃ c, Run s x d c := by
  induction s generalizing x d b with
  | nil => cases p;exact ⟨_,.nil⟩
  | cons f s ih =>
    rw [List.map_cons] at p
    cases p with
    | cons i l t =>
      obtain ⟨c,e⟩ := ih t
      exact ⟨_,.cons i l e⟩

theorem Bid.unblanked (p : Bid (s.map blank) d b x) : ∃ c, Bid s d c x := by
  obtain ⟨_,_,_,_,_,_,u,v,m,_,y⟩ := p
  obtain ⟨_,U⟩ := unblank u
  obtain ⟨_,V⟩ := unblank v
  exact ⟨_,_,_,_,_,_,_,U,V,m,rfl,y⟩

theorem Mixed.creditBid (p : Mixed s) (l : -512≤d) (v : d≤512) :
    Both s d (51*136-2+credit d) := by
  obtain ⟨t,u,rfl,_,n,m,o,_⟩ := p
  have b := stackBlank (s:=u) (fun f h => o f (List.mem_append.mpr (.inr h)))
  obtain ⟨c,a⟩ := (b.creditBid (d:=d) (by simp [n]) l v).unblanked
  change Both t 0 151 at m
  have k := m.add a
  rw [Int.zero_add,List.length_map,n] at k
  exact fun c => (k c).down (by omega)

theorem clash (h : Better (s++t)) (p : Bid s d b x) (q : Bid t a b y)
    (l : (d+a)%1024=0) : x+y≤13053 := by
  obtain ⟨u,v,z,w,i,j,r,m,e,b',k⟩ := p.add q
  have eq : i=j := by rw [Bool.xor_self] at b';revert b';cases i <;> cases j <;> decide
  subst j
  obtain ⟨dec,ok⟩ := h.fit
  change Weighted.Band (s++t) dec 13053 at ok
  have := ok _ _ _ r
  have g := ok _ _ _ m
  rw [show w%1024=z%1024 by omega] at g
  omega

theorem Move.bid (p : Move s x d) : Bid s d false x := by
  obtain ⟨u,v,z,w,b,k,r,m,e,q⟩ := p
  exact ⟨_,_,_,_,_,_,r,m,by omega,Bool.xor_self _,by omega⟩


#print axioms Mixed.creditBid
end RegisterLimit.Readout

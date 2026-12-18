import StackCredit
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


variable {K M : Int}
structure Rule (s : List Row) (K M : Int) : Prop where
  cost : K≤6525
  width : 481≤M ∧ M≤511
  test : ∀ v d, Move s v d → -512≤d → d≤512 → v+credit (-d)≤K
  edge : ∀ v d, Move s v d → M<d → d≤512 → v≤0

theorem Move.shift (p : Move s x d) : Move s x (d-1024) := by
  obtain ⟨u,v,z,w,b,k,r,m,e,q⟩ := p
  exact ⟨_,_,_,_,_,k+1,r,m,e,by omega⟩

theorem Stack.rule (h : Better (s++t)) (l : s.length=128) (p : Stack s false) :
    Rule t 6525 511 := by
  have u (v d) (q : Move t v d) (a : -512≤d) (b : d≤512) : v+credit (-d)≤6525 := by
    have := clash h (p.creditBid (d:=-d) (by omega) (by omega) (by omega)) q.bid (by omega)
    omega
  refine ⟨by decide,by decide,u,?_⟩
  intro v d q a b
  rw [show d=512 by omega] at q
  have := u _ _ q.shift (by decide) (by decide)
  unfold credit at this
  split at this <;> first | omega | (split at this <;> first | omega | (split at this <;> omega))

theorem Mixed.rule (h : Better (s++t)) (p : Mixed s) : Rule (t.map blank) 6119 481 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro v d q a b
    obtain ⟨c,y⟩ := q.bid.unblanked
    have := clash h (p.creditBid (d:=-d) (by omega) (by omega) c) y (by omega)
    omega
  intro v d q a b
  obtain ⟨c,y⟩ := q.bid.unblanked
  obtain ⟨x,r,rfl,n,m,_,o,e⟩ := p
  have := clash h (topRoom (by rw [List.length_append,n,m]) o e
    (d:=1024-d) (by omega) (by omega) c) y (by omega)
  omega

theorem Rule.sub (p : Rule t K M) (h : Inc s t) : Rule s K M :=
  ⟨p.cost,p.width,fun _ _ o => p.test _ _ (h.move o),fun _ _ o => p.edge _ _ (h.move o)⟩

theorem Rule.left (p : Rule (s++t) K M) : Rule s K M := by
  have m {d v} (q : Move s v d) : Move (s++t) v d := by
    have := q.plus (Move.nothing t);rwa [Int.add_zero,Int.add_zero] at this
  exact ⟨p.cost,p.width,fun _ _ o => p.test _ _ (m o),fun _ _ o => p.edge _ _ (m o)⟩

theorem Rule.tail (p : Rule (f::t) K M) : Rule t K M :=
  ⟨p.cost,p.width,fun _ _ o => p.test _ _ (o.left f),fun _ _ o => p.edge _ _ (o.left f)⟩

theorem Rule.one (p : Rule (f::t) K M) : Rule [f] K M :=
  Rule.left (s:=[f]) (t:=t) p

theorem Rule.bound (p : Rule s K M) (m : Move s x d) (l : -512≤d) (u : d≤512) :
    x+credit (-d)≤K ∧ -x+credit d≤K := by
  have := p.test _ _ m.flip (by omega) (by omega)
  rw [Int.neg_neg] at this
  exact ⟨p.test _ _ m l u,this⟩

theorem creditShort (h : 0≤d) (v : d≤512) (c : credit d≤7035) : d≤140 := by
  unfold credit at c
  split at c <;> first | omega | (split at c <;> first | omega | (split at c <;> omega))

theorem Rule.near (p : Rule s K M) (m : Move s x d) (l : -510≤x) (u : x≤510) :
    -140≤center10 d ∧ center10 d≤140 := by
  have v : Move s x (center10 d) := by
    obtain ⟨a,b,z,w,e,k,r,t,o,q⟩ := m
    exact ⟨_,_,_,_,_,k+(d+512)/1024,r,t,o,by unfold center10;omega⟩
  have r := p.cost
  have a : -512≤center10 d ∧ center10 d≤512 := by unfold center10;omega
  have b := p.bound v a.1 a.2
  by_cases e : 0≤center10 d
  · exact ⟨by omega,creditShort e a.2 (by omega)⟩
  have := creditShort (d:=-center10 d) (by omega) (by omega) (by omega)
  omega


#print axioms Rule.near
end RegisterLimit.Readout

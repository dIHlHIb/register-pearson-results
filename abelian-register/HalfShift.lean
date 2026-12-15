import HalfPair
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {v d e u M : Int}
variable {g : Row} {i j a k : Nat}

def SmallStep (s : List Row) (v d : Int) :=
  Move s v d ∧ -510≤v ∧ v≤510 ∧ -137≤d ∧ d≤137

theorem singleChange (p : Safe [f]) (hi : i≤255) (hj : j≤255) (e : f.bit i=f.bit j) :
    SmallStep [f] ((i:Int)-j) ((halve f).m i-(halve f).m j) := by
  rw [sameLift p hi hj e]
  have q := Run.cons (f:=f) i hi .nil
  rw [e] at q
  have h := singles p hi hj e
  exact ⟨⟨_,_,_,_,_,(f.m i-f.m j+512)/1024,q,.cons j hj .nil,by omega,by omega⟩,
    by omega,by omega,h.1,h.2⟩

theorem dualCenter (h : Close (d+v)) (a : -137≤center d ∧ center d≤137)
    (b : -137≤center v ∧ center v≤137) :
    center d+center v=(d+v+512)%1024-512 := by
  unfold Close at h;unfold center at *;omega

theorem twinChange (p : Safe [f,g]) (hi : i≤255) (hj : j≤255) (ha : a≤255) (hk : k≤255)
    (e : f.bit i≠f.bit j) (b : g.bit a≠g.bit k) :
    SmallStep [f,g] (((i:Int)-j)+((a:Int)-k))
      (((halve f).m i-(halve f).m j)+((halve g).m a-(halve g).m k)) := by
  have l := Run.cons (f:=f) i hi (Run.cons (f:=g) a ha .nil)
  have eq : xor (f.bit i) (xor (g.bit a) false)=xor (f.bit j) (xor (g.bit k) false) := by
    revert e b
    cases f.bit i <;> cases f.bit j <;> cases g.bit a <;> cases g.bit k <;> decide
  rw [eq] at l
  obtain ⟨h,r⟩ := boundsLift p.one (paired p) ha hk b hi hj
  obtain ⟨j',s⟩ := boundsLift p.tail (paired p).symm hi hj e ha hk
  have y := paired p i j a k hi hj ha hk e b
  rw [h,j',dualCenter y r s]
  exact ⟨⟨_,_,_,_,_,(f.m i-f.m j+(g.m a-g.m k)+512)/1024,l,.cons j hj (.cons k hk .nil),
    by omega,by omega⟩,by omega,by omega,y.1,y.2⟩

def Checked (s : List Row) (v d : Int) :=
  Move s v d ∧ -511≤d ∧ d≤511 ∧ net v d≤6524 ∧ net (-v) (-d)≤6524

theorem crossBound (p : Safe s) (m : Move s v d)
    (h : -648≤d ∧ d≤648) (l : -14800≤v-51*d ∧ v-51*d≤14800) : d≤511 := by
  by_cases e : d≤511
  · exact e
  obtain ⟨x,y,z,w,b,k,L,R,q,r⟩ := m
  have := p v (d-1024) ⟨x,y,z,w,b,k+1,L,R,q,by omega⟩ (by omega) (by omega)
  omega

theorem extend (p : Safe (s++t)) (h : SmallStep s v d) (l : Checked t u e) :
    Checked (s++t) (v+u) (d+e) := by
  obtain ⟨m,a,b,c,r⟩ := h
  obtain ⟨n,g,i,j,k⟩ := l
  unfold net at j k
  have q := m.plus n
  have fwd := crossBound p q (by omega) (by omega)
  have rev := crossBound p q.flip (by omega) (by omega)
  have := p _ _ q (by omega) (by omega)
  have := p _ _ q.flip (by omega) (by omega)
  exact ⟨q,by omega,fwd,by unfold net;omega,by unfold net;omega⟩
#print axioms twinChange
#print axioms extend
end RegisterLimit.Readout

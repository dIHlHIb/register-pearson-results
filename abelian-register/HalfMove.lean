import ReadBulk
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

abbrev Tail128 := List.replicate 128 short
def Move (s : List Row) (v d : Int) :=
  ∃ x y z w b k, Run s x z b ∧ Run s y w b ∧ x-y=v ∧ z-w=d+1024*k
def Safe (s : List Row) :=
  ∀ v d, Move s v d → -512≤d → d≤512 → v-51*d≤6524+(max 0 d+3)/4

theorem bulkSafe {d : Decoder} (cover : Cover t 128) (ok : Fits (s++t) d D) (small : D≤6526) : Safe s := by
  rintro v h ⟨x,y,z,w,b,k,l,r,rfl,e⟩ lo hi
  let a := 512-max 0 h
  have u : 0≤a ∧ a≤512 ∧ 0≤a+h ∧ a+h≤512 := by unfold a;omega
  obtain ⟨Z,B,c⟩ := cover
  obtain ⟨_,X,_,L,_,p,_,f⟩ := c a u.1 u.2.1
  obtain ⟨Y,_,K,_,q,_,g,_⟩ := c (a+h) u.2.2.1 u.2.2.2
  have m := ok _ _ _ (join l p)
  have n := ok _ _ _ (join r q)
  have eq : (z+(Z+a+1024*L))%1024=(w+(Z+(a+h)+1024*K))%1024 := by
    rw [show z+(Z+a+1024*L)=w+(Z+(a+h)+1024*K)+1024*(L-K+k) by omega,
      Int.add_emod,Int.mul_emod_right,Int.add_zero,Int.emod_emod]
  rw [eq] at m
  unfold a at *;omega

variable {v d e u : Int}
theorem Move.flip (p : Move s v d) : Move s (-v) (-d) := by
  obtain ⟨x,y,z,w,b,k,l,r,a,t⟩ := p
  exact ⟨y,x,w,z,b,-k,r,l,by omega,by omega⟩

theorem Move.left (p : Move t v d) (f : Row) : Move (f::t) v d := by
  obtain ⟨x,y,z,w,b,k,l,r,a,h⟩ := p
  exact ⟨_,_,_,_,_,k,.cons 0 (by decide) l,.cons 0 (by decide) r,by omega,by omega⟩

theorem Safe.tail (p : Safe (f::t)) : Safe t :=
  fun _ _ m => p _ _ (m.left f)

theorem Move.joinRow (p : Move t v d) (q : Move [f] u e) : Move (f::t) (u+v) (e+d) := by
  obtain ⟨x,y,z,w,b,k,l,r,a,h⟩ := p
  obtain ⟨X,Y,Z,W,B,K,L,R,A,H⟩ := q
  exact ⟨_,_,_,_,_,K+k,join L l,join R r,by omega,by omega⟩

theorem Move.nothing (t : List Row) : Move t 0 0 := by
  obtain ⟨z,b,q⟩ := uniform t 0 (by decide)
  exact ⟨_,_,_,_,_,0,q,q,by omega,by omega⟩

theorem Safe.one (p : Safe (f::t)) : Safe [f] := by
  intro v d q
  have a := (Move.nothing t).joinRow q
  rw [Int.add_zero,Int.add_zero] at a
  exact p _ _ a

def net (v d : Int) := v-51*d-(max 0 d+3)/4

theorem netAdd (v d u e : Int) : net v d + net u e ≤ net (v+u) (d+e) := by
  unfold net;omega

theorem Move.plus (p : Move s v d) (q : Move t u e) : Move (s++t) (v+u) (d+e) := by
  obtain ⟨x,y,z,w,b,k,l,r,a,h⟩ := p
  obtain ⟨X,Y,Z,W,B,K,L,R,A,H⟩ := q
  exact ⟨_,_,_,_,_,k+K,join l L,join r R,by omega,by omega⟩

theorem near (p : Safe s) (q : Move s v d) (lo : -510≤v) (hi : v≤510) :
    -137≤(d+512)%1024-512 ∧ (d+512)%1024-512≤137 := by
  obtain ⟨x,y,z,w,b,k,l,r,a,h⟩ := q
  have e : Move s v ((d+512)%1024-512) :=
    ⟨x,y,z,w,b,k+(d+512)/1024,l,r,a,by omega⟩
  have := p _ _ e (by omega) (by omega)
  have := p _ _ e.flip (by omega) (by omega)
  omega

def Close (d : Int) := -137≤(d+512)%1024-512 ∧ (d+512)%1024-512≤137
def AsPair (f g : Row) := ∀ i j a b, i≤255 → j≤255 → a≤255 → b≤255 →
  f.bit i≠f.bit j → g.bit a≠g.bit b → Close (f.m i-f.m j+(g.m a-g.m b))

theorem paired {g : Row} (p : Safe [f,g]) : AsPair f g := by
  intro i j a b hi hj ha hb h k
  have l := Run.cons (f:=f) i hi (Run.cons (f:=g) a ha .nil)
  have eq : xor (f.bit i) (xor (g.bit a) false)=xor (f.bit j) (xor (g.bit b) false) := by
    revert h k
    cases f.bit i <;> cases f.bit j <;> cases g.bit a <;> cases g.bit b <;> decide
  rw [eq] at l
  have q : Move [f,g] ((i:Int)+a-(j:Int)-b) (f.m i-f.m j+(g.m a-g.m b)) :=
    ⟨_,_,_,_,_,0,l,.cons j hj (.cons b hb .nil),by omega,by omega⟩
  exact near p q (by omega) (by omega)
#print axioms bulkSafe
#print axioms near
#print axioms paired
end RegisterLimit.Readout

import StackRule
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

namespace StackLift
variable {v e M K w : Int} {i j a k : Nat}
def Close (d : Int) := -140≤(d+512)%1024-512 ∧ (d+512)%1024-512≤140
def AsPair (f g : Row) := ∀ i j a b, i≤255 → j≤255 → a≤255 → b≤255 →
  f.bit i≠f.bit j → g.bit a≠g.bit b → Close (f.m i-f.m j+(g.m a-g.m b))

theorem paired {g : Row} (p : Rule [f,g] K M) : AsPair f g := by
  intro i j a b hi hj ha hb h k
  have l := Run.cons (f:=f) i hi (Run.cons (f:=g) a ha .nil)
  have eq : xor (f.bit i) (xor (g.bit a) false)=xor (f.bit j) (xor (g.bit b) false) := by
    revert h k
    cases f.bit i <;> cases f.bit j <;> cases g.bit a <;> cases g.bit b <;> decide
  rw [eq] at l
  have q : Move [f,g] ((i:Int)+a-(j:Int)-b) (f.m i-f.m j+(g.m a-g.m b)) :=
    ⟨_,_,_,_,_,0,l,.cons j hj (.cons b hb .nil),by omega,by omega⟩
  exact p.near q (by omega) (by omega)

theorem singles (p : Rule [f] K M) (h : i≤255) (l : j≤255) (e : f.bit i=f.bit j) :
    Close (f.m i-f.m j) := by
  have q := Run.cons (f:=f) i h .nil
  rw [e] at q
  have m : Move [f] ((i:Int)-j) (f.m i-f.m j) :=
    ⟨_,_,_,_,_,0,q,.cons j l .nil,by omega,by omega⟩
  exact p.near m (by omega) (by omega)

theorem toCenter (h : Close d) : -140≤center d ∧ center d≤140 := by
  unfold Close at h;unfold center;omega

theorem sameLift (p : Rule [f] K M) (h : i≤255) (l : j≤255) (e : f.bit i=f.bit j) :
    (halve f).m i-(halve f).m j=(f.m i-f.m j+512)%1024-512 := by
  obtain ⟨a,u⟩ := anchorRep f l
  have r := toCenter (singles p h a (e.trans u.symm))
  have s := toCenter (singles p l a u.symm)
  have v := singles p h l e
  simp only [halve,e]
  unfold Close at v;unfold center at *;omega

theorem bothSigns (h : Close (d+v)) (k : Close (d-v)) :
    -140≤center d ∧ center d≤140 := by
  unfold Close at *;unfold center;omega

theorem AsPair.symm (p : AsPair f g) : AsPair g f := by
  intro a b i j ha hb hi hj u v
  rw [Int.add_comm];exact p i j a b hi hj ha hb v u

theorem everyCenter (p : Rule [f] K M) (q : AsPair f g)
    (ha : a≤255) (hk : k≤255) (alt : g.bit a≠g.bit k)
    (hi : i≤255) (hj : j≤255) : -140≤center (f.m i-f.m j) ∧ center (f.m i-f.m j)≤140 := by
  by_cases e : f.bit i=f.bit j
  · exact toCenter (singles p hi hj e)
  apply bothSigns (q _ _ _ _ hi hj ha hk e alt)
  rw [show f.m i-f.m j-(g.m a-g.m k)=f.m i-f.m j+(g.m k-g.m a) by omega]
  exact q _ _ _ _ hi hj hk ha e (Ne.symm alt)

theorem boundsLift (p : Rule [f] K M) (q : AsPair f g)
    (ha : a≤255) (hk : k≤255) (alt : g.bit a≠g.bit k)
    (hi : i≤255) (hj : j≤255) :
    (halve f).m i-(halve f).m j=center (f.m i-f.m j) ∧
      -140≤center (f.m i-f.m j) ∧ center (f.m i-f.m j)≤140 := by
  have m := fun {i j} (hi : i≤255) (hj : j≤255) => everyCenter p q ha hk alt hi hj
  have one (l) (h : l≤255) : (halve f).m l=center (f.m l-f.m 0) := by
    have r := (anchorRep f h).1
    have := m h r
    have := m r (j:=0) (by decide)
    have := m h (j:=0) (by decide)
    simp only [halve];unfold center at *;omega
  refine ⟨?_,m hi hj⟩
  have := m hi hj
  have := m hi (j:=0) (by decide)
  have := m hj (j:=0) (by decide)
  rw [one i hi,one j hj];unfold center at *;omega

def SmallStep (s : List Row) (v d : Int) :=
  Move s v d ∧ -510≤v ∧ v≤510 ∧ -140≤d ∧ d≤140

theorem singleChange (p : Rule [f] K M) (hi : i≤255) (hj : j≤255) (e : f.bit i=f.bit j) :
    SmallStep [f] ((i:Int)-j) ((halve f).m i-(halve f).m j) := by
  rw [sameLift p hi hj e]
  have q := Run.cons (f:=f) i hi .nil
  rw [e] at q
  have h := singles p hi hj e
  exact ⟨⟨_,_,_,_,_,(f.m i-f.m j+512)/1024,q,.cons j hj .nil,by omega,by omega⟩,
    by omega,by omega,h.1,h.2⟩

theorem dualCenter (h : Close (d+v)) (a : -140≤center d ∧ center d≤140)
    (b : -140≤center v ∧ center v≤140) :
    center d+center v=(d+v+512)%1024-512 := by
  unfold Close at h;unfold center at *;omega

theorem twinChange (p : Rule [f,g] K M) (hi : i≤255) (hj : j≤255) (ha : a≤255) (hk : k≤255)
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


end StackLift

#print axioms StackLift.twinChange
end RegisterLimit.Readout

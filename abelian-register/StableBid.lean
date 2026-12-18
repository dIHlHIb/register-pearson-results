import StablePad
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

def BidEdge (Q : Nat) (d r : Int) (b : Bool) (f : Row) :=
  ∃ i j : Nat, i≤255 ∧ j≤255 ∧ grade Q f i-grade Q f j=d ∧
    r≤12*((i:Int)-j) ∧ xor (f.bit i) (f.bit j)=b

def Demand (Q : Nat) (d r : Int) (f : Row) := Graded Q f ∧ ∃ b, BidEdge Q d r b f

def ColorBid (Q : Nat) (d r : Int) (n : Nat) (f : Row) :=
  ∃ b, BidEdge Q d r b f ∧ n=(if b then 2 else 0)+(if flip f then 1 else 0)

def GainPath (Q n : Nat) (d r : Int) (t : List Row) :=
  ∃ x a : Int, Same t x a ∧ x%(2*(Q:Int))=(2*(n:Int)*d)%(2*(Q:Int)) ∧ 2*(n:Int)*r≤12*a

theorem GainPath.add (a : GainPath Q n d r t) (b : GainPath Q m d r u) :
    GainPath Q (n+m) d r (t++u) := by
  obtain ⟨x,X,v,p,e⟩ := a
  obtain ⟨y,Y,w,q,l⟩ := b
  refine ⟨x+y,X+Y,v.append w,?_,?_⟩
  · rw [Int.natCast_add,Int.mul_add,Int.add_mul];exact congrPlus p q
  rw [Int.natCast_add,Int.mul_add,Int.add_mul];omega

theorem bidPair (h : Calibrated Q s) (u : Graded Q f) (v : Graded Q g)
    (a : BidEdge Q d r b f) (p : BidEdge Q d r b g) : GainPath Q 1 d r [f,g] := by
  obtain ⟨i,j,k,l,e,m,q⟩ := a
  obtain ⟨x,y,c,t,z,o,w⟩ := p
  have hi := Run.cons (f:=f) i k (.cons (f:=g) x c .nil)
  have lo := Run.cons (f:=f) j l (.cons (f:=g) y t .nil)
  have E : xor (f.bit i) (xor (g.bit x) false)=xor (f.bit j) (xor (g.bit y) false) := by
    have eq := q.trans w.symm
    revert eq
    cases f.bit i <;> cases f.bit j <;> cases g.bit x <;> cases g.bit y <;> decide
  rw [E] at hi
  have C := congrPlus (u.1.diff h.big k l).1 (v.1.diff h.big c t).1
  rw [e,z] at C
  refine ⟨f.m i-f.m j+(g.m x-g.m y),(i:Int)-j+((x:Int)-y),
    ⟨_,_,_,_,_,hi,lo,by omega,by omega⟩,?_,?_⟩
  · rw [show 2*((1:Nat):Int)*d=d+d by omega];exact C
  change 2*1*r≤_;omega

theorem bidTeam (h : Calibrated Q s) (p : Within t s) (len : 5≤t.length)
    (all : ∀ f∈t, Demand Q d r f) :
    ∃ f g v, (f::g::v).Perm t ∧ GainPath Q 1 d r [f,g] ∧ TopPath Q 1 [f,g] := by
  have e : Large t t.length (fun f => ∃ n, n<4 ∧ ColorBid Q d r n f) := by
    refine ⟨t,Within.refl _,rfl,?_⟩
    intro f m
    obtain ⟨b,q⟩ := (all f m).2
    exact ⟨_,by split <;> split <;> decide,b,q,rfl⟩
  obtain ⟨n,_,u,m,l,w⟩ := chooseClass (A:=ColorBid Q d r) (m:=2) e (by omega)
  match u with
  | [] | [_] | _::_::_::_ => simp at l
  | [f,g] =>
    obtain ⟨b,a,i⟩ := w f (by simp)
    obtain ⟨c,o,j⟩ := w g (by simp)
    have color : b=c ∧ flip f=flip g := by
      have k := i.symm.trans j
      revert k
      cases b <;> cases c <;> cases flip f <;> cases flip g <;> decide
    rw [←color.1] at o
    have u := (all f (m.sub (by simp))).1
    have v := (all g (m.sub (by simp))).1
    have z := m.trans p
    let D := team f g u.1.1 v.1.1 color.2
    obtain ⟨l,r⟩ := m
    refine ⟨f,g,l,r,bidPair h u v a o,D.step,show FullPair D from teamFull,?_⟩
    rw [h.law D z]
    exact (Int.emod_eq_of_lt (by decide) (show (8:Int)<16*Q by have := h.big;omega)).symm

#print axioms bidTeam
end RegisterLimit.Readout

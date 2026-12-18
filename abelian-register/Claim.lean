import Spread
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

/-- A comparison carrying a request for d steps from the other rows.
    The amount x includes that correction at rate L. -/
def Claim (Q : Nat) (b : Bool) (s : List Row) (d L x : Int) :=
  ∃ z, z%(16*(Q:Int))=(-d)%(16*(Q:Int)) ∧ Offer s z (wire b d) (x-L*d)

theorem Claim.add (p : Claim Q b s d L x) (q : Claim Q b t z L y) :
    Claim Q b (s++t) (d+z) L (x+y) := by
  obtain ⟨u,r,k⟩ := p
  obtain ⟨v,e,m⟩ := q
  refine ⟨u+v,?_,?_⟩
  · rw [show -(d+z)= -d+ -z by omega];exact congrPlus r e
  rw [wireAdd,Int.mul_add]
  exact (k.add m).down (by omega)

theorem Claim.down (p : Claim Q b s d L x) (u : y≤x) : Claim Q b s d L y := by
  obtain ⟨v,e,k⟩ := p
  exact ⟨v,e,k.down (by omega)⟩

theorem Offer.claim (p : Offer s 0 false x) : Claim Q b s 0 L x := by
  exact ⟨0,by simp,by simpa [wire] using p⟩

def Remote (Q : Nat) (b : Bool) (s : List Row) (C : Int) :=
  ∃ d, 7≤d ∧ d≤8*(Q:Int) ∧ Claim Q b s d 50 (51*(s.length:Int)-11*C+23)

def Nearby (Q : Nat) (b : Bool) (s : List Row) (h : Nat) (x : Int) :=
  ∃ d, -3*(h:Int)≤d ∧ d≤6*(h:Int) ∧ Claim Q b s d 52 x

theorem spreadOrRemote {r : Nat} (big : 64≤Q) (e : Few f n) (l : 6≤n)
    (size : (r=51 ∧ n≤9) ∨ (r=52 ∧ n≤7)) (b : Bool) :
    Remote Q b [f] ((n:Int)-5) ∨
      ∃ d x, -6≤d ∧ d≤6 ∧ (r:Int)-1≤x ∧ x≤255+r*d ∧ Claim Q b [f] d r x := by
  by_cases far : Remote Q b [f] ((n:Int)-5)
  · exact .inl far
  have B (i j : Nat) (x : i≤255) (y : j≤255) (e : color f b i=color f b j)
      (z : Int) (w : (f.m i-f.m j)%(16*(Q:Int))=z%(16*(Q:Int))) (u : 0≤z)
      (v : z≤8*(Q:Int)) : z≤6 := by
    apply Int.le_of_not_gt;intro m
    have D := (Delta.one f x y).flip
    rw [colorWire (Q:=Q) e w] at D
    apply far
    exact ⟨z,by omega,v,_,congrMinus w,_,D,by simp only [List.length_cons,List.length_nil];omega⟩
  obtain ⟨q,A,U⟩ := unwrap f.m (fun i => (color f b i).toNat) (L:=16*(Q:Int)) (by omega)
    (by
      intro i j x y a z w u v
      have E := (show ∀ a b : Bool, a.toNat=b.toNat → a=b by decide) _ _ a
      exact B i j x y E z w u (by omega))
  have Z : Few ⟨q,color f b⟩ n := by
    apply e.trace
    intro i j x y a c
    have E : color f b i=color f b j := by simp [color,a,c]
    exact ⟨A _ _ x y (congrArg Bool.toNat E) a,E⟩
  obtain ⟨i,j,x,y,E,k⟩ := forcedSpread Z size
  change color f b i=color f b j at E
  obtain ⟨w,g,h⟩ := U _ _ x y (congrArg Bool.toNat E)
  have D := Delta.one f x y
  rw [colorWire (Q:=Q) E w,show wire b (q i-q j)=wire b (q j-q i) by
    unfold wire;rw [show (q i-q j)%2=(q j-q i)%2 by omega]] at D
  have P : (r:Int)-1≤((i:Int)-r*q i)-((j:Int)-r*q j) := k
  rw [show ((i:Int)-r*q i)-((j:Int)-r*q j)=(i:Int)-j+r*(q j-q i) by rw [Int.mul_sub];omega] at P
  exact .inr ⟨q j-q i,(i:Int)-j+r*(q j-q i),by omega,by omega,P,by omega,_,
    by rw [show -(q j-q i)=q i-q j by omega];exact w,_,D,by omega⟩

theorem nearOrRemote (big : 64≤Q) (e : Few f n) (l : 6≤n) (u : n≤7) (b : Bool) :
    Remote Q b [f] ((n:Int)-5) ∨ Nearby Q b [f] (high n) 51 := by
  rcases spreadOrRemote (r:=52) big e l (Or.inr ⟨rfl,u⟩) b with p|⟨d,x,_,t,k,w,q⟩
  · exact .inl p
  have : high n=1 := by unfold high;repeat' first | omega | split
  exact .inr ⟨d,by omega,by omega,q.down (by omega)⟩

#print axioms nearOrRemote
end RegisterLimit.Readout.Cut

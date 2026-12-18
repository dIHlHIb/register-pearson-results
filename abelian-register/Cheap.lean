import Claim
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

def Cheap (Q : Nat) (b : Bool) (s : List Row) (a : Nat) (v : Int) :=
  ∃ d x, -4*(a:Int)≤d ∧ d≤6*(a:Int) ∧ v+d≤x ∧ v-d≤x ∧ Claim Q b s d 51 x

theorem Cheap.add (p : Cheap Q b s n x) (q : Cheap Q b t m y) :
    Cheap Q b (s++t) (n+m) (x+y) := by
  obtain ⟨d,g,A,B,C,D,E⟩ := p
  obtain ⟨u,w,a,b,c,f,k⟩ := q
  exact ⟨_,_,by omega,by omega,by omega,by omega,E.add k⟩

theorem Cheap.down (p : Cheap Q b s n x) (l : n≤m) (k : y≤x) : Cheap Q b s m y := by
  obtain ⟨d,g,A,B,C,D,E⟩ := p
  exact ⟨_,_,by omega,by omega,by omega,by omega,E⟩

theorem Offer.cheap (p : Offer s 0 false x) : Cheap Q b s 0 x :=
  ⟨0,x,by decide,by decide,by omega,by omega,p.claim⟩

theorem cheapSix (big : 64≤Q) (e : Few f 6) (b : Bool) :
    Remote Q b [f] 1 ∨ Cheap Q b [f] 1 47 := by
  apply Classical.byContradiction;intro no
  apply unitBlock (m:=47) (P:=50) (b:=b) e (by decide) (by decide)
    (by intro i h;omega) (Or.inl ⟨rfl,by decide⟩) big
  intro i j x y d a v k w
  rw [Int.one_mul] at k v
  apply Int.le_of_not_gt;intro p
  have D := (Delta.one f x y).flip
  rw [w] at D
  apply no
  by_cases l : 7≤d
  · exact .inl ⟨_,l,v,_,congrMinus k,_,D,by simp only [List.length_cons,List.length_nil];omega⟩
  exact .inr ⟨d, -((i:Int)-j)+51*d,by split at p <;> omega,by omega,
    by split at p <;> omega,by split at p <;> omega,_,congrMinus k,_,D,by omega⟩

theorem cheapMany (big : 64≤Q) (e : Few f n) (l : 7≤n) (u : n≤8) (b : Bool) :
    Remote Q b [f] ((n:Int)-5) ∨ Cheap Q b [f] 1 44 := by
  rcases spreadOrRemote (r:=51) big e (by omega) (Or.inl ⟨rfl,by omega⟩) b with p|⟨d,x,_,t,k,w,q⟩
  · exact .inl p
  exact .inr ⟨d,x,by omega,by omega,by omega,by omega,q⟩

#print axioms cheapSix
#print axioms cheapMany
end RegisterLimit.Readout.Cut

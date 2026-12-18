import Census
import Repay
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

variable {P : Prop}

/-- P records the consequence of having no below-five row in the input budgets. -/
def Census (s : List Row) (C : Int) (k : Nat) (P : Prop) :=
  ∃ u v h w n, (u++v).Perm s ∧ Rated u C h w ∧ (∀ f∈v,Few f 5) ∧
    Saved v n ∧ k≤n ∧ (w=2*h → P)

theorem Census.trace {F : Row → Row} (p : Census s C k P) (t : ∀ f, Traces f (F f)) :
    Census (s.map F) C k P := by
  obtain ⟨u,v,h,w,n,e,r,l,y,q,a⟩ := p
  refine ⟨_,v.map F,_,_,_,by rw [←List.map_append];exact e.map F,r.trace t,?_,
    y.trace t,q,a⟩
  intro g m
  obtain ⟨i,a,rfl⟩ := List.mem_map.mp m
  exact (l i a).trace (t i)

theorem scarce (big : 64≤Q) (l : C≤2) (p : Census s C k P)
    (sharp : Sharp (16*(Q:Int)) s) (a : Large s (2*Q+62) Sized) : P ∧ k≤20 := by
  obtain ⟨u,v,h,w,n,e,R,V,y,c,m⟩ := p
  have H : Sharp (16*(Q:Int)) (u++v) := sharp.perm e
  obtain ⟨len,_,o⟩ := R.reserve
  have W : w≤20 := by
    obtain ⟨x,y,z⟩ := o.add (neutral v V)
    have := H y (by simp)
    rw [List.length_append] at this
    omega
  have O : Offer [] 0 false (51*(([] : List Row).length:Int)+↑(0:Nat)) := ⟨_,.nil,by decide⟩
  obtain ⟨eq,hi,len',_⟩ := clearBill big R l W H V (Within.left [] v) O (a.after e (by simp;omega))
  obtain ⟨b,z,t',D,I,_,L',X,B'⟩ := y.expose V
  have Z := (clearBill big R l W H V I X (a.after e (by omega))).2.2.2
  refine ⟨m eq,?_⟩
  by_cases d : b≤14
  · omega
  have D' : Large v 15 Step := D.reduce (by omega) (fun _ p => p)
  have L : LinkedSteps Q v := pairedAlignment big (fun _ _ i =>
    testPair (a.after e (by omega)) V i H (o.down (by omega)))
  obtain ⟨x,b,t,q,vx,⟨j,E⟩,K,T⟩ := walks 5 L (oddSupply L D')
  have av : Large v (2*Q+25) Sized := a.after e (by omega)
  obtain ⟨r,m,P,G,_⟩ := extras (n:=Q) (av.after E (by omega))
  have B : ((r++t)++m).Perm v := by
    have Z := (show (r++t).Perm (t++r) from List.perm_append_comm).append_right m
    rw [List.append_assoc t] at Z
    exact Z.trans ((P.append_left t).trans E)
  have Y : Sharp (16*(Q:Int)) (u++((r++t)++m)) := H.perm (B.append_left u)
  have N := neutral m (fun f h => V f (B.subset (List.mem_append.mpr (.inr h))))
  exact (repay big R l eq hi q vx G T len' N Y).elim

#print axioms scarce
end RegisterLimit.Readout.Cut
